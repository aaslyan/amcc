# Generic Store Design (`Amcc.View.GStore`)

Specification for Step 2 of the verified data layer: any AMCC schema's abstract database plus allocator state, packaged once for `VLang.Store` and `VLang.Compile.Iface`, starting with pools (`Tpool`), arrays (`Tary`), red-black trees (`Rbtree`), and scalar/up-pointer fields.

## 1. Package boundary

In the Lean package graph, `vlang` (`~/stream-engine/vlang`) depends on `Amcc`, and `Amcc` depends only on `valloc`. To avoid a circular dependency:

1. **Core generic store in `~/amcc`** (no `VLang` import):
   - `Amcc/View/ExactAlloc.lean` — exact allocator-state (`al`, `ah`, `next`, granted block, grown capacity) lemmas on `V.Abs`, purely additive over existing AMCC modules.
   - `Amcc/View/Footprint.lean` — `GState`, `GAbs`, `Slot`, `SlotVal`, `read`, `SameOutside`, completeness (`SameOutside V (fun _ => False) st st' → st' = st`), and computable `Bool` precondition helpers (including `fitB`).
   - `Amcc/View/GStoreBase.lean` — pool and field operations, shims, `SameOutside` frame laws, run-level progress laws, `callAt` soundness lifted along `ExtOf`, and `C17Ok` safety.
   - `Amcc/View/GStoreAry.lean`, `Amcc/View/GStoreIx.lean`, `Amcc/View/GStore.lean` — array ops, generic `VIx` ops, `Rbtree` ordered reads, combined shim program, and universal schema-check discharge.
2. **Thin standalone `VLang` wrapper (kept under `contrib/vlang/` in `~/amcc`, never editing `~/stream-engine`)**:
   - `contrib/vlang/VLang/AmccStore.lean` — wraps `Amcc.View.GStore` into `VLang.Store`, `VLang.Compile.Iface`, generic `liftExt`, and `compile_correct_c17`.
   - `contrib/vlang/VLang/AmccStoreClient.lean` — first end-to-end VLang client (`reserve_append_index`) on `committer.ssim`, compiled via `VLang.Compile.compile_correct` + `liftExt` and transferred to ISO C17 via `printed_c_refines_callAt` + `FastCheck`.

## 2. State, coupling, and Option A (allocator state)

For any `V : VSch p`:

```lean
structure GState {p : Program} (V : VSch p) where
  db   : View.State V.np V.ni
  al   : CSubset.Alloc
  ah   : List CSubset.AllocEv
  next : Nat

def AryEmpty {p : Program} (V : VSch p) (db : View.State V.np V.ni) : Prop :=
  ∀ c o, (∀ w, (c, w) ∈ V.tarys → ¬ V.OwnerK db w o) →
    db.ary c o = [] ∧ db.ablk c o = none ∧ db.amax c o = 0

def GAbs {p : Program} (V : VSch p) (m : CSubset.Mem) (st : GState V) : Prop :=
  V.Abs m st.db ∧ m.al = st.al ∧ m.ah = st.ah ∧ m.next = st.next ∧ AryEmpty V st.db

structure DbInv {p : Program} (V : VSch p) (db : View.State V.np V.ni) : Prop where
  nodup    : ((List.finRange V.np).flatMap fun t => db.free t ++ db.live t).Nodup
  ixLive   : ∀ k o b, b ∈ db.ix k o → b ∈ db.live (V.elem k)
  ixUniq   : ∀ k o o' b, b ∈ db.ix k o → b ∈ db.ix k o' → o = o'
  ixEmpty  : ∀ k o, ¬ V.Owner db k o → db.ix k o = []
  aryEmpty : AryEmpty V db
  aryNoBlk : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → db.ablk c o = none →
               db.ary c o = [] ∧ db.amax c o = 0
  aryPos   : ∀ c w, (c, w) ∈ V.tarys → ∀ o b, V.OwnerK db w o → db.ablk c o = some b → 0 < db.amax c o
  aryLe    : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → (db.ary c o).length ≤ db.amax c o

structure GWf {p : Program} (V : VSch p) (st : GState V) : Prop where
  dbInv  : DbInv V st.db
  ltNext : ∀ t b, b ∈ st.db.free t ∨ b ∈ st.db.live t → b < st.next

abbrev WfState {p : Program} (V : VSch p) := { st : GState V // GWf V st }
```

- **Well-formedness by construction (`DbInv`, `GWf`, `WfState`)**: `gAbs_gWf : GAbs V m st → GWf V st`, every `*_run` preserves `GWf V st` under its `pre`, and `VLang.Store` is instantiated on `WfState V := { st : GState V // GWf V st }` with `Store.view s := s.1.db` and `WfState.dbInv : ∀ s, DbInv V (view s)`. This makes the freshness clause `∀ t', b ∉ db.live t'` in `poolAllocMaybe_spec` unconditionally provable under `VLang.Store.law`.
- **Keeping allocator state out of client proofs**: `VLang.Store.View := View.State V.np V.ni` with `Store.view := WfState.view`. Preconditions (`pre : View.State → Op → List Val → Bool`) and relational contracts (`spec`) mention only `View.State`.
- **Determinism and no traps**: `run : GState V → Op → List Val → GState V × Option Val` uses `(al, ah, next)` to predict every grant/refusal, new block identity (`next`), and grown capacity (`max (max (2 * amax) n) 4`). Every op in `GStore` proves the non-trapping `Or.inl` branch of `VLang.Compile.Iface.opSpec` (`VLang.Compile.compile_correct` is unchanged).
- **Both spec-level and run-level laws**: alongside the allocator-free relational `spec` ("granted or refused"), each allocating op exports an exact run-level theorem (`granted iff al.grant ah req = true`) so clients can prove progress when memory is available.

## 3. Footprint-based frame (`Slot`, `SlotVal`, `read`, `SameOutside`)

```lean
inductive Slot {p : Program} (V : VSch p) where
  | pool   (t : Fin V.np)
  | val    (o : Obj) (f : Ident)
  | ix     (k : Fin V.ni) (o : Obj)
  | ary    (c : FieldCtx) (o : Obj)
  | alloc
  | oracle

inductive SlotVal where
  | pool   (live free : List Nat)
  | val    (v : Value)
  | ix     (rows : List Nat) (cap : Nat)
  | ary    (rows : List Tary.Row) (blk : Option Nat) (max : Nat)
  | alloc  (ah : List CSubset.AllocEv) (next : Nat)
  | oracle (al : CSubset.Alloc)

def read {p : Program} (V : VSch p) : Slot V → GState V → SlotVal
  | .pool t,   st => .pool (st.db.live t) (st.db.free t)
  | .val o f,  st => .val (st.db.val o f)
  | .ix k o,   st => .ix (st.db.ix k o) (st.db.cap k o)
  | .ary c o,  st => .ary (st.db.ary c o) (st.db.ablk c o) (st.db.amax c o)
  | .alloc,    st => .alloc st.ah st.next
  | .oracle,   st => .oracle st.al

def SameOutside {p : Program} (V : VSch p) (fp : Slot V → Prop) (st st' : GState V) : Prop :=
  ∀ sl, ¬ fp sl → read V sl st' = read V sl st
```

- **Completeness invariant**: `theorem sameOutside_empty : SameOutside V (fun _ => False) st st' → st' = st`. Every field of `GState V` (and `View.State V.np V.ni`) is observed by at least one `Slot`, so a new state field cannot be added without a slot.
- **Conservative extension**: a new container kind (e.g. `Wheel` in Phase 2) adds a constructor to `Slot` and `SlotVal` and a case to `read`; `SameOutside` and every existing frame theorem stay unchanged.
- Every op's footprint excludes `.oracle`, so `st'.al = st.al` follows from `SameOutside`.

## 4. Computable `Bool` preconditions on `View.State`

Every universal quantifier over owners is bounded by `db.live`:

```lean
def ownersOf {p : Program} (V : VSch p) (db : View.State V.np V.ni) : Own V.np → List Obj
  | .root      => [.glob V.g]
  | .rows t    => (db.live t).map .row
  | .inl t f n => (db.live t).flatMap fun b => (List.range n).map fun i => .inl (.blk b) f i
```

Under `V.Abs m db` (`AbsF.empty` ensures `¬ V.Owner db k o → db.ix k o = []`), the following computable `Bool` checks are proved sound:

- `isOwnerB V db w o`: decides `V.OwnerK db w o` (`o == .glob V.g` / `(db.live t).contains b` / `(db.live t).contains b && i < n`).
- `notInIxB V db k b := (ownersOf V db (V.own k)).all (fun o => !(db.ix k o).contains b)` — sound for `∀ o, b ∉ db.ix k o`.
- `notInAnyIxB V db b := (List.finRange V.ni).all (fun k => notInIxB V db k b)` — sound for `∀ k o, b ∉ db.ix k o`.
- `ownedIxsEmptyB V db t b` — sound for `∀ k o, OfRow b o → db.ix k o = []`.
- `ownedTarysUnallocB V db t b` — sound for `∀ c w o, (c, w) ∈ V.tarys → OfRow b o → db.ablk c o = none`.
- `writeKeyOkB V db f b := (List.finRange V.ni).all (fun k => !(V.ix k).rn.contains f || notInIxB V db k b)` — combined with static `V.fieldFreeB f ∨ keyWriteScalarB V st f` (`st ≠ .bool`), sound for `V.WriteOk db (.row b) f v`.
- `fitB V db k o b : Bool` — computable key-fit check on `View.State` with soundness contract `FitSound V k`:
  ```lean
  V.Abs m db → V.Owner db k o → b ∈ db.live (V.elem k) → (∀ o', b ∉ db.ix k o') →
    fitB V db k o b = true → (V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b)
  ```
  - For `Llist`, `Rbtree`, `ThashNu`, and `Bheap` (`uniqKey = none ∧ getChk = false`): `fitB` reduces to `true` (`fitB_triv_eq_true`), discharged universally by `fitSound_of_triv` via `IxSpec.fitTriv`.
  - For key-unique hash indexes (`Ohash`, `Thash` in Phase 2): `fitB` checks `(db.ix k o).all (fun r => V.key db k (rowP r) != V.key db k (rowP b))`, discharged by `fitSound_of_uniqKey`.
- `okBoundB V db k o`: computable insert length & room bound (`len + 3 < 2^29`, plus `len + 1 ≤ db.cap k o` when `!(V.ix k).noGrow`).
- `fitsScalarB (st : ScalarTy) (n : Nat) : Bool` / `fitsFTB (ft : FieldTy) (fv : FVal) : Bool`: range & tag check (`n < 2^8` / `2^32` / `2^64`, `bool`, handle).

## 5. Handle sorts, static vs runtime arguments, and shims

- **Handle sorts**: `Srt := Fin V.np`. Pool `t` handle `some b` encodes injectively as `rowP b : Path`; `none` encodes as `.null`. Array elements are never exposed as handles (accessed by `(owner, index, field)`), so `AbsReserveMaybe` reallocation cannot dangle handles.
- **Static vs runtime owner arguments** (`ownArgs(w)`):
  - `w = .root`: 0 runtime args (`o = .glob V.g` is static).
  - `w = .rows ot`: 1 runtime arg (`o : h ot`, non-null `some ob` → `.row ob`).
  - `w = .inl ot f n`: 2 runtime args (`ob : h ot`, `j : int` with `j < n` → `.inl (.blk ob) f j`).
- **Field target `FTgt`**: `.root` (0 runtime args) or `.row (t : Fin V.np)` (1 runtime arg `b : h t`). Field type `FieldTy`: `.scalar (st : ScalarTy)` or `.upptr (pt : Fin V.np)`.
- **Calling-convention shims (`StoreCfg`, `GOp`, `allShims`, `storeProg`)**: `VLang.Compile.Iface` always passes `instV` first and `u64` for all integers. A pure `StoreCfg V` selects the instance type `instTy`, enabled pools (`poolAllocOk`, `poolDelOk`), registered scalar/upptr fields (`fields`), enabled arrays (`aryOk`, `aryFields`), and per-index metadata (`ixMeta : Fin V.ni → Option IxMeta`, with `IxMeta.rbtree` / `IxMeta.llist`). `GOp V cfg` enumerates all 22 Phase-1 operations (`allOps`), `allShims V cfg : List FunDef` emits 1–3-line C-subset shims `gs_*(_inst, ...)` for every enabled op (narrowing `u64 → u8/u32` under `pre`, widening `u8/u32 → u64` on return, calling AMCC's generated function or reading/writing `row->f` / `qFind(o, i)->f`), and `storeProg V cfg := withShims p (allShims V cfg)`. Every shim is span-free, loop-free, and free-free (`allShims_c17Ok`), so `c17Ok_storeProg` proves `C17Ok (storeProg V cfg) = true` from `C17Ok p = true` and `(storeProg V cfg).wf = true`. At the unified `GVal` boundary, `pre V cfg db op vs` additionally checks the op's `StoreCfg` enable flag and non-negative integer parsing (`parseNatVal` / `GVal.toFVal` require `0 ≤ x`). `storeK V` provides a single uniform call-depth budget (`≥ 5` and `≥ max ((V.ix k).kIns + 1) ((V.ix k).kRem + 1)` for all `k : Fin V.ni`), and `op_shim_callAt` proves the unified trap-free `callAt` refinement over any `q` with `ExtOf (storeProg V cfg) q` given `StoreProofs V cfg`.

## 6. Operations and laws (Phase 1)

| Static op (`GOp V`) | Runtime args → Result | Computable `pre` (on `db : View.State`) | Spec-level Effect (on `db'`, allocator-free) | Footprint (Frame) | Resource / Run-level exact law (on `GState V`) |
| --- | --- | --- | --- | --- | --- |
| **Pools (`Tpool`)** | | | | | |
| `poolAllocMaybe (t : Fin V.np)` | `[]` → `h t` | `true` | Grant: `some b`, `∀ t', b ∉ db.live t'`, `db' = V.alloc db t b`. Refuse: `none`, `db' = db`, `db.free t = []`. | `{pool t, val o' _ (OfRow b o'), ix _ o' (OfRow b o'), ary _ o' (OfRow b o'), alloc}` (`{alloc}` on refuse) | If `free t = b :: _`: returns `some b`, `ah`/`next` unchanged. If `free t = []`: grants `next` (`next' = next + 1`, `ah' = .alloc req next :: ah`) iff `al.grant ah req = true`; else `none` (`ah' = .refuse req :: ah`). Never traps. |
| `poolDelete (t : Fin V.np)` *(requires static `V.flatB t = true`)* | `[b : h t]` → `none` | `b ≠ none ∧ (db.live t).contains b ∧ notInAnyIxB db b ∧ ownedIxsEmptyB db t b ∧ ownedTarysUnallocB db t b` | `db' = V.dealloc db t b` (`b` moves from `live t` to head of `free t`). | `{pool t}` | Matches generated `Tpool.Delete` (both with and without `Unxref`): never calls `.free`. `ownedTarysUnallocB` prevents leaking a `Tary` block. Static `V.flatB t = true` requires every zero-cleared leaf path in `Tpool.Zw V.structs (V.pool t).elem` to be a top-level field `[.fld g]` or a direct field of a declared `Inlary` struct element `[.fld a, .idx i, .fld _]` — excluding rows with direct nested sub-structs (`Val` of a non-scalar ctype), non-struct scalar inline arrays (`Smallstr`, `Bitset`, scalar `Inlary`), or nested inline structs of path depth > 3. In `committer.ssim`, **all 6 pools** (`replica_pool`, `seg_pool`, `six_pool`, `chunk_pool`, `boundary_pool`, `pin_pool`) satisfy `V.flatB t = true`. `ah`/`next` unchanged; never traps. |
| **Scalar / Upptr fields** | | | | | |
| `fieldGet (tgt : FTgt) (f : Ident) (ft : FieldTy)` | `tgtArgs(tgt)` → `valTy(ft)` | `tgtHasFieldB tgt f ∧ tgtLiveB db tgt ∧ (decFieldVal ft (db.val o f)).isSome` | Returns decoded `db.val o f`, `db' = db`. | `∅` | Pure read (widening `u8`/`u32` → `u64` at shim ABI); `ah`/`next` unchanged; never traps. |
| `fieldSet (tgt : FTgt) (f : Ident) (ft : FieldTy)` | `tgtArgs(tgt) ++ [v]` → `none` | `tgtHasFieldB tgt f ∧ tgtLiveB db tgt ∧ fitsFTB ft v ∧ (V.fieldFreeB f ∨ (st ≠ .bool ∧ keyWriteScalarB st f ∧ writeKeyOkB db f b))` | `db' = db.setVal o f (encFieldVal ft v)`. | `{val o f}` | In-place write (narrowing `u64` → `u8`/`u32` at shim ABI); `ah`/`next` unchanged; never traps. |
| **Arrays (`Tary`)** | | | | | |
| `aryReserveMaybe (ai : Fin V.tarys.length)` | `ownArgs(w) ++ [n : int]` → `bool` | `isOwnerB db w o ∧ n ≤ 2^29` | `true`: `ary' = ary`, `n ≤ amax'`, `amax ≤ amax'`. `false`: `db' = db`, `amax < n`. | `{ary c o, alloc}` (`{alloc}` on refuse; `∅` if `n ≤ amax`) | If `n ≤ amax`: returns `true`, `st' = st`. Else `nm := max (max (2·amax) n) 4`, `req := ⟨.strct c.elem, some nm⟩`: grants `B' = some next`, `mx' = nm`, `next' = next + 1`, `ah' = (match ablk with some ob => [.free ob] \| none => []) ++ [.alloc req next] ++ ah` iff `al.grant ah req = true`; else `false` (`ah' = .refuse req :: ah`). Never traps. |
| `aryAllocRoom (ai : Fin V.tarys.length)` | `ownArgs(w)` → `int` | `isOwnerB db w o ∧ len < 2^29 ∧ len < db.amax c o` | Returns `len`; `db' = V.tupd db c o (ary ++ [zrow]) ablk amax`. | `{ary c o}` | Uses reserved room: no alloc/free (`ablk`, `amax`, `ah`, `next` unchanged); never traps. |
| `aryN (ai : Fin V.tarys.length)` | `ownArgs(w)` → `int` | `isOwnerB db w o` | Returns `(db.ary c o).length`, `db' = db`. | `∅` | Pure read; never traps. |
| `aryGetField (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)` | `ownArgs(w) ++ [i : int]` → `valTy(st)` | `isOwnerB db w o ∧ i < (db.ary c o).length ∧ (leafOf c V.structs (db.ary c o)[i] f >>= decFieldVal (.scalar st)).isSome` | Returns decoded `leafOf c V.structs (db.ary c o)[i] f`, `db' = db`. | `∅` | Pure read; no escaping element pointer; never traps. |
| `arySetField (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)` *(requires static `hasTaryLeafB V c f = true`)* | `ownArgs(w) ++ [i : int, v]` → `none` | `isOwnerB db w o ∧ i < (db.ary c o).length ∧ fitsFTB (.scalar st) v` | `db' = V.tset db c o i f (encFieldVal (.scalar st) v)`. | `{ary c o}` | In-place write; no alloc/free; never traps. |
| `aryRemoveLast (ai : Fin V.tarys.length)` | `ownArgs(w)` → `none` | `isOwnerB db w o` | `db' = V.tupd db c o ary.dropLast ablk amax`. | `{ary c o}` | Keeps block & room; no alloc/free; never traps. |
| `aryRemoveAll (ai : Fin V.tarys.length)` | `ownArgs(w)` → `none` | `isOwnerB db w o` | `db' = V.tupd db c o [] ablk amax`. | `{ary c o}` | Keeps block & room; no alloc/free; never traps. |
| **Generic `VIx` index ops (any `k : Fin V.ni`; `Rbtree` first instance)** | | | | | |
| `ixInsert (k : Fin V.ni)` | `ownArgs(V.own k) ++ [b : h (V.elem k)]` → `none` | `isOwnerB db (V.own k) o ∧ (db.live (V.elem k)).contains b ∧ notInIxB db k b ∧ okBoundB db k o ∧ fitB db k o b` | `db' = db.setIx k o ((V.ix k).insN (V.key db k) (db.ix k o) b)`. | `{ix k o}` | For `noGrow = true` (`Rbtree`, `Llist`): no alloc/free, never traps. For growing kinds (`Ohash`/`Bheap`/`Thash` in Phase 2): `okBoundB` checks `len + 1 ≤ cap`, so still no alloc/free and never traps. |
| `ixRemove (k : Fin V.ni)` | `ownArgs(V.own k) ++ [b : h (V.elem k)]` → `none` | `isOwnerB db (V.own k) o ∧ (db.ix k o).contains b` | `db' = db.setIx k o ((db.ix k o).erase b)`. | `{ix k o}` | No alloc/free; `cap` unchanged; never traps. |
| `ixN (k : Fin V.ni)` *(requires `(V.ix k).cntF = some f`; holds for all 5 `VIx` kinds)* | `ownArgs(V.own k)` → `int` | `isOwnerB db (V.own k) o ∧ (db.ix k o).length < 2^32` | Returns `(db.ix k o).length`, `db' = db` (via `VIx.cntF`/`cntRead`). | `∅` | Pure read (all 5 `VIx` kinds); `u32 → u64` widening exact under `len < 2^32`; never traps. |
| `ixCap (k : Fin V.ni)` *(requires `IxCapSource`: `roomC = some c` or `roomF = some f`)* | `ownArgs(V.own k)` → `int` | `isOwnerB db (V.own k) o ∧ db.cap k o < 2^32` | Returns `db.cap k o`, `db' = db` (via `VIx.roomC`/`roomF`). | `∅` | Pure read (`Llist`, `Rbtree`, `Bheap`; `Thash`/`Ohash` have `roomC = roomF = none` in `Ix.lean`); never traps. |
| `ixFirst (k : Fin V.ni)` *(any `HasFirst V k`)* | `ownArgs(V.own k)` → `h (V.elem k)` | `isOwnerB db (V.own k) o` | Returns `(db.ix k o).head?`, `db' = db`. | `∅` | Pure read (`Rbtree`, `Llist`; later `Bheap`); never traps. |
| `ixNext (k : Fin V.ni)` *(any `HasNext V k`)* | `[b : h (V.elem k)]` → `h (V.elem k)` | `(ownersOf db (V.own k)).any (fun o => (db.ix k o).contains b)` | Returns `nextAfter (db.ix k o) b` for the **unique** owner `o` whose list contains `b` (uniqueness by `DbInv.ixUniq` / `VSch.AbsF.uniq`: `b ∈ s.ix k o → b ∈ s.ix k o' → o = o'`), `db' = db`. | `∅` | Pure read (`Rbtree`, `Llist`); never traps. |
| **`Rbtree`-specific ordered reads (`IsRbtree V k`, integer key `t.kt ≠ .bool`)** | | | | | |
| `rbLast (k : Fin V.ni)` | `ownArgs(V.own k)` → `h (V.elem k)` | `isOwnerB db (V.own k) o` | Returns `(db.ix k o).getLast?`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbPrev (k : Fin V.ni)` | `[b : h (V.elem k)]` → `h (V.elem k)` | `(ownersOf db (V.own k)).any (fun o => (db.ix k o).contains b)` | Returns `prevB none (db.ix k o) b` for the **unique** owner `o` whose list contains `b` (uniqueness by `VSch.AbsF.uniq`: `b ∈ s.ix k o → b ∈ s.ix k o' → o = o'`), `db' = db`. | `∅` | Pure read; never traps. |
| `rbFind (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `(db.ix k o).find? (fun b => V.key db k (rowP b) == key)`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbFirstGe (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `(db.ix k o).find? (fun b => decide (key ≤ V.key db k (rowP b)))`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbLastLt (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `((db.ix k o).filter (fun b => decide (V.key db k (rowP b) < key))).getLast?`, `db' = db`. | `∅` | Pure read; never traps. |

## 7. Known limits and follow-ups

- **Deleting a row that owns an allocated `Tary` block**: `poolDelete` requires `ownedTarysUnallocB db t b = true` (every `Tary` owned by `b` has `db.ablk c o = none`), matching generated `Tpool.Delete`, which does not free `Tary` blocks. Currently no AMCC function releases a `Tary` block (`RemoveAll` sets `n = 0` and keeps the block).
  - *Follow-up*: add a generated `Tary` release function (`<Owner>_<fld>_Release` / `Dealloc`) and an `aryRelease` op with footprint `{.ary c o, .alloc}` that frees the block and resets `ary = []`, `ablk = none`, `amax = 0`. Not needed for the stream engine committer (it recycles segments/chunks with `RemoveAll` and never calls `Delete`).

## 8. Per-schema discharge, `ProgExt` lifting, and end-to-end client

- **Universal discharge (no per-lemma `rfl`/`decide` re-evaluating `genSchema`)**:
  - Function lookups (`lookupFun`) come universally from `hgen : genSchema d0 = .ok p` + `hwf : p.wf = true` via `SsimGuarantee.genSchema_field_lookupFun` (+ `genSchema_unxref_lookupFun`) and `lookupFun_shim_of_ext`.
  - `C17Ok (storeProg V cfg) = true` comes universally from `C17Safety.genSchema_c17Ok` + `c17Ok_storeProg` (`allShims_c17Ok`); `(storeProg V cfg).wf` and `PrintableOk (storeProg V cfg)` are checked once per schema via `FastCheck`.
  - `StoreProofs V cfg` bundles the per-schema proofs (`V.NamesOk`, `V.ZeroOk`, `V.keyN`, shim-program `Pairwise (· ≠ ·)`, `poolAlloc`, `PoolDelProof`, `AryProof`, `IxProof`, with `ixProof_rbtree` constructing `IxProof` directly from `IsRbtree V k`).
- **Program extension (`Amcc.Logic.ProgExt`)**: every `callAt` theorem in `GStore` (`op_shim_callAt`) is stated over any `q` with `ExtOf (storeProg V cfg) q` via `callAt_extOf` and `extOf_trans`; the `VLang` wrapper provides `Iface.liftExt` for linking compiled VLang/app code.
- **First client (`reserve_append_index`)**: written as a VLang program over `committer.ssim` (`seg_pool` + `Seg.hdr` + `Replica.tr_seg`), compiled via `VLang.Compile.compile_correct` through `contrib/vlang/VLang/AmccStore.lean` + `Iface.liftExt`, and transferred to ISO C17 via `printed_c_refines_callAt` + `FastCheck`.
- **Phase 2 (`proof2c`)**: `Ohash`, `Llist`, `Bheap` reuse `ixInsert`/`ixRemove`/`ixN`/`ixCap` (plus `ixReserveMaybe` and kind-specific reads); multi-index pools and row-owned indexes are already supported in Phase 1; `Wheel` adds a new `Slot`/`SlotVal`/`read` case without touching Phase 1 laws.
