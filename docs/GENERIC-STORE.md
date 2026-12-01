# Generic Store Design (`Amcc.View.GStore`)

Specification for Step 2 of the verified data layer: any AMCC schema's abstract database plus allocator state, packaged once for `VLang.Store` and `VLang.Compile.Iface`, covering pools (`Tpool`), arrays (`Tary`), scalar/up-pointer fields, and all 6 `VIx` index kinds (`Llist`, `Rbtree`, `Ohash`, `Thash`, `ThashNu`, `Bheap`).

## 1. Package boundary

In the Lean package graph, `vlang` (`~/stream-engine/vlang`) depends on `Amcc`, and `Amcc` depends only on `valloc`. To avoid a circular dependency:

1. **Core generic store in `~/amcc`** (no `VLang` import):
   - `Amcc/View/ExactAlloc.lean` — exact allocator-state (`al`, `ah`, `next`, granted block, grown capacity) lemmas on `V.Abs`, purely additive over existing AMCC modules.
   - `Amcc/View/NoAF.lean`, `Amcc/View/IxStr.lean` — allocator-free insert lemmas for growing indexes (including string-keyed `Thash`) and `Smallstr` key tracking (`strFlds`, `sval`).
   - `Amcc/View/Footprint.lean` — `GState`, `GAbs`, `Slot`, `SlotVal`, `read`, `SameOutside`, completeness (`SameOutside V (fun _ => False) st st' → st' = st`), and computable `Bool` precondition helpers (including `fitB`).
   - `Amcc/View/GStoreBase.lean` — pool and field operations, shims, `SameOutside` frame laws, run-level progress laws, `callAt` soundness lifted along `ExtOf`, and `C17Ok` safety.
   - `Amcc/View/IxMaybe.lean`, `Amcc/View/GStoreAry.lean`, `Amcc/View/GStoreIx.lean`, `Amcc/View/GStoreRsv.lean`, `Amcc/View/GStore.lean` — view-level `AbsReserveMaybe` and `Release` rules, array ops, generic `VIx` ops, `Rbtree` ordered reads, non-trapping index reserve (`ixReserveMaybe` delegating to generated `<Field>_AbsReserveMaybe`) and empty-index buffer release (`ixRelease` delegating to generated `<Field>_Release` for `Thash`/`ThashNu`/`Ohash`/`Bheap`), combined shim program, coverage check (`storeCoverageOk`), and universal schema-check discharge.
   - `Amcc/View/Start.lean`, `Amcc/Codegen/CStart.lean` — CSubset and ISO C17 start-state memory definitions, decidable schema check `V.startOkB`, `gAbs_startMem`, `wfStartState`, `startState_empty`, and C17 start-state refinement (`cStartMem_of_printed`, `cStartMem_of_printed_normPrint`).
2. **Thin standalone `VLang` wrapper (kept under `contrib/vlang/` in `~/amcc`, never editing `~/stream-engine`)**:
   - `contrib/vlang/VLang/AmccStore.lean` — wraps `Amcc.View.GStore` into `VLang.Store`, `VLang.Compile.Iface`, generic `liftExt`, `compile_correct_c17`, `compile_correct_c17_normPrint`, and start-state corollary `compile_correct_c17_normPrint_start`.
   - `contrib/vlang/VLang/AmccStoreClient.lean` — end-to-end VLang client (`reserve_append_index`, `release_and_delete_seg`) on `committer.ssim`, compiled via `VLang.Compile.compile_correct` + `liftExt` and transferred to ISO C17 via `printed_c_refines_callAt` + `FastCheck`.
   - `contrib/vlang/VLang/ExchangeStoreClient.lean` — end-to-end VLang clients on `exchange.ssim`: `order_lifecycle` (row-owned pool `Partition.order`, row-owned `Thash` `Book.ind_order`, row-owned `Llist` `Level.zd_order`), `subobj_roundtrip` (`Partition.call.cursor` and `Book.side[1].mask` via `Own.sub` / `Own.inl`), from-start `partition_new` (`partition_new_c17_start`, zero memory hypotheses), and `book_reserve_release` (`book_reserve_release_spec`, `book_reserve_release_valloc_restored`, `book_reserve_release_c17`: reserves `Book.ind_order`, inserts/removes an `Order`, releases the hash via `ixRelease`, deletes the `Book` row via `poolDelete`, and proves verified-allocator restoration with zero blocks lost) through to ISO C17.
   - `contrib/vlang/VLang/RefdataStoreClient.lean` — end-to-end VLang client `symbol_name_roundtrip` on `refdata.ssim` exercising `strClear`, `strPush`, `ixN`, `ixReserveMaybe`, `ixInsert`, probe-row `hashFind` on `RefDb.ind_symname`, `strLen`, `strGetByte`, and `poolDelete`, through to ISO C17 and from `cStartMem` with zero memory hypotheses (`symbol_name_roundtrip_c17_start`).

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
  poolOrd   : V.PoolOrd
  nodup     : (V.poolRows db db.free).Nodup
  poolEmpty : ∀ t o, ¬ V.OwnerK db (V.poolOwn t) o → db.live t o = [] ∧ db.free t o = []
  ixLive    : ∀ k o b, b ∈ db.ix k o → b ∈ V.allLive db (V.elem k)
  ixUniq    : ∀ k o o' b, b ∈ db.ix k o → b ∈ db.ix k o' → o = o'
  ixEmpty   : ∀ k o, ¬ V.Owner db k o → db.ix k o = []
  aryEmpty  : AryEmpty V db
  aryNoBlk  : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → db.ablk c o = none →
                db.ary c o = [] ∧ db.amax c o = 0
  aryPos    : ∀ c w, (c, w) ∈ V.tarys → ∀ o b, V.OwnerK db w o → db.ablk c o = some b → 0 < db.amax c o
  aryLe     : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK db w o → (db.ary c o).length ≤ db.amax c o

structure GWf {p : Program} (V : VSch p) (st : GState V) : Prop where
  dbInv  : DbInv V st.db
  ltNext : ∀ t o b, b ∈ st.db.free t o ∨ b ∈ st.db.live t o → b < st.next

abbrev WfState {p : Program} (V : VSch p) := { st : GState V // GWf V st }
```

- **Well-formedness by construction (`DbInv`, `GWf`, `WfState`)**: `gAbs_gWf : V.PoolOrd → GAbs V m st → GWf V st`, every `*_run` preserves `GWf V st` under its `pre`, and `VLang.Store` is instantiated on `WfState V := { st : GState V // GWf V st }` with `Store.view s := s.1.db` and `WfState.dbInv : ∀ s, DbInv V (view s)`. This makes the freshness clause `∀ t' o', b ∉ db.live t' o'` in `poolAllocMaybe_spec` unconditionally provable under `VLang.Store.law`.
- **Keeping allocator state out of client proofs**: `VLang.Store.View := View.State V.np V.ni` with `Store.view := WfState.view`. Preconditions (`pre : View.State → Op → List Val → Bool`) and relational contracts (`spec`) mention only `View.State`.
- **Determinism and no traps**: `run : GState V → Op → List Val → GState V × Option Val` uses `(al, ah, next)` to predict every grant/refusal, new block identity (`next`), and grown capacity (`max (max (2 * amax) n) 4`). Every op in `GStore` proves the non-trapping `Or.inl` branch of `VLang.Compile.Iface.opSpec` (`VLang.Compile.compile_correct` is unchanged).
- **Both spec-level and run-level laws**: alongside the allocator-free relational `spec` ("granted or refused"), each allocating op exports an exact run-level theorem (`granted iff al.grant ah req = true`) so clients can prove progress when memory is available.

## 3. Footprint-based frame (`Slot`, `SlotVal`, `read`, `SameOutside`)

```lean
inductive Slot {p : Program} (V : VSch p) where
  | pool   (t : Fin V.np) (o : Obj)
  | val    (o : Obj) (f : Ident)
  | sval   (o : Obj) (f : Ident)
  | ix     (k : Fin V.ni) (o : Obj)
  | ary    (c : FieldCtx) (o : Obj)
  | alloc
  | oracle

inductive SlotVal where
  | pool   (live free : List Nat)
  | val    (v : Value)
  | sval   (v : List UInt8)
  | ix     (rows : List Nat) (cap : Nat) (blk : Option Nat)
  | ary    (rows : List Tary.Row) (blk : Option Nat) (max : Nat)
  | alloc  (ah : List CSubset.AllocEv) (next : Nat)
  | oracle (al : CSubset.Alloc)

def read {p : Program} (V : VSch p) : Slot V → GState V → SlotVal
  | .pool t o, st => .pool (st.db.live t o) (st.db.free t o)
  | .val o f,  st => .val (st.db.val o f)
  | .sval o f, st => .sval (st.db.sval o f)
  | .ix k o,   st => .ix (st.db.ix k o) (st.db.cap k o) (st.db.iblk k o)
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

Every universal quantifier over owners is bounded by `V.allLive db` (the topological live-row enumeration over `V.ownersOf db`, Section 10.2):

```lean
def VSch.ownersOf (V : VSch p) (db : View.State V.np V.ni) : Own V.np → List Obj
  | .root         => [.glob V.g]
  | .rootInl f n  => (List.range n).map fun i => .inl (.glob V.g) f i
  | .rootSub f fs => [.sub (.glob V.g) f fs]
  | .rows t       => (V.allLive db t).map .row
  | .inl t f n    => (V.allLive db t).flatMap fun b => (List.range n).map fun i => .inl (.blk b) f i
  | .sub t f fs   => (V.allLive db t).map fun b => .sub (.blk b) f fs
```

Under `V.Abs m db` (`AbsF.empty` ensures `¬ V.Owner db k o → db.ix k o = []`, and `AbsF.pempty` ensures `¬ V.OwnerK db (V.poolOwn t) o → db.live t o = [] ∧ db.free t o = []`), the following computable `Bool` checks are proved sound:

- `isOwnerB V db w o`: decides `V.OwnerK db w o` (`(V.ownersOf db w).contains o`).
- `notInIxB V db k b := (V.ownersOf db (V.own k)).all (fun o => !(db.ix k o).contains b)` — sound for `∀ o, b ∉ db.ix k o`.
- `notInAnyIxB V db b := (List.finRange V.ni).all (fun k => notInIxB V db k b)` — sound for `∀ k o, b ∉ db.ix k o`.
- `ownedIxsEmptyB V db t b` — sound for `∀ k o, OfRow b o → db.ix k o = []`.
- `ownedIxsUnallocB V db t b` — sound for `∀ k o, V.Owner db k o → OfRow b o → db.iblk k o = none` (every owned index has no live backing buffer; proved via `poolDelete_pre_no_ix_leak`).
- `ownedTarysUnallocB V db t b` — sound for `∀ c w o, (c, w) ∈ V.tarys → OfRow b o → db.ablk c o = none`.
- `ownedPoolsEmptyB V db t b` — sound for `∀ t' o, OfRow b o → db.live t' o = [] ∧ db.free t' o = []`.
- `writeKeyOkB V db f b := (List.finRange V.ni).all (fun k => !(V.ix k).rn.contains f || notInIxB V db k b)` — combined with static `V.fieldFreeB f ∨ keyWriteScalarAtB V tgt st f` (`st ≠ .bool`, scoped to indexes whose element is the target pool `t` for `.row t`), sound for `V.WriteOk db (.row b) f v`.
- `fitB V db k o b : Bool` — computable key-fit check on `View.State` with soundness contract `FitSound V k`:
  ```lean
  V.Abs m db → V.Owner db k o → b ∈ V.allLive db (V.elem k) → (∀ o', b ∉ db.ix k o') →
    fitB V db k o b = true → (V.spec db k).Fit m o.path (V.viewOf db k o) (rowP b)
  ```
  - For `Llist`, `Rbtree`, `ThashNu`, and `Bheap` (`uniqKey = none ∧ uniqStrKey = none ∧ getChk = false`): `fitB` reduces to `true` (`fitB_triv_eq_true`), discharged universally by `fitSound_of_triv` via `IxSpec.fitTriv`.
  - For key-unique scalar hash indexes (`Ohash`, unique `Thash`): `fitB` checks `(db.ix k o).all (fun r => V.key db k (rowP r) != V.key db k (rowP b))`, discharged by `fitSound_of_uniqKey`.
  - For key-unique string-keyed `Thash`: `fitB` checks `(db.ix k o).all (fun r => db.sval (.row r) kf != db.sval (.row b) kf)`, discharged via `fitSound_of_uniqStrKey`.
- `okBoundB V db k o`: computable insert length & room bound (`len + 3 < 2^29`, plus `len + 1 ≤ db.cap k o` when `!(V.ix k).noGrow`).
- `fitsScalarB (st : ScalarTy) (n : Nat) : Bool` / `fitsFTB (ft : FieldTy) (fv : FVal) : Bool`: range & tag check (`n < 2^8` / `2^32` / `2^64`, `bool`, handle).

## 5. Handle sorts, static vs runtime arguments, and shims

- **Handle sorts**: `Srt := Fin V.np`. Pool `t` handle `some b` encodes injectively as `rowP b : Path`; `none` encodes as `.null`. Array elements are never exposed as handles (accessed by `(owner, index, field)`), so `AbsReserveMaybe` reallocation cannot dangle handles.
- **Static vs runtime owner arguments** (`ownArgs(w)`):
  - `w = .root`: 0 runtime args (`o = .glob V.g` is static).
  - `w = .rootInl f n`: 1 runtime arg (`j : int` with `j < n` → `.inl (.glob V.g) f j`).
  - `w = .rootSub f fs`: 0 runtime args (`o = .sub (.glob V.g) f fs` is static).
  - `w = .rows ot`: 1 runtime arg (`o : h ot`, non-null `some ob` → `.row ob`).
  - `w = .inl ot f n`: 2 runtime args (`ob : h ot`, `j : int` with `j < n` → `.inl (.blk ob) f j`).
  - `w = .sub ot f fs`: 1 runtime arg (`ob : h ot`, non-null `some ob` → `.sub (.blk ob) f fs`).
- **Field target `FTgt`**: `.root` (0 runtime args) or `.row (t : Fin V.np)` (1 runtime arg `b : h t`). Field type `FieldTy`: `.scalar (st : ScalarTy)` or `.upptr (pt : Fin V.np)`.
- **Calling-convention shims (`StoreCfg`, `GOp`, `allShims`, `storeProg`)**: `VLang.Compile.Iface` always passes `instV` first and `u64` for all integers. A pure `StoreCfg V` selects the instance type `instTy`, enabled pools (`poolAllocOk`, `poolDelOk`, `poolRsvOk`), registered scalar/pool-pointer fields on all six `Own` targets (`fields`), enabled arrays (`aryOk`, `aryFields`), registered `rpascal` `Smallstr` fields (`strFields`), and per-index metadata (`ixMeta : Fin V.ni → Option IxMeta`, with constructors `IxMeta.{rbtree, llist, ohash, thash, thashNu, thashStr, thashStrNu, bheap}` and `IxCapCfg.{const, field, halfField}`). `GOp V cfg` enumerates all 32 operations (`allOps`), `allShims V cfg : List FunDef` emits C-subset shims `gs_*(_inst, ...)` for every enabled op (narrowing `u64 → u8/u32` under `pre`, widening `u8/u32 → u64` on return, calling AMCC's generated function — including 2-statement `gs_*_AbsReserveMaybe` shims for `ixReserveMaybe` and 1-statement `gs_*_Release` shims for `ixRelease` delegating directly to the generated `<Field>_AbsReserveMaybe` / `<Field>_Release` functions — or reading/writing `own->...f` / `qFind(o, i)->f`), and `storeProg V cfg := withShims p (allShims V cfg)`. Every shim passes `shimC17Ok` (`allShims_c17Ok`), so `c17Ok_storeProg` proves `C17Ok (storeProg V cfg) = true` from `C17Ok p = true` and `(storeProg V cfg).wf = true`. At the unified `GVal` boundary, `pre V cfg db op vs` additionally checks the op's `StoreCfg` enable flag and non-negative integer parsing (`parseNatVal` / `GVal.toFVal` require `0 ≤ x`). `storeK V` provides a single uniform call-depth budget (`≥ 5` and `≥ max ((V.ix k).kIns + 1) ((V.ix k).kRem + 1)` for all `k : Fin V.ni`), and `op_shim_callAt` proves the unified trap-free `callAt` refinement over any `q` with `ExtOf (storeProg V cfg) q` given `StoreProofs V cfg`.

## 6. Operations and laws (32 operations)

| Static op (`GOp V`) | Runtime args → Result | Computable `pre` (on `db : View.State`) | Spec-level Effect (on `db'`, allocator-free) | Footprint (Frame) | Resource / Run-level exact law (on `GState V`) |
| --- | --- | --- | --- | --- | --- |
| **Pools (`Tpool`)** | | | | | |
| `poolAllocMaybe (t : Fin V.np)` | `ownArgs(V.poolOwn t)` → `h t` | `isOwnerB db (V.poolOwn t) po` *(reduces to `true` for root pools)* | Grant: `some b`, `∀ t' o', b ∉ db.live t' o'`, `db' = V.allocAt db t po b`. Refuse: `none`, `db' = db`, `db.free t po = []`. | `{pool t po, val o' _ (OfRow b o'), sval o' _ (OfRow b o'), ix _ o' (OfRow b o'), ary _ o' (OfRow b o'), alloc}` (`{alloc}` on refuse) | If `free t po = b :: _`: returns `some b`, `ah`/`next` unchanged. If `free t po = []`: grants `next` (`next' = next + 1`, `ah' = .alloc req next :: ah`) iff `al.grant ah req = true`; else `none` (`ah' = .refuse req :: ah`). Never traps. |
| `poolDelete (t : Fin V.np)` *(requires static `V.flatB t = true`)* | `ownArgs(V.poolOwn t) ++ [b : h t]` → `none` | `isOwnerB db (V.poolOwn t) po ∧ b ≠ none ∧ (db.live t po).contains b ∧ notInAnyIxB db b ∧ ownedIxsEmptyB db t b ∧ ownedIxsUnallocB db t b ∧ ownedTarysUnallocB db t b ∧ ownedPoolsEmptyB db t b` | `db' = V.deallocAt db t po b` (`b` moves from `live t po` to head of `free t po`). | `{pool t po}` | Matches generated `Tpool.Delete` (both with and without `Unxref`): never calls `.free`. `ownedIxsUnallocB` prevents leaking a live index buffer (call `ixRelease` first); `ownedTarysUnallocB` prevents leaking a `Tary` block (call `aryRelease` first); `ownedPoolsEmptyB` prevents orphaning or leaking child-pool blocks (Section 8, Section 10.5). Static `V.flatB t = true` allows top-level fields, direct fields of declared `Inlary` struct elements, and leaves of declared embedded `Val` structs (`V.subs t`). `ah`/`next` unchanged; never traps. |
| `poolReserve (t : Fin V.np)` | `ownArgs(V.poolOwn t) ++ [n : int]` → `int` | `isOwnerB db (V.poolOwn t) po ∧ n < 2^32` | Returns `k ≤ n`, `∃ fresh` (`fresh.length = k`, `fresh.Nodup`, `∀ b ∈ fresh, ∀ t' o', b ∉ db.free t' o' ∧ b ∉ db.live t' o'`), `db' = poolReserveDb V db t po fresh` (`fresh ++ db.free t po`). | `{pool t po, alloc}` | Calls generated `Tpool.Reserve(po?, n)` and simulates `n` consecutive `⟨.strct e, none⟩` grants in `poolReserveSim`, pushing `freshRows next k` onto `free t po` and stopping at the first refusal (`next' = next + k`). Never traps. |
| **Scalar / Pool-pointer fields (all 6 `Own` targets)** | | | | | |
| `fieldGet (w : Own V.np) (f : Ident) (ft : FieldTy)` | `ownArgs(w)` → `valTy(ft)` | `ownHasFieldB w f ∧ isOwnerB db w o ∧ (decFieldVal ft (db.val o f)).isSome` | Returns decoded `db.val o f`, `db' = db`. | `∅` | Pure read (widening `u8`/`u32` → `u64` at shim ABI); reaches root, pool-row, embedded `Val` struct chains, and inline array elements; `ah`/`next` unchanged; never traps. |
| `fieldSet (w : Own V.np) (f : Ident) (ft : FieldTy)` | `ownArgs(w) ++ [v]` → `none` | `ownHasFieldB w f ∧ isOwnerB db w o ∧ fitsFTB ft v ∧ (w ≠ .rows t ∨ fieldFreeB f ∨ rowFieldSafeB t f ∨ (st ≠ .bool ∧ keyWriteScalarAtB t st f ∧ writeKeyOkB db f b))` | `db' = db.setVal o f (encFieldVal ft v)`. | `{val o f}` | In-place write (narrowing `u64` → `u8`/`u32` at shim ABI); unconditional on non-`.rows` targets; `ah`/`next` unchanged; never traps. |
| **Arrays (`Tary`)** | | | | | |
| `aryReserveMaybe (ai : Fin V.tarys.length)` | `ownArgs(w) ++ [n : int]` → `bool` | `isOwnerB db w o ∧ n ≤ 2^29` | `true`: `ary' = ary`, `n ≤ amax'`, `amax ≤ amax'`. `false`: `db' = db`, `amax < n`. | `{ary c o, alloc}` (`{alloc}` on refuse; `∅` if `n ≤ amax`) | If `n ≤ amax`: returns `true`, `st' = st`. Else `nm := max (max (2·amax) n) 4`, `req := ⟨.strct c.elem, some nm⟩`: grants `B' = some next`, `mx' = nm`, `next' = next + 1`, `ah' = (match ablk with some ob => [.free ob] \| none => []) ++ [.alloc req next] ++ ah` iff `al.grant ah req = true`; else `false` (`ah' = .refuse req :: ah`). Never traps. |
| `aryAllocRoom (ai : Fin V.tarys.length)` | `ownArgs(w)` → `int` | `isOwnerB db w o ∧ len < 2^29 ∧ len < db.amax c o` | Returns `len`; `db' = V.tupd db c o (ary ++ [zrow]) ablk amax`. | `{ary c o}` | Uses reserved room: no alloc/free (`ablk`, `amax`, `ah`, `next` unchanged); never traps. |
| `aryN (ai : Fin V.tarys.length)` | `ownArgs(w)` → `int` | `isOwnerB db w o` | Returns `(db.ary c o).length`, `db' = db`. | `∅` | Pure read; never traps. |
| `aryGetField (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)` | `ownArgs(w) ++ [i : int]` → `valTy(st)` | `isOwnerB db w o ∧ i < (db.ary c o).length ∧ (leafOf c V.structs (db.ary c o)[i] f >>= decFieldVal (.scalar st)).isSome` | Returns decoded `leafOf c V.structs (db.ary c o)[i] f`, `db' = db`. | `∅` | Pure read; no escaping element pointer; never traps. |
| `arySetField (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)` *(requires static `hasTaryLeafB V c f = true`)* | `ownArgs(w) ++ [i : int, v]` → `none` | `isOwnerB db w o ∧ i < (db.ary c o).length ∧ fitsFTB (.scalar st) v` | `db' = V.tset db c o i f (encFieldVal (.scalar st) v)`. | `{ary c o}` | In-place write; no alloc/free; never traps. |
| `aryRemoveLast (ai : Fin V.tarys.length)` | `ownArgs(w)` → `none` | `isOwnerB db w o` | `db' = V.tupd db c o ary.dropLast ablk amax`. | `{ary c o}` | Keeps block & room; no alloc/free; never traps. |
| `aryRemoveAll (ai : Fin V.tarys.length)` | `ownArgs(w)` → `none` | `isOwnerB db w o` | `db' = V.tupd db c o [] ablk amax`. | `{ary c o}` | Keeps block & room; no alloc/free; never traps. |
| `aryRelease (ai : Fin V.tarys.length)` | `ownArgs(w)` → `none` | `isOwnerB db w o` | `db' = V.tupd db c o [] none 0` (frees backing array block if allocated). | `{ary c o, alloc}` | Calls generated `<Owner>_<fld>_Release`: if `db.ablk c o = some ob`, emits `.free ob` on `ah` and resets `elems = NULL, n = 0, max = 0`; if `none`, leaves `ah` unchanged. `next` unchanged; never traps. Enables subsequent `poolDelete` on row owners. |
| **Generic `VIx` index ops (all 6 `VIx` kinds: `Llist`, `Rbtree`, `Ohash`, `Thash`, `ThashNu`, `Bheap`)** | | | | | |
| `ixInsert (k : Fin V.ni)` | `ownArgs(V.own k) ++ [b : h (V.elem k)]` → `none` | `isOwnerB db (V.own k) o ∧ (db.live (V.elem k)).contains b ∧ notInIxB db k b ∧ okBoundB db k o ∧ fitB db k o b` | `db' = db.setIx k o ((V.ix k).insN (V.key db k) (db.ix k o) b)`. | `{ix k o}` | For `noGrow = true` (`Rbtree`, `Llist`): no alloc/free, never traps. For growing kinds (`Ohash`, `Thash`, `ThashNu`, `Bheap`): `okBoundB` requires `len + 1 ≤ db.cap k o` and `fitB` enforces unique keys on `Ohash`/`Thash`, so `Reserve(1)` takes the no-growth path — no alloc/free (`ah`, `next`, `cap` unchanged) and never traps. |
| `ixRemove (k : Fin V.ni)` | `ownArgs(V.own k) ++ [b : h (V.elem k)]` → `none` | `isOwnerB db (V.own k) o ∧ (db.ix k o).contains b` | `db' = db.setIx k o ((db.ix k o).erase b)`. | `{ix k o}` | No alloc/free across all 6 `VIx` kinds; `cap` unchanged; never traps. |
| `ixN (k : Fin V.ni)` *(requires `(V.ix k).cntF = some f`; holds for all 6 `VIx` kinds)* | `ownArgs(V.own k)` → `int` | `isOwnerB db (V.own k) o ∧ (db.ix k o).length < 2^32` | Returns `(db.ix k o).length`, `db' = db` (via `VIx.cntF`/`cntRead`). | `∅` | Pure read (all 6 `VIx` kinds); `u32 → u64` widening exact under `len < 2^32`; never traps. |
| `ixCap (k : Fin V.ni)` *(requires `IxCapSource`: `const`, `field`, or `halfField`; holds for all 6 `VIx` kinds)* | `ownArgs(V.own k)` → `int` | `isOwnerB db (V.own k) o ∧ db.cap k o < 2^32` | Returns `db.cap k o`, `db' = db` (`2^29` for `Llist`/`Rbtree`, `max` for `Bheap`, `buckets_n` for `Thash`/`ThashNu`, `slots_n >> 1` for `Ohash`). | `∅` | Pure read across all 6 `VIx` kinds; never traps. |
| `ixFirst (k : Fin V.ni)` *(any `HasFirst V k`)* | `ownArgs(V.own k)` → `h (V.elem k)` | `isOwnerB db (V.own k) o` | Returns `(db.ix k o).head?`, `db' = db`. | `∅` | Pure read (`Rbtree`, `Llist`); never traps. |
| `ixNext (k : Fin V.ni)` *(any `HasNext V k`)* | `[b : h (V.elem k)]` → `h (V.elem k)` | `(ownersOf db (V.own k)).any (fun o => (db.ix k o).contains b)` | Returns `nextAfter (db.ix k o) b` for the **unique** owner `o` whose list contains `b` (uniqueness by `DbInv.ixUniq` / `VSch.AbsF.uniq`: `b ∈ s.ix k o → b ∈ s.ix k o' → o = o'`), `db' = db`. | `∅` | Pure read (`Rbtree`, `Llist`); never traps. |
| **`Rbtree`-specific ordered reads (`IsRbtree V k`, integer key `t.kt ≠ .bool`)** | | | | | |
| `rbLast (k : Fin V.ni)` | `ownArgs(V.own k)` → `h (V.elem k)` | `isOwnerB db (V.own k) o` | Returns `(db.ix k o).getLast?`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbPrev (k : Fin V.ni)` | `[b : h (V.elem k)]` → `h (V.elem k)` | `(ownersOf db (V.own k)).any (fun o => (db.ix k o).contains b)` | Returns `prevB none (db.ix k o) b` for the **unique** owner `o` whose list contains `b` (uniqueness by `VSch.AbsF.uniq`: `b ∈ s.ix k o → b ∈ s.ix k o' → o = o'`), `db' = db`. | `∅` | Pure read; never traps. |
| `rbFind (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `(db.ix k o).find? (fun b => V.key db k (rowP b) == key)`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbFirstGe (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `(db.ix k o).find? (fun b => decide (key ≤ V.key db k (rowP b)))`, `db' = db`. | `∅` | Pure read; never traps. |
| `rbLastLt (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` | Returns `((db.ix k o).filter (fun b => decide (V.key db k (rowP b) < key))).getLast?`, `db' = db`. | `∅` | Pure read; never traps. |
| **Hash key lookup (`HasHashFind V k` / `HasHashFindStr V k kf`: `Ohash`, unique scalar `Thash`, unique string `Thash`)** | | | | | |
| `hashFind (k : Fin V.ni)` | `ownArgs(V.own k) ++ [key : int]` (scalar) or `ownArgs(V.own k) ++ [probe : h (V.elem k)]` (string) → `h (V.elem k)` | `isOwnerB db (V.own k) o ∧ fitsScalarB kt key` (scalar) or `isOwnerB db (V.own k) o ∧ (V.allLive db (V.elem k)).contains kb` (string) | Returns `(db.ix k o).find?` matching `key` (scalar) or `db.sval (.row kb) kf` (string), `db' = db`. | `∅` | Pure read (calls `<Ix>_Find`); never traps. |
| **Non-trapping index capacity growth & buffer release (`HasIxReserve V k rk`: `Ohash`, `Thash`, `ThashNu`, `Bheap`)** | | | | | |
| `ixReserveMaybe (k : Fin V.ni)` | `ownArgs(V.own k) ++ [n : int]` → `bool` | `isOwnerB db (V.own k) o ∧ n ≤ 2^29` | `true`: `ix' = ix`, `n ≤ cap'`, `cap ≤ cap'`, `db' = db.setIxCB k o (db.ix k o) cap' blk'`. `false`: `db' = db`, `cap < n`. | `{ix k o, alloc}` (`{alloc}` on refuse; `∅` if `n ≤ cap`) | If `n ≤ cap`: returns `true`, `st' = st`. Else allocates backing table (`Thash`/`ThashNu`: `nextPow2Ge4 n` bucket pointers; `Ohash`: `nextPow2Ge4 (2·n)` slots, giving `cap' = nextPow2Ge4 (2·n) / 2`; `Bheap`: `max (max (2·cap) n) 4` element pointers): grants `iblk' = some next`, `cap' = ixGrowthCap rk cap n`, `next' = next + 1`, `ah' = (match iblk with some ob => [.free ob] \| none => []) ++ [.alloc req next] ++ ah` iff `al.grant ah req = true`; else returns `false` with `ah' = .refuse req :: ah`. Never traps. |
| `ixRelease (k : Fin V.ni)` | `ownArgs(V.own k)` → `none` | `isOwnerB db (V.own k) o ∧ (db.ix k o).isEmpty` | `db' = db.setIxCB k o [] 0 none` (frees backing table if allocated). | `{ix k o, alloc}` | Calls generated `<Owner>_<ix>_Release(own...)`: if `db.iblk k o = some ob`, records `.free ob` on `ah` and resets buffer pointer to `NULL` and capacity to `0`; if `none`, leaves `ah` unchanged. `next` unchanged; never traps, never allocates. Enables subsequent `poolDelete` on row owners (establishing `ownedIxsUnallocB`). |
| **Strings (`rpascal` `Smallstr` on pool rows, `StoreCfg.strFields`)** | | | | | |
| `strClear (si : Fin cfg.strFields.length)` | `[b : h t]` → `none` | `(V.allLive db t).contains b ∧ writeStrKeyOkB db t f b` | `db' = db.setSVal (.row b) f []`. | `{sval (.row b) f}` | Calls `<Elem>_<f>_Init(row)`; `ah`/`next` unchanged; never traps. |
| `strPush (si : Fin cfg.strFields.length)` | `[b : h t, c : int]` → `none` | `(V.allLive db t).contains b ∧ c < 256 ∧ writeStrKeyOkB db t f b` | `db' = db.setSVal (.row b) f (Smallstr.addM N (db.sval (.row b) f) (UInt8.ofNat c))` (clips silently when length reaches `N`). | `{sval (.row b) f}` | Calls `<Elem>_<f>_Add(row, (uint8_t) c)`; `ah`/`next` unchanged; never traps. |
| `strLen (si : Fin cfg.strFields.length)` | `[b : h t]` → `int` | `(V.allLive db t).contains b` | Returns `(db.sval (.row b) f).length`, `db' = db`. | `∅` | Pure read (calls `<Elem>_<f>_N(row)`); never traps. |
| `strGetByte (si : Fin cfg.strFields.length)` | `[b : h t, i : int]` → `int` | `(V.allLive db t).contains b ∧ i < (db.sval (.row b) f).length` | Returns `((db.sval (.row b) f).getD i 0).toNat`, `db' = db`. | `∅` | Pure read (`(uint64_t) row->f[(uint32_t) i]`); never traps. |
| `strEq (si : Fin cfg.strFields.length)` | `[b1 : h t, b2 : h t]` → `bool` | `(V.allLive db t).contains b1 ∧ (V.allLive db t).contains b2` | Returns `decide (db.sval (.row b1) f = db.sval (.row b2) f)`, `db' = db`. | `∅` | Pure read (bounded loop comparing `n_f` and bytes `0..n_f-1`); never traps. |

## 7. Design rationale: per-index `ixInsert` vs composite `rowXref`

`GStore` exposes per-index `ixInsert k` rather than a composite `rowXref t` wrapping AMCC's generated `<Elem>_XrefMaybe`. This is a deliberate design choice supported by four technical reasons and empirical inspection of `stream-engine`:

1. **Static, single-slot footprint**: `ixInsert k` has the single-slot footprint `{.ix k o}` regardless of schema shape. A composite `rowXref t` would have a state-dependent footprint folding over every xref of pool `t`, evaluating arbitrary `Cond` expressions and decoding untyped `via` up-pointers from `db.val (.row b) via` just to name which owners are touched — complicating every client's `SameOutside` frame reasoning.
2. **Typed owner handles without `via` plumbing**: VLang programs already hold typed owner handles (`h ot`). With `ixInsert k`, clients pass the owner handle directly and never need to populate or maintain `via` pointer fields solely for `XrefMaybe` dispatch (and `poolDelete` already checks `notInAnyIxB` before calling `Delete`, so `Unxref` is a no-op on already-removed rows).
3. **Strict superset of `XrefMaybe` behavior**: Real `stream-engine` handlers sometimes re-index an existing row into a single index without running full `XrefMaybe` (e.g. `cm_store.c:324` calling `Replica_tr_seg_Insert` when recycling a spare segment). Per-index `ixInsert`/`ixRemove` handles both single-index updates and multi-index insertion uniformly.
4. **Empirical distribution in `stream-engine` and trap-freedom**: Across all active `stream-engine` roles (`appender`, `cmdst`, `committer`, `msgstore`, `repair`), 15 of 16 indexed row types have exactly 1 xref (with unconditional `inscond:true`), so `XrefMaybe` is literally a 1-index insert. The sole 2-index row type (`Strm` in `appender.ssim`) has one `Rbtree` and one `Ohash` (`unique:Y`); in VLang, checking `hashFind == null` before calling `ixInsert` on the `Ohash` and `Rbtree` gives identical all-or-nothing refusal with zero trap risk. By contrast, AMCC's `XrefMaybe` calls `InsertMaybe` without a non-trapping reserve check (trapping on hash growth refusal), and `Laws.xrefMaybe_callAt` only lifts the success (`true`) branch.

## 8. Known limits and follow-ups

- **Deleting a row that owns a `Tpool` (`ownedPoolsEmptyB`)**: A row-owned `Tpool` has `Alloc`, `AllocMaybe`, `Reserve`, and `Delete`, and no operation that frees its free-list blocks back to the allocator (matching `amc`'s `Tpool`). `poolDelete_pre` therefore requires `ownedPoolsEmptyB db t b = true` (`live t' o = [] ∧ free t' o = []` for every pool owned by `b`): a row whose owned pools have ever been allocated or reserved cannot be deleted through `poolDelete` in release 1.1.0. Adding deletion of such rows would require a `Tpool` `Release` function that walks and frees the free-list blocks, its proof, and a store op.
- **Deleting a row that owns a `Tary` or index (`Thash`/`Ohash`/`Bheap`) buffer**: `<Field>_Release` (for `Tary`, `Thash`, `Ohash`, and `Bheap`) is an AMCC addition not emitted by `amc`. Unlike `amc` — whose `Tpool::Delete` runs the row destructor (`Uninit`) and frees owned buffers — AMCC's `Tpool.Delete` does not free a row's owned `Tary` or index buffers (and `AllocMaybe` zeroes a reused row's fields). `poolDelete_pre` therefore requires both `ownedTarysUnallocB db t b = true` and `ownedIxsUnallocB db t b = true`, matching `Tpool.Delete`. Callers that allocate a `Tary` or grow a `Thash`/`Ohash`/`Bheap` on a row and later delete that row must empty the index and call `Release` (`aryRelease ai` / `ixRelease k`) first, which frees the backing block and resets the fields to start-state zeros, establishing `ownedTarysUnallocB` and `ownedIxsUnallocB`.
- **Growing and releasing hash/heap capacity**: `ixInsert` on growing indexes (`Ohash`, `Thash`, `ThashNu`, `Bheap`, and string-keyed `Thash`) checks `len + 1 ≤ db.cap k o` via `okBoundB`, keeping `ixInsert` trap-free and allocator-free. Clients grow hash/heap capacity dynamically via the non-trapping `ixReserveMaybe k` operation (Section 6, analogous to `aryReserveMaybe`), whose 2-statement shim delegates directly to `<Field>_AbsReserveMaybe(owner…, n)`, and return the buffer of an empty index via `ixRelease k` (1-statement shim delegating to `<Field>_Release(owner…)`), with backing block identity tracked in `View.State.iblk` (observed in `SlotVal.ix`) and coupled to `Valloc.Heap` via `Amcc.Alloc.vmachine_free_alloc_heap`.
- **String-keyed `Thash` (`rpascal` `Smallstr` keys)**: tracked in `VSch.strFlds`, `View.State.sval`, and `Slot.sval` (with `Amcc.View.IxStr` providing `thashStrV`, `thashStrNuV`, and alloc-free insert lemmas). Unique string-keyed `Thash` checks string-key freshness in `fitB` against `db.sval (.row r) kf`, supports `ixInsert`/`ixRemove`/`ixN`/`ixCap`/`ixReserveMaybe` via `IxMeta.thashStr` / `ixProof_thashStr` / `ixProof_thashStrNu`, and clears new rows' tracked `Smallstr` fields to `[]` on `poolAllocMaybe`.
- **Additional containers (`Wheel`, `Lru`, `Ufind`, `Winmm`, `Rangemap`)**: each adds a constructor to `Slot`/`SlotVal` and a case to `read` without modifying any existing op statement or frame law.

## 9. Per-schema discharge, generated `<Stem>Store.lean`, `ProgExt` lifting, and end-to-end clients

- **Universal discharge (no per-lemma `rfl`/`decide` re-evaluating `genSchema`)**:
  - Function lookups (`lookupFun`) come universally from `hgen : genSchema d0 = .ok p` + `hwf : p.wf = true` via `SsimGuarantee.genSchema_field_lookupFun` (+ `genSchema_unxref_lookupFun`) and `lookupFun_shim_of_ext`.
  - `C17Ok (storeProg V cfg) = true` comes universally from `C17Safety.genSchema_c17Ok` + `c17Ok_storeProg` (`allShims_c17Ok`); `(storeProg V cfg).wf` and `PrintableOk (storeProg V cfg)` are checked once per schema via `FastCheck` (with `normPrint := normSeq ∘ normU8Band` normalizing both `u8` bitwise-and promotions and left-nested statement sequences).
  - **Generated `<Stem>Store.lean` and kernel-checked coverage**: `amcc --ssim` emits `<Stem>Store.lean` alongside `<Stem>View.lean`, defining `storeCfg : StoreCfg view`, `storeProofs : StoreProofs view storeCfg`, `storeProg_wf`, `storeProg_c17Ok`, named index/array/field aliases (`p_*`, `i_*`, `a_*`, `f_*`, `af_*`), `storeDeclaredPools`/`storeDeclaredIxs`/`storeDeclaredTarys`/`storeExclusions`, and `theorem store_coverage_complete : storeCoverageOk ... = true := by decide`. `scripts/store-coverage.sh` (invoked by `scripts/schema-proofs.sh`) cross-checks those lists against the raw `.ssim` file so no pool, index, or `Tary` can be silently omitted.
- **Program extension (`Amcc.Logic.ProgExt`)**: every `callAt` theorem in `GStore` (`op_shim_callAt`) is stated over any `q` with `ExtOf (storeProg V cfg) q` via `callAt_extOf` and `extOf_trans`; the `VLang` wrapper provides `Iface.liftExt` for linking compiled VLang/app code.
- **End-to-end VLang clients**:
  - `contrib/vlang/VLang/AmccStoreClient.lean` (`reserve_append_index`, `release_and_delete_seg`) on `committer.ssim` using generated `CommitterStore` (`p_Seg`, `a_Seg_hdr`, `i_Replica_tr_seg`), deleting the fresh `Seg` row via `poolDelete p_Seg` on `aryReserveMaybe` refusal and exercising `aryRelease a_Seg_hdr` + `poolDelete p_Seg`, compiled via `VLang.Compile.compile_correct` + `Iface.liftExt` and transferred to ISO C17 via `compile_correct_c17_normPrint`.
  - `contrib/vlang/VLang/ExchangeStoreClient.lean` (`order_lifecycle`) on `exchange.ssim` using generated `ExchangeStore`, allocating and deleting an `Order` in the row-owned pool `Partition.order` (`p_Order`), setting `Order.id`, and inserting/removing in `Book.ind_order` (`Thash`) and `Level.zd_order` (`Llist`), compiled and transferred to ISO C17 via `compile_correct_c17_normPrint`.

## 10. Design for Row-Owned Pools and Embedded/Root-Inline Owners (Gaps 1 & 2, implemented)

This section specifies how `Amcc.View` and `Amcc.View.GStore` generalize from root-only pools and row/row-inline owners to:
- **Gap 1**: `Tpool` fields owned by a row (or any `Own` object), such as `Partition.{order,level,frame,symbol,book,asset,account,balance,hold}` in `exchange.ssim`.
- **Gap 2**: indexes, arrays, and pools owned by an inline array element of the root (`Book.side` in `book.ssim`, `Root.group` in `round1.ssim`) or by a struct value embedded by `reftype:Val` in a row or in the root (`Partition.call`, `Partition.call.{cascade,prclass,uncross}` in `exchange.ssim`).

The guiding principle is **root is just one more owner**: a root pool has `poolOwn t = .root`, so its runtime ABI, C shim signature, and zero-argument owner prefix stay unchanged.

### 10.1 Objects (`Obj`), owners (`Own`), and schema metadata (`VSch`)

1. **`Obj` (`Amcc/View/Obj.lean`)**: `Obj.inl (r : Root) (f : Ident) (i : Nat)` already supports both `.blk b` and `.glob g`. Add one constructor for non-empty embedded struct value chains:
   ```lean
   inductive Obj where
     | row  (b : Nat)
     | glob (g : Ident)
     | inl  (r : Root) (f : Ident) (i : Nat)
     | sub  (r : Root) (f : Ident) (fs : List Ident)
     | elem (b i : Nat)
   ```
   with `(Obj.sub r f fs).path = ⟨r, .fld f :: fs.map .fld⟩`. Because the path starts with `.fld f` (never `.idx`), `AFree A (.sub r f fs) g` holds unconditionally. Two object-field paths `(x, a)` and `(y, b)` clash (`ofp_clash`) only if `(x = y ∧ a = b)` or one's `(obj, field)` is a strict prefix of the other's `obj` through a declared inline array (`InlAt`) or declared embedded struct (`SubAt`). `OfRow b` extends to `.sub (.blk b') _ _ := (b' = b)`.

2. **`Own` (`Amcc/View/Abs.lean`)**: extend `Own np` with root-inline and embedded-struct owners:
   ```lean
   inductive Own (np : Nat) where
     | root
     | rootInl (f : Ident) (n : Nat)
     | rootSub (f : Ident) (fs : List Ident)
     | rows    (t : Fin np)
     | inl     (t : Fin np) (f : Ident) (n : Nat)
     | sub     (t : Fin np) (f : Ident) (fs : List Ident)
   ```
   Runtime owner arguments (`OwnArg`, `ownArgTys`, `ownParams`, `ownCallExprs`):
   - `.root` → `[]` (0 args; C global `V.g`).
   - `.rootInl f n` → `[.int]` (`oidx : u64` narrowed to `_oi : u32`; C `&g_Root.f[_oi]`, checked `j < n ∧ j < 2^32`).
   - `.rootSub f fs` → `[]` (0 args; C `&g_Root.f.fs...`).
   - `.rows t` → `[.h t]` (`own : T*`; C `own`).
   - `.inl t f n` → `[.h t, .int]` (`own : T*`, `oidx : u64`; C `&own->f[_oi]`).
   - `.sub t f fs` → `[.h t]` (`own : T*`; C `&own->f.fs...`).

3. **`VSch` (`Amcc/View/Abs.lean`)**: add fields with backwards-compatible defaults so root-only schemas keep their existing shape:
   - `poolOwn : Fin np → Own np := fun _ => .root` (owner kind of each `Tpool`);
   - `rootInls : List (Ident × Nat) := []` (fixed inline arrays on the root);
   - `rootSubs : List (List Ident) := []` and `subs : Fin np → List (List Ident) := fun _ => []` (prefix-closed lists of non-empty embedded struct field-paths on the root and on each pool's rows).

4. **Acyclic pool hierarchy & topological order**: `viewFile`/`storeFile` discover pools by BFS from the root, so any parent pool `pt` owning pool `t` satisfies `pt.val < t.val`. `NamesOk` checks `poolOrdOk : ∀ t pt, (V.poolOwn t).parentPool = some pt → pt.val < t.val` (decidable by `decide`), plus:
   - `poolGlob`: `(V.pool t).glob = some V.g` when `V.poolOwn t = .root`, else `none`;
   - pool head disjointness against row/owner index fields (`free`, `freeR`), value fields (`freeV : freeF ∉ valNames`), inline arrays (`freeInl`), embedded structs (`freeSub`), and other pools on potentially identical owners;
   - `ZeroOk` checks that clearing a row of pool `pt` zeroes every owned pool's head `freeF (V.pool t')` to `.null`, as well as every owned index's `oz` and owned `Tary`'s `taryZ` across `.rows`, `.inl`, and `.sub` paths;
   - `LeafB` admits embedded struct leaf paths `(p ++ [g]).map .fld` with `p ∈ V.subs t` and `p ++ [g] ∉ V.subs t`, so rows containing embedded value structs (like `Partition` in `exchange.ssim` and `Account` in `wide.ssim`) satisfy `V.flatB t = true`.

### 10.2 Per-owner `live`/`free` in `View.State` and computable live-row enumeration

`View.State np ni` indexes pool lists by owner object, uniform with `ix` and `cap`:

```lean
structure State (np ni : Nat) where
  live : Fin np → Obj → List Nat
  free : Fin np → Obj → List Nat
  val  : Obj → Ident → Value
  ix   : Fin ni → Obj → List Nat
  cap  : Fin ni → Obj → Nat
  ary  : FieldCtx → Obj → List Tary.Row := fun _ _ => []
  ablk : FieldCtx → Obj → Option Nat := fun _ _ => none
  amax : FieldCtx → Obj → Nat := fun _ _ => 0
```

Using fuel `t.val + 1` (exact under `poolOrdOk`), `VSch` defines two computable helpers:
- `V.allLive s t : List Nat` — all live rows of pool `t` across all live owners `o ∈ V.ownersOf s (V.poolOwn t)`. When `V.poolOwn t = .root`, `V.allLive s t` is **definitionally (`rfl`) equal to** `s.live t (.glob V.g)`.
- `V.ownersOf s w : List Obj` — all live owners of kind `w` (e.g. `[.glob V.g]` for `.root`, `(V.allLive s t).map .row` for `.rows t`, `(V.allLive s t).map (fun b => .sub (.blk b) f fs)` for `.sub t f fs`, etc.).

`V.OwnerK s w o` is membership in `V.ownersOf s w` (`isOwnerB V s w o = true ↔ V.OwnerK s w o`), and `V.ValAt s`, `AbsF.live`, `AbsF.ready`, `AbsF.clear` refer to `V.allLive s t` (so an index or field operation on element pool `t` accepts any live row of `t` regardless of which owner's pool allocated it, matching the C functions `Book_ind_order_InsertMaybe(book, order)` and `order->f`).

Convenience state transitions:
- `V.allocAt s t po b` adds `b` to `s.live t po`, pops `s.free t po`, and zeroes `val`/`cap`/`ary`/`ablk`/`amax` on all objects `o'` with `OfRow b o'` (leaving all other `(t', po')` untouched).
- `V.deallocAt s t po b` erases `b` from `s.live t po` and conses `b` onto `s.free t po`.
- `V.alloc s t b := V.allocAt s t (.glob V.g) b` and `V.dealloc s t b := V.deallocAt s t (.glob V.g) b` remain as root-pool abbreviations.

### 10.3 Pool operations (`poolAllocMaybe`, `poolDelete`, `poolReserve`) and footprint slots

1. **Owner naming in `GOp`**: `GOp.poolAllocMaybe t`, `GOp.poolDelete t`, and `GOp.poolReserve t` take `ownArgTys (V.poolOwn t)` as their leading runtime arguments:
   - `poolAllocMaybe t`: `ownArgTys (V.poolOwn t) → h t`
   - `poolDelete t`: `ownArgTys (V.poolOwn t) ++ [h t] → none`
   - `poolReserve t`: `ownArgTys (V.poolOwn t) ++ [int] → int`

   For any root pool (`V.poolOwn t = .root`), `ownArgTys .root = []`, so the runtime argument list, result type, and generated C shim `gs_<Pool>_{AllocMaybe,Delete,Reserve}` are **identical** to the root-only design. For a row-owned pool such as `Partition.order`, the caller passes the owning `Partition` handle as the first argument (`[part]` / `[part, ord]` / `[part, n]`), and the shim forwards `own` (or `&own->...`) to AMCC's generated `Partition_order_{AllocMaybe,Delete,Reserve}`.

2. **Footprint slots (`Slot V`)**: the pool slot becomes per-owner:
   ```lean
   | pool (t : Fin V.np) (o : Obj)
   ```
   with `read V (.pool t o) st = .pool (st.db.live t o) (st.db.free t o)`. `sameOutside_empty` continues to enforce completeness over every field of `GState V`.
   - `poolAllocMaybe t oa` (resolving to owner `po`, returning `some b`): footprint is `{.pool t po, .val o' _ (OfRow b o'), .ix _ o' (OfRow b o'), .ary _ o' (OfRow b o'), .alloc}` (on refuse: `{.alloc}`). Because `DbInv.poolEmpty` guarantees `live t' o' = [] ∧ free t' o' = []` for every `OfRow b o'` before allocation, `V.allocAt` does not mutate any other `.pool t' o'` slot; the freshly zeroed `o'->free = NULL` immediately satisfies `PoolRep ... [] []`.
   - `poolDelete t oa mb` (resolving to owner `po`): footprint is `{.pool t po}` alone.
   - `poolReserve t oa n` (resolving to owner `po`): footprint is `{.pool t po, .alloc}`.

### 10.4 Invariants (`AbsF`, `DbInv`, `GWf`) for rows of an owned pool

- **`AbsF`**:
  - `pool : ∀ t o, V.OwnerK s (V.poolOwn t) o → Tpool.PoolRep (V.pool t) V.structs m o.path (F t o) (s.live t o)`
  - `pempty : ∀ t o, ¬ V.OwnerK s (V.poolOwn t) o → F t o = [] ∧ s.live t o = []`
  - `freeN : ∀ t o, F t o = s.free t o`
  - `nodup : ((List.finRange V.np).flatMap fun t => (V.ownersOf s (V.poolOwn t)).flatMap fun o => F t o ++ s.live t o).Nodup`
- **`DbInv`**:
  - `nodup : ((List.finRange V.np).flatMap fun t => (V.ownersOf db (V.poolOwn t)).flatMap fun o => db.free t o ++ db.live t o).Nodup`
  - `poolEmpty : ∀ t o, ¬ V.OwnerK db (V.poolOwn t) o → db.live t o = [] ∧ db.free t o = []`
  - `ixLive : ∀ k o b, b ∈ db.ix k o → b ∈ V.allLive db (V.elem k)`
  - (`ixUniq`, `ixEmpty`, `aryEmpty`, `aryNoBlk`, `aryPos`, `aryLe` unchanged in shape, using the generalized `OwnerK` / `Owner`.)
- **`GWf`**:
  - `dbInv : DbInv V st.db`
  - `ltNext : ∀ t o b, b ∈ st.db.free t o ∨ b ∈ st.db.live t o → b < st.next`

Consequences derived directly from `DbInv` / `GWf`:
- Rows are globally unique across **all** pools and **all** owners (`b ∈ db.live t o → b ∈ db.live t' o' → t = t' ∧ o = o'`), and every live row is disjoint from every free list across all `(t, o)`.
- Every row of an owned pool `t` at owner `po` implies `V.OwnerK db (V.poolOwn t) po` (by `poolEmpty`), so no live or free row can exist inside a dead or non-existent owner.
- Deleting row `b` from pool `t` at owner `po` requires `b ∈ db.live t po` specifically (not merely `b ∈ V.allLive db t`), preventing cross-owner pool corruption in C (`Partition_order_Delete(part2, order_from_part1)` is rejected by `poolDelete_pre`).

### 10.5 Deleting a row that owns pools, indexes, or arrays

When `poolDelete t oa (some b)` is called (resolving `oa` to `po`), AMCC's generated `<Pool>_Delete(po, b)` runs `Unxref(b)` (a no-op on unindexed rows) and pushes `b` onto `po-><pool>_free`; it does **not** free any heap blocks owned by `b` (neither `Tary` backing arrays nor free-list blocks of owned `Tpool`s), and subsequent `AllocMaybe` zeroes the entire row (including all embedded structs and inline arrays). Therefore `poolDelete_pre` requires, in addition to `isOwnerB V db (V.poolOwn t) po ∧ (db.live t po).contains b ∧ notInAnyIxB V db b`:

1. **`ownedIxsEmptyB V db t b = true`**: every index owned by `b` — on `.row b`, on any `.inl (.blk b) a i`, or on any `.sub (.blk b) f fs` — is empty (`db.ix k o = []`).
2. **`ownedIxsUnallocB V db t b = true`**: every index owned by `b` — on `.row b`, `.inl (.blk b) a i`, or `.sub (.blk b) f fs` — has no allocated backing buffer (`db.iblk k o = none`; callers call `ixRelease` first; trivially `true` for `Llist`/`Rbtree`).
3. **`ownedTarysUnallocB V db t b = true`**: every `Tary` owned by `b` — on `.row b`, on any `.inl (.blk b) a i`, or on any `.sub (.blk b) f fs` — has no allocated backing block (`db.ablk c o = none`; callers call `aryRelease` first).
4. **`ownedPoolsEmptyB V db t b = true`**: every `Tpool` owned by `b` — on `.row b`, on any `.inl (.blk b) a i`, or on any `.sub (.blk b) f fs` — has both `db.live t' o = []` and `db.free t' o = []`. This preserves `DbInv.poolEmpty`, ensures no live child row is orphaned, ensures no free-list block of a child pool is leaked in C, and keeps `poolDelete_fp` to the single slot `{.pool t po}`. (For any schema with only root pools, `ownedObjsOfRow V t b .root = []`, so `ownedPoolsEmptyB` simplifies trivially to `true`.)

### 10.6 Which existing theorem statements change and why

1. **`View.State` fields `live` and `free`**: type changes from `Fin np → List Nat` to `Fin np → Obj → List Nat` so each owner of a pool has its own live and free lists. In root-only schemas, `s.live t` becomes `s.live t (.glob V.g)` (equivalently `V.allLive s t`, which is definitionally `s.live t (.glob V.g)` when `V.poolOwn t = .root`), and `s.free t` becomes `s.free t (.glob V.g)`.
2. **`Slot.pool`**: changes from `Slot.pool (t : Fin V.np)` to `Slot.pool (t : Fin V.np) (o : Obj)` so footprints distinguish different owners of the same row-owned pool.
3. **`DbInv` and `GWf`**: `DbInv.nodup` flattens over `(t, o)` pairs, `DbInv.poolEmpty` is added, `DbInv.ixLive` uses `V.allLive`, and `GWf.ltNext` quantifies over `(t, o, b)`. Derived lemmas `DbInv.live_nodup`, `DbInv.free_nodup`, `DbInv.free_not_live`, `DbInv.live_apart`, `GWf.next_not_live`, `GWf.next_not_free` take or quantify over `o : Obj` (plus `V.allLive` variants).
4. **Pool operations in `GStoreBase` and `GStore`**: `poolAllocMaybe_{pre,run,spec,fp,shim_callAt}`, `poolDelete_{pre,run,spec,fp,shim_callAt}`, and `poolReserve_{pre,run,spec,fp,shim_callAt}` take `oa : OwnArg` (and `GStore.{pre,runRaw,spec,fp}` parse `parseOwnArg (V.poolOwn t) vs` identically to `ary*` and `ix*`). For root pools (`V.poolOwn t = .root`), `GOp.args`, `GOp.res`, `VLang.Sig`, and the generated C shim signatures are **unchanged**; existing root-pool client proofs (such as `contrib/vlang/VLang/AmccStoreClient.lean`) keep their VLang programs intact and need only mechanical updates for `db.live t (.glob view.g)` and unpacking `oa = .root` in `Store.law`.
5. **View-layer pool theorems (`Alloc.lean`, `Delete.lean`, `ExactAlloc.lean`, `Laws.lean`)**: core frame and exact-alloc lemmas (`alloc_frame`, `dealloc_frame`, `pool_allocAt`, `pool_deleteAt`, `pool_reserveAt`) take owner `po : Obj` and `V.OwnerK s (V.poolOwn t) po`; root-pool convenience theorems (`V.alloc`, `V.dealloc`, `pool_alloc`, `pool_delete`, `vex_alloc`, `vex_delete`) stay available for root pools (`V.poolOwn t = .root`).
6. **`VSch.ZeroOk` and `VSch.NamesOk`**: `ZeroOk.root` generalizes to `ZeroOk.poolGlob` and adds zero-initialization checks for owned pools and `.sub` owners; `NamesOk` adds `poolOrdOk`, `freeR`, `freeInl`, `freeSub`, `subElem`, and per-owner `inlVRoot`/`subVRoot`/`subVRow`. Both remain decidable (`zeroOk_of (by decide)`, `namesOk_of (by decide)`), so generated `<Stem>View.lean` files keep the exact same `view_names` and `view_zero` proofs.

## 11. Start-State Base Case (`Amcc.View.Start`, `Codegen.CStart`)

Every operational theorem of `GStore` is an invariant preservation step (`GAbs V m st → GAbs V m' st'`). `Amcc/View/Start.lean` and `Amcc/Codegen/CStart.lean` close the base case so whole-run client proofs no longer rest on an assumed initial invariant:

1. **CSubset start memory and start state (`Amcc/View/Start.lean`)**:
   - `startMem? p al host ro : Option Mem` and total `startMem p al host ro : Mem` build the initial memory from `initGlobals p` (C17 6.7.9p10 static zero-initialisation of every global in `p.globals`), empty heap (`hp = []`, `next = 0`), empty host trace (`tr = []`), empty allocator history (`ah = []`), allocator `al`, host `host`, and initial read-only environment `ro` (`[]` when `p.ro = []`). `initGlobals_of_wf` proves `initGlobals p` always succeeds whenever `p.wf = true`.
   - `startState V al : GState V` pairs `V.empty V.rootFieldZero` with `al`, `ah = []`, and `next = 0`.
   - `V.startOkB : Bool` is a decidable structural check over `p.structs` and `p.globals` (never expanding `List.replicate` or looping over inline-array bounds, so `decide` checks it in milliseconds for every schema): it verifies that `V.g` is declared, every root-anchored pool head zeroes to `.null`, every `V.rootVals` field has a leaf zero value, every root-anchored index's `(V.ix k).oz` and every root-anchored `Tary`'s `Empty.taryZ` match the struct's zero values, and every growing index (`noGrow = false`) has `roomZ = 0`.
   - **`gAbs_startMem`**: for `hwf : p.wf = true` and `hok : V.startOkB = true`, proves `GAbs V (startMem p al host ro) (startState V al)` (lifted via `gAbs_startMem_ext` to any `q` sharing `p`'s `structs` and `globals`, such as `storeProg V cfg` or a linked VLang program).
   - **`wfStartState`** inhabits `WfState V` directly via `gAbs_gWf hord (gAbs_startMem …)`, and **`startState_empty`** proves every pool's live and free lists are empty (`V.allLive = []`), every index is empty with no backing block and capacity `roomZ` (`0` for every growing index), and every `Tary` is empty with `ablk = none` and `amax = 0`.

2. **Generated per schema (`Amcc/Gen/Statements.lean`)**:
   Every generated `<Stem>Store.lean` emits `view_startOk : view.startOkB = true := by decide`, `store_start_gAbs`, `storeProg_start_gAbs`, `storeStart (al := Alloc.always) : WfState view`, `storeStart_gAbs`, and `storeStart_empty`.

3. **ISO C17 start memory and refinement (`Amcc/Codegen/CStart.lean`)**:
   - `cStartMem? cp al host ro : Option CMem` and total `cStartMem cp al host ro : CMem` are defined **directly from the parsed C17 AST `cp : CSem.CProgram`** via `CSem.cInitGlobals cp` (`cZeroTableFwd` + `cZeroOfTy`: arithmetic scalars `0`, pointers `NULL`, structs member by member, arrays element by element, empty heap `hp = []`, `next = 0`), not from the Lean `CSubset.Program`.
   - **`cStartMem_of_printed`** and **`cStartMem_of_printed_normPrint`** prove that for any program passing `wf`, `C17Ok`, `PrintableOkFast` (or `PrintableOkFast ∘ normPrint`), and `parseC … = some cp` (with `p.ro = []` and `Host.none`/`CHost.none`), `cStartMem cp al` succeeds and satisfies `MemRep`, `MemTyped p startHeapTypes`, `AllSizesOk p startHeapTypes`, and `HostTyped p` at `startHeapTypes := fun _ => none`.
   - General variants (`cStartMem_of_resolveC`, `cStartMem_of_printed_gen`, `cStartMem_of_printed_normPrint_gen`, `cStartMem_of_resolveC_zeroRo`) cover programs with non-empty `p.ro` or `p.hosts`.

4. **VLang from-start transfer (`contrib/vlang/VLang/AmccStore.lean` & `ExchangeStoreClient.lean`)**:
   - **`compile_correct_c17_normPrint_start`** instantiates `compile_correct_c17_normPrint` at `(cStartMem cp al CHost.none [], startMem q al Host.none [], wfStartState … al, startHeapTypes)` with **no `hA`, `hht`, `hmr`, `hmt`, `has`, or `htyargs` hypotheses** (replacing `htyargs` by `hinst` for `_inst` and `hnoH` excluding forged non-null heap handles before any block is allocated).
   - **`VLang.ExchangeStoreClient.partition_new_c17_start`** (and `partition_new_c17_start_granted`) proves `vl_partition_new` on `exchange.ssim` directly from `cStartMem cp al CHost.none []` with **zero memory hypotheses** — only the allocator `al` and the C17 representation of the root pointer argument `&g_Db` remain, witnessing that all hypotheses of the store and C17 contracts are jointly satisfiable at program start.

5. **What a downstream project must still establish about its own `main` / runtime**:
   - **Clean static start (C17 6.7.9p10)**: the C runtime zero-initialises static storage (`g_<Root>`) before `main`, and no unverified C code, static constructor, or earlier call modifies `g_<Root>` or introduces unverified heap pointers before the first verified entry point is called.
   - **Read-only globals (`Program.ro`)**: every `genSchema` schema has `p.ro = []`, so `ro = []` is discharged automatically. If an extended program declares `p.ro ≠ []` and the kernel writes configuration into `ro` before the first verified call, the project must prove `EnvRep cro ro` and `EnvTyped p startHeapTypes ro (p.ro.map …)` for the populated read-only environment (if left zero-initialised, `cStartMem_of_resolveC_zeroRo` discharges both automatically).
   - **External host calls (`Program.hosts`)**: every `genSchema` schema has `p.hosts = []`, so `Host.none`/`CHost.none` discharge `HostRep` and `HostTyped` automatically. If a client links host functions (`p.hosts ≠ []`), the project must supply `(chost, host)` satisfying `HostRep chost host` and `HostTyped p host`.
   - **Entry-point arguments**: `main` must pass valid C17 representations (`Forall₂ ValRep`) of the first call's arguments — specifically `&g_<Root>` (or `NULL`) for `_inst`, scalars, or `NULL` handles (never a non-null row handle before any row exists).
   - **Allocator oracle & trusted toolchain**: the start-state theorems quantify over any allocator `al : CSubset.Alloc`; guaranteeing grant (rather than clean refusal) depends on a concrete `al.grant` hypothesis matching the linked allocator (`runtime/amcc_alloc.h` / `runtime/valloc.h`), while the C compiler, linker, and OS loader remain outside the Lean model.

## 12. Design for Field Coverage (Sub-Object Fields, Pointers, `Smallstr`, and Field Completeness)

Sections 1–11 closed container coverage (`Tpool`, `VIx`, `Tary`) and the start-state base case, but plain field access (`fieldGet` / `fieldSet`) only reached top-level root and pool-row fields (`FTgt.root | FTgt.row t`), `Smallstr` fields could not be written or read through the store contract, unique string-keyed `Thash` indexes lacked `hashFind`, and `store_coverage_complete` did not audit declared fields. This section specifies Parts A–E closing those gaps without modifying any existing C emitter function.

### 12.1 Part A — Fields of sub-objects (`Own` as field target)

1. **View metadata (`Amcc/View/Abs.lean`, `Op.lean`, `Check.lean`, `Alloc.lean`, `Ary.lean`, `Start.lean`)**:
   - Extend `VSch` with three defaulted fields (keeping backwards compatibility for existing `VSch` values; `inlVals` already exists):
     ```lean
     rootInlVals : Ident → List Ident := fun _ => []
     rootSubVals : List Ident → List Ident := fun _ => []
     subVals     : Fin np → List Ident → List Ident := fun _ _ => []
     ```
   - Extend `VSch.ValAt` to all six live object kinds: `.glob V.g`, `.inl (.glob V.g) a i` (`(a, n) ∈ V.rootInls ∧ i < n`), `.sub (.glob V.g) f1 fs` (`(f1 :: fs) ∈ V.rootSubs`), `.row b`, `.inl (.blk b) a i`, and `.sub (.blk b) f1 fs` (`(f1 :: fs) ∈ V.subs t`).
   - Extend `VSch.valNames` to include `rootInlVals`, `rootSubVals`, and `subVals`. Extend `NamesOk` / `namesOkB` with `subVRootSub` (`∀ p ∈ V.rootSubs, ∀ g ∈ V.rootSubVals p, p ++ [g] ∉ V.rootSubs`) and `subVRowSub` (`∀ t, ∀ p ∈ V.subs t, ∀ g ∈ V.subVals t p, p ++ [g] ∉ V.subs t`) so `notNest_val` holds for embedded struct objects at any depth.
   - Extend `ZeroOk` / `zeroOkB` with `sub : ∀ t, ∀ p ∈ V.subs t, ∀ g ∈ V.subVals t p, V.hasZ t ((p ++ [g]).map .fld) = true`; `VSch.allocAt` already zeroes `.sub (.blk b)` and `.inl (.blk b)` fields.
   - Generalize start-state emptiness (`Ary.lean`, `Start.lean`): `VSch.emptyAt (rz : Obj → Ident → Value)` and `abs_initAt` cover root inline-array and root embedded-struct value fields (`V.rootFieldZeroAt`), checked in O(1) per inline array by `V.startOkB` via `rootOwnerTy`. `V.empty rz` stays as an abbreviation for `V.emptyAt (fun y f => if y = .glob V.g then rz f else .null)`.
   - In `viewFile` (`Amcc/Gen/Statements.lean`), populate `rootInls` with all struct inline arrays on the root, `rootSubs` with all embedded struct chains below the root, and `rootInlVals`, `rootSubVals`, `subVals` with `valFields` of their element/embedded ctypes.

2. **Field targets in `GStoreBase` and `GStore`**:
   - Reuse `Own V.np` directly as the field target (`abbrev FTgt := Own`; `StoreCfg.fields : List (Own V.np × Ident × FieldTy V.np)`), eliminating the two-variant `FTgt` split and reusing `OwnArg`, `ownObj`, `ownArgTys`, `parseOwnArg`, `ownParams`, `ownLocals`, `ownFieldLVal`, and `buildFrame_own_shim`:
     - `.root` → `[]` (0 args; C `g_Root.f`; shim `gs_{get,set}_<g>_<f>`, unchanged).
     - `.rootInl a n` → `[.int]` (index `j`, precondition `j < n ∧ j < 2^32`; C `g_Root.a[_oi].f`; shim `gs_{get,set}_<g>__inl_<a>__<f>`).
     - `.rootSub a fs` → `[]` (0 args; C `g_Root.a.fs...f`; shim `gs_{get,set}_<g>__sub_<chain>__<f>`).
     - `.rows t` → `[.h t]` (row handle; C `own->f`; shim `gs_{get,set}_<Elem>_<f>`, unchanged).
     - `.inl t a n` → `[.h t, .int]` (row handle + index `j`, precondition `j < n ∧ j < 2^32`; C `own->a[_oi].f`; shim `gs_{get,set}_<Elem>__inl_<a>__<f>`).
     - `.sub t a fs` → `[.h t]` (row handle; C `own->a.fs...f`; shim `gs_{get,set}_<Elem>__sub_<chain>__<f>`).
   - **Key-write rule (`fieldSet_pre`, `keyWriteScalarAtB`) and frame law**:
     - For any non-`.rows` target (`w ≠ .rows t`), `ownObj V w oa = some o` guarantees `∀ b, o ≠ .row b`, and `f ∈ V.valNames` gives `∀ k, f ∉ (V.ix k).on` by `NamesOk.vals`, so `V.WriteOk db o f v` holds unconditionally — even if a sub-object field happens to share a name with an index key on some pool row.
     - For `.rows t`, `fieldSet_pre` accepts either `fieldFreeB f`, or no index on pool `t` reading `f` (`rowFieldSafeB V t f`), or an integer key (`st ≠ .bool ∧ keyWriteScalarAtB V t st f ∧ writeKeyOkB V db f b`).
     - `fieldSet_fp V w f oa` is `{.val o f}` for `ownObj V w oa = some o`, and `fieldSet_frame` proves `SameOutside V (fieldSet_fp V w f oa)` uniformly for all six `Own` variants.

### 12.2 Part B — Pointer fields (decision and rationale)

- **Pointers to pool rows** (`Upptr` / `Ptr` whose target ctype is a `Tpool` element `pt : Fin V.np`): exposed via `FieldTy.upptr pt` on **every** `Own` target — root, pool rows, embedded struct chains at any depth (such as `Call.p_partition`, `Call.p_book`, `FokScan.c_level`, `ProRataClass.c_level`, `ProRataClass.c_top` in `exchange.ssim`), and inline array elements.
- **Pointers to non-pool objects** (sub-objects such as `Level.p_side`, `Order.p_side`, `Partition.c_call`, `CascadeFrame.p_cascade`, or root globals such as `Book.p_partition`, `Client.p_partition` when `Partition` is the root in `store.ssim`): **excluded with explicit reason in `storeExclusions`**, rather than adding sub-object handles to the value universe.
  - *Cost / compatibility rationale*: `VLang.Ty σ` / `VLang.Val σ` (pinned in `stream-engine` at `302204b`) only carries integers, booleans, and pool-row handles (`h : σ → Option Nat`, encoded in `VLang.Compile.Enc` as a heap-block root `Tpool.rowP b`). A pointer to an embedded struct (`⟨.blk b, [.fld "call"]⟩`), inline array element (`⟨.blk b, [.fld "side", .idx i]⟩`), or global (`⟨.glob g, []⟩`) cannot be represented as a single block id without extending `VLang.Core` and `VLang.Compile`. Moreover, every such target is already uniquely addressable through its owner row handle plus static struct chain or inline index (`Own.root`, `Own.rootInl`, `Own.rootSub`, `Own.inl`, `Own.sub`), so no data or operation is inaccessible. Each such field is listed in `storeExclusions` as `("field", "<Owner>.<fld>", "pointer to non-pool <Target> (reachable via owner and path/index)")` (or `"pointer to root global <Target> (addressed implicitly by root operations)"`).

### 12.3 Part C — `Smallstr` fields and string-keyed `hashFind`

1. **Value universe and `VLang` alignment**:
   - Inspection of `VLang.Core.lean` (`302204b`) shows that `VLang.Ty σ` has only `int | bool | h s` and `VLang.Val σ` has only `int | bool | h s mb`; VLang has no byte-span value constructor. To preserve the exact isomorphism `GTy ↔ VLang.Ty` and `GVal ↔ VLang.Val` (so `contrib/vlang/VLang/AmccStore.lean` and all compiled VLang clients work with zero edits to `VLang`), `GStore` exposes byte-level `Smallstr` operations and probe-row `hashFind` within the `int | bool | h t` universe, keeping `funHasSpan = false` on every shim (so `c17Ok_storeProg` stays universal). In addition, `Amcc/View/GStoreStr.lean` exports direct CSubset span theorems (`strSetSpan_callAt` and `hashFindStr_span_callAt`) for CSubset callers that already hold an `amcc_span`.

2. **View layer (`Amcc/View/Str.lean`, `Abs.lean`, `Op.lean`, `Check.lean`, `Ix.lean`, `IxStr.lean`)**:
   - `viewFile` tracks **every** `rpascal` `Smallstr` field (`N < 256`) on every pool row in `V.strFlds t` (not only `Thash` keys).
   - `NamesOk` / `namesOkB` checks `strPairDisj` (distinct `Smallstr` fields on the same pool do not collide with each other's `n_f` count bytes) and `strIxRn` (any index `k` on pool `t` reading `f` or `n_f` has `(V.ix k).strKey = some f`). `thashStrNuV` also sets `strKey := some key`, and `VIx` adds `rreadyStrWrite` preserving `RReady` when a `Smallstr` field is updated while the row is outside the index.
   - `VSch.LeafB t` admits `[.fld f, .idx i]` for `(f, N) ∈ V.strFlds t` and `i < N + 1` (and `isFlatPool` in `Statements.lean` mirrors this), so pools whose rows carry `rpascal` `Smallstr` fields (`Symbol`, `User`, `Param`, `ProducerInc`, `DecoderReplica`, `Checkpoint`) satisfy `flatB = true` and `poolDelOk = true`.
   - `str_write_frame` proves `V.AbsF m' (s.setSVal (.row b) f v') F` whenever a memory step writes only `Smallstr.Foot (rowP b) f`, restores `Smallstr.Rep f N m' (rowP b) v'`, preserves `(al, ah, next)`, and row `b` is outside every index reading `f` or `n_f` (`writeStrKeyOkB`).

3. **Store operations (`StoreCfg.strFields`, `GOp`, `Amcc/View/GStoreStr.lean`)**:
   - `StoreCfg.strFields : List (Fin V.np × Ident × Nat) := []` lists exposed `rpascal` `Smallstr` fields `(t, f, N)` with `N < 256`; `StoreProofs.str` supplies `(f, N) ∈ V.strFlds t`, `N < 256`, and lookups of `<Elem>_<f>_{Init,N,Add,SetStrptr}`.
   - `IxMeta.hashStrKey : Option Ident := none` is set to `some kf` for unique string-keyed `Thash` (`IxMeta.thashStr t kf`) and `none` for non-unique string-keyed `Thash` (`IxMeta.thashStrNu t`).
   - **Length / overflow rule**: every write clips silently to capacity `N` without trapping, matching AMCC's generated `rpascal` C functions:
     - `strPush` calls `<Elem>_<f>_Add(row, (uint8_t) c)` and models `Smallstr.addM N v c := if v.length < N then v ++ [c] else v` (when `v.length = N`, bytes past `N` are ignored and the stored string is unchanged).
     - `strSetSpan_callAt` calls `<Elem>_<f>_SetStrptr(row, span)` and models `Smallstr.setM N bs := bs.take N` (when `bs.length > N`, only the first `N` bytes are stored).
   - **Operations added to `GOp`**:
     - `strClear si` (`[.h t] → none`): calls `<Elem>_<f>_Init(row)`. Precondition: live row + `writeStrKeyOkB`. Sets `sval (.row b) f := []`. Footprint: `{.sval (.row b) f}`.
     - `strPush si` (`[.h t, .int] → none`): calls `<Elem>_<f>_Add(row, (uint8_t) c)`. Precondition: live row + `c < 256` + `writeStrKeyOkB`. Sets `sval (.row b) f := Smallstr.addM N (sval (.row b) f) (UInt8.ofNat c)`. Footprint: `{.sval (.row b) f}`.
     - `strLen si` (`[.h t] → some .int`): calls `(uint64_t) <Elem>_<f>_N(row)`. Precondition: live row. Pure read returning `(db.sval (.row b) f).length`. Footprint: `∅`.
     - `strGetByte si` (`[.h t, .int] → some .int`): reads `(uint64_t) row->f[(uint32_t) i]`. Precondition: live row + `i < (db.sval (.row b) f).length`. Pure read returning `((db.sval (.row b) f).getD i 0).toNat`. Footprint: `∅`.
     - `strEq si` (`[.h t, .h t] → some .bool`): bounded loop comparing `n_f` and bytes `0 .. n_f - 1` of two live rows (`funHasSpan = false`, `stmtLoopOk = true`). Pure read returning `decide (db.sval (.row b1) f = db.sval (.row b2) f)`. Footprint: `∅`.
     - `hashFind k` (extended for `im.hashStrKey = some kf`): arguments `ownArgTys (V.own k) ++ [.h (V.elem k)]`, result `some (.h (V.elem k))`. Shim calls `<Owner>_<ix>_Find(own..., amcc_span_of(key->kf, 0u, (uint32_t) key->n_kf))` (no `.span` parameter or local, so `funHasSpan = false`). Precondition: live owner `o` and live probe row `kb` (which need not be in the hash). Pure read returning `(db.ix k o).find? (fun b => decide (db.sval (.row b) kf = db.sval (.row kb) kf))`. Footprint: `∅`.

### 12.4 Part D — Coverage theorem over fields

- Every generated `<Stem>Store.lean` emits `storeDeclaredFields : List String` listing every `dmmeta.field` in `<stem>.ssim` that is not in `storeDeclaredPools` (`Tpool`), `storeDeclaredIxs` (`Llist`/`Rbtree`/`Thash`/`Bheap`/`Atree`/`Ptrary`), or `storeDeclaredTarys` (`Tary`) — so the four declared lists partition 100% of `dmmeta.field` records.
- `storeCoverageOk V cfg declPools declIxs declTarys declFields excl` computes `exposedFields V cfg` purely from `V`, `cfg`, `p.structs`, and `p.globals` as the union of:
  1. `cfg.fields` (root, pool-row, embedded-struct, and inline-array scalar/pool-pointer fields, mapped to `"<Ctype>.<fld>"` via `ownCtypeName`);
  2. `cfg.aryFields` (`Tary` element scalar fields for `cfg.aryOk ai = true`);
  3. `cfg.strFields` (`rpascal` `Smallstr` fields on pool rows);
  4. structural sub-object container fields registered in `V.rootInls`, `V.rootSubs`, `V.inls`, and `V.subs` (embedded `Val`/`Base` structs and struct `Inlary` fields whose members are reached via `Own`).
- `storeExclusions` accepts five categories: `"pool"`, `"ix"`, `"tary"`, `"field"`, and `"ctype"`. A ctype whose fields are never stored in any covered container (unreachable ctypes such as `Trade`, `Report`, `Posting`, `Params`, or `Lary`-only element ctypes such as `PartRec` in `stream.ssim`) is recorded as **one** `("ctype", "<Ctype>", "<reason>")` exclusion covering all of its fields (and `exclValid` forbids excluding a ctype if any of its fields is exposed, or double-excluding a field of an excluded ctype).
- `scripts/store-coverage.sh` independently parses all four declared categories (`pools`, `ixs`, `tarys`, `fields`) from the raw `.ssim`, reconciles them against `storeDeclared*` and `storeExclusions`, verifies the kernel-checked `theorem store_coverage_complete`, and prints exposed field counts by kind.

### 12.5 Part E — Client proofs

- `contrib/vlang/VLang/ExchangeStoreClient.lean` adds a second VLang function (`subobj_roundtrip`) that writes and reads `Partition.call.cursor` (`f_Partition_call_cursor`) and `Book.side[1].mask` (`f_Book_side_mask`), with its pure view specification (`SubobjRoundtripPost` / `subobj_roundtrip_spec`) and its end-to-end ISO C17 theorem (`subobj_roundtrip_c17`).
- `contrib/vlang/VLang/RefdataStoreClient.lean` proves a VLang client (`symbol_name_roundtrip`) on `refdata.ssim` that allocates a `Symbol`, sets `Symbol.name` via `strClear` + `strPush`, reserves and inserts it into `RefDb.ind_symname`, allocates a probe `Symbol` with the same name, finds the original row via `hashFind i_RefDb_ind_symname`, verifies its length and bytes via `strLen` / `strGetByte`, deletes the probe row via `poolDelete p_Symbol`, and carries both its view specification and its end-to-end ISO C17 theorem (from start memory via `compile_correct_c17_normPrint_start`).



