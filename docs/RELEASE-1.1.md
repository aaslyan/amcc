# AMCC 1.1.0 Release Notes

AMCC **1.1.0** (`version = "1.1.0"` in `lakefile.toml`, Lean `v4.26.0`) extends
AMCC **1.0.0** (`v1.0.0`, `e1950a6`) with full generic-store support for
row-owned pools, embedded and root-inline owners, non-trapping index
reservation, string-keyed hashes, kernel-checked store coverage, and
end-to-end start-state base-case proofs from C17 static zero-initialisation
through to verified VLang clients.

**Generated C compatibility with 1.0.0:** AMCC 1.1.0 preserves all v1.0.0 C
code-generation and performance work unchanged (Stafford Mix13 + byte-swap
hash, inline capacity guards before `Reserve`, branchless tree lower bound,
row flag packing and key/link co-location with pinned wire/file/root layouts,
direct-index pool lookup in `runtime/amcc_alloc.h`, and vendored
`verified-alloc v0.1.0` at `e7b29d6`). Across all 49 accepted schemas
(37 in `scripts/ssim/` plus 12 external project schemas), every generated
`*_gen.c` and `*_gen.h` file is **byte-identical** to `v1.0.0`.

---

## Since 1.0.0

1. **Row-owned pools (`Tpool`)**:
   - Pools can now belong to any live owner (`Own.root`, `Own.rows t`,
     `Own.inl t a n`, `Own.sub t f fs`, `Own.rootInl a n`, `Own.rootSub f fs`),
     not only the root global `g_<Root>` (e.g. `Partition.order`,
     `Partition.book`, `Partition.level`, etc. in `exchange.ssim`).
   - `VSch.poolOwn`, `VSch.PoolOrd`, `VSch.allLive`, `VSch.ownersOf`,
     `VSch.allocAt`, `VSch.deallocAt`, `pool_allocAt*`, `pool_deleteAt*`, and
     owner-indexed `GOp.{poolAllocMaybe,poolDelete,poolReserve}` lift row-owned
     pools through both the database view and the generic store.
   - `poolDelete_pre` enforces `ownedPoolsEmptyB` alongside `ownedIxsEmptyB`
     and `ownedTarysUnallocB` so deleting an owning row cannot orphan child
     rows or leak child free-list blocks.

2. **Embedded (`Val` struct) and root-inline (`Inlary`) owners**:
   - `Obj.sub r f fs` and `Own.{rootInl,rootSub,sub}` allow pools, indexes, and
     `Tary` arrays inside embedded `Val` structs and root-level `Inlary` fields
     with full path-disjointness (`SubClash`, `NotNest`, `SubPref`) and
     zero-initialisation (`ZeroOk.{ozS,pzI,pzS,tzS}`).

3. **Non-trapping index reservation (`ixReserveMaybe`)**:
   - `GOp.ixReserveMaybe k` (`Amcc/View/GStoreRsv.lean`) exposes non-trapping
     pre-reservation for growing indexes (`Thash`, `ThashNu`, `Ohash`, `Bheap`),
     tracking backing block identity in `View.State.iblk` and `SlotVal.ix` so
     clients can handle allocation refusal without trapping and then insert
     allocator-free (`Amcc/View/NoAF.lean`).

4. **String-keyed `Thash` in view and generic store**:
   - `Amcc/View/IxStr.lean` lifts both unique and non-unique `Smallstr`
     (`rpascal`) keyed `Thash` indexes (`thashStrV`, `thashStrNuV`) into the
     database view (`VSch.strFlds`, `View.State.sval`, `Slot.sval`) and generic
     store (`IxMeta.thashStr`, `ixProof_thashStr`, `ixProof_thashStrNu`), with
     allocator-free insert lemmas and string-key freshness checks in `fitB`.
   - `WriteOk` scopes key-field scalar writes to rows actually live in each
     index's element pool (`b ∈ V.allLive s (V.elem k)`), allowing different
     pools to reuse common field names such as `id` or `key`.

5. **Kernel-checked store coverage (`store_coverage_complete`)**:
   - Every generated `<Stem>Store.lean` emits `storeDeclaredPools`,
     `storeDeclaredIxs`, `storeDeclaredTarys`, `storeExclusions`, and
     `theorem store_coverage_complete : storeCoverageOk ... = true := by decide`.
   - `scripts/store-coverage.sh` (run automatically by `scripts/schema-proofs.sh`)
     cross-checks those lists against the raw `.ssim` schema so no declared
     pool, index, or `Tary` can be silently omitted.

6. **Start-state base-case theorems (`Amcc/View/Start.lean`, `Amcc/Codegen/CStart.lean`)**:
   - **CSubset level (`Amcc/View/Start.lean`)**: defines `startMem?` /
     `startMem` from `initGlobals p`, `startState V al`, decidable O(1)
     structural check `V.startOkB`, coupling `gAbs_startMem` /
     `gAbs_startMem_ext`, `wfStartState : WfState V`, and `startState_empty`.
   - **Generated per schema (`Amcc/Gen/Statements.lean`)**: every
     `<Stem>Store.lean` emits `view_startOk : view.startOkB = true := by decide`,
     `store_start_gAbs`, `storeProg_start_gAbs`, `storeStart : WfState view`,
     `storeStart_gAbs`, and `storeStart_empty`.
   - **ISO C17 level (`Amcc/Codegen/CStart.lean`)**: defines `cStartMem?` /
     `cStartMem` directly from the parsed `CSem.CProgram` (C17 6.7.9p10 static
     zero-initialisation, empty heap) and proves `MemRep`, `MemTyped`,
     `AllSizesOk`, and `HostTyped` at `startHeapTypes := fun _ => none`
     (`cStartMem_of_printed`, `cStartMem_of_printed_normPrint`,
     `cStartMem_of_resolveC_zeroRo`, `transfer_callAt_from_start`).
   - **VLang transfer (`contrib/vlang/VLang/AmccStore.lean`)**:
     `compile_correct_c17_normPrint_start` eliminates all five memory
     hypotheses (`hA`, `hht`, `hmr`, `hmt`, `has`) and `htyargs` from
     `compile_correct_c17_normPrint`.

7. **End-to-end VLang client proof files (`contrib/vlang/VLang/`)**:
   - `contrib/vlang/VLang/AmccStoreClient.lean` (`committer.ssim`): verifies
     `reserve_append_index` and `release_and_delete_seg` through to ISO C17
     (including `aryReserveMaybe`, `aryRelease`, and `poolDelete`).
   - `contrib/vlang/VLang/ExchangeStoreClient.lean` (`exchange.ssim`): verifies
     `order_lifecycle` (row-owned pool `Partition.order`, row-owned `Ohash`
     `Book.ind_order`, row-owned `Llist` `Level.zd_order`) and the from-start
     client `partition_new` (`partition_new_c17_start`,
     `partition_new_c17_start_granted`), executing from `cStartMem` with zero
     memory hypotheses.

---

## Porting from 1.0.0

Projects that only consume the generated C (`*_gen.h`, `*_gen.c`) or
per-operation `CSubset` specs (`<Stem>Specs.lean`) require **no changes**.
Projects whose Lean proofs cite `Amcc.View` or `Amcc.View.GStore` directly
need the mechanical updates below to account for owner-indexed pools and the
new `View.State` / `Slot` fields.

### 1. Database state (`View.State`) and pool membership

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `View.State.live` | `live : Fin np → List Nat` (`s.live t`) | `live : Fin np → Obj → List Nat` (`s.live t (.glob V.g)` for a root pool, or `V.allLive s t`) |
| `View.State.free` | `free : Fin np → List Nat` (`s.free t`) | `free : Fin np → Obj → List Nat` (`s.free t (.glob V.g)` for a root pool) |
| `View.State` extra fields | `live`, `free`, `val`, `ix`, `cap`, `ary`, `ablk`, `amax` | adds `sval : Obj → Ident → List UInt8 := fun _ _ => []` and `iblk : Fin ni → Obj → Option Nat := fun _ _ => none` (pattern matches on `State.mk` gain 2 binders) |
| All live rows of pool `t` | `s.live t` | `V.allLive s t` (for root pools where `V.poolOwn t = .root`, `V.allLive s t` is definitionally `rfl`-equal to `s.live t (.glob V.g)`) |
| `VSch.AbsF` | `AbsF m s (F : Fin V.np → List Nat)` with `pool : ∀ t, …`, `freeN : ∀ t, …` | `AbsF m s (F : Fin V.np → Obj → List Nat)` with `pool : ∀ t o, V.OwnerK s (V.poolOwn t) o → …`, `pempty`, `freeN : ∀ t o, …`, `sbytes`, `sval`, `iblk`; `clear`/`live`/`ready` use `V.allLive s` |
| `VSch.ZeroOk.root` | field `root : ∀ t, (V.pool t).glob = some V.g` | field `poolGlob : ∀ t, (V.pool t).glob = if V.poolOwn t = .root then some V.g else none`; helper theorem `ZeroOk.root (hZ : V.ZeroOk) {t} (hr : V.poolOwn t = .root) : (V.pool t).glob = some V.g` |

### 2. Pool state transitions, frame rules, and view-level call rules

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `V.alloc` / `V.allocAt` | `def V.alloc s t b` | `def V.allocAt s t po b`; `abbrev V.alloc s t b := V.allocAt s t (.glob V.g) b` (kept for root pools) |
| `V.dealloc` / `V.deallocAt` | `def V.dealloc s t b` | `def V.deallocAt s t po b`; `abbrev V.dealloc s t b := V.deallocAt s t (.glob V.g) b` (kept for root pools) |
| `alloc_frame` / `dealloc_frame` | `{t : Fin V.np} {b : Nat} …` (root pool only) | `{t : Fin V.np} {po : Obj} {b : Nat} (hpo : V.OwnerK s (V.poolOwn t) po) …`; `dealloc_frame` also takes `(hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])` |
| `pool_alloc` / `pool_allocAt` | `pool_alloc hN hZ hA (hf : s.free t = b :: rest) …` | general `pool_allocAt hN hZ hA (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = b :: rest) …`; root wrapper `pool_alloc hN hZ hA (hroot : V.poolOwn t = .root) (hf : s.free t (.glob V.g) = b :: rest) …` |
| `pool_alloc_new` / `pool_alloc_grant` | `(hf : s.free t = [])` | general `pool_allocAt_new` / `pool_allocAt_grant` taking `{po} (hpo : …) (hf : s.free t po = [])`; root wrappers take `(hroot : V.poolOwn t = .root) (hf : s.free t (.glob V.g) = [])` |
| `veval_poolEmpty` | `veval_poolEmpty t ty` (`(s.free t).isEmpty`) | `veval_poolEmpty t (hroot : V.poolOwn t = .root) ty` (`(s.free t (.glob V.g)).isEmpty`) |
| `pool_delete` / `pool_deleteAt` / `vex_delete` | `{t} (hflat) (hn) (hz) (hb : b ∈ s.live t) (hout) (hown0) …` | general `pool_deleteAt` taking `{po} (hpo)` and `(hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])`; root `pool_delete` / `vex_delete` add `(hroot : V.poolOwn t = .root)` and `(hownP0)` with `hb : b ∈ s.live t (.glob V.g)` |
| `Laws.pool_allocMaybe_*_callAt` / `pool_alloc_callAt` | `hf : s.free t = …`, conclusion `∀ t', b ∉ s.live t'` | general `pool_allocMaybeAt_{head,empty}_callAt`; root `pool_allocMaybe_{head,empty,}_callAt` and `pool_alloc_callAt` take `hf : s.free t (.glob V.g) = …` and trailing `(hroot : V.poolOwn t = .root := by rfl)`, concluding `∀ t', b ∉ V.allLive s t'` |
| `Laws.pool_delete_callAt` / `pool_delete_indexed_callAt` | `hb : b ∈ s.live t`, `(hown0)` | general `pool_deleteAt_callAt`; root `pool_delete_callAt` / `pool_delete_indexed_callAt` use `hb : b ∈ s.live t (.glob V.g)`, add `(hownP0)`, and add trailing `(hroot : V.poolOwn t = .root := by rfl)` |
| `ExactAlloc.pool_{allocMaybe_*,delete*,reserve}_exact` | implicit root owner (`s.free t`, `s.live t`, `V.alloc s t b`, `V.dealloc s t b`) | parameterized by `{po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po)` with `s.free t po`, `s.live t po`, `V.allocAt s t po b`, `V.deallocAt s t po b`; `pool_delete*_exact` also takes `(hownP0)` |

### 3. Field writes, cross-references, and `Typed` / `RowPtrField`

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `VSch.WriteOk` | `∀ k, g ∉ (V.ix k).on ∧ (g ∈ (V.ix k).rn → ∀ b, y = .row b → (∀ o, b ∉ s.ix k o) ∧ V.keyF k = some g ∧ (V.ix k).kOk g v (V.keyN k v))` | `∀ k, g ∉ (V.ix k).on ∧ (g ∈ (V.ix k).rn → ∀ b, y = .row b → b ∈ V.allLive s (V.elem k) → (∀ o, b ∉ s.ix k o) ∧ V.keyF k = some g ∧ (V.ix k).kOk g v (V.keyN k v))` |
| `abs_live_of_mem_ix` | `b ∈ s.ix k o → b ∈ s.live (V.elem k)` | `b ∈ s.ix k o → b ∈ V.allLive s (V.elem k)` (definitionally `s.live (V.elem k) (.glob V.g)` for root pools) |
| `xrefMaybe_callAt` / `unxref_callAt` / `ohash_fit` | `hb : b ∈ s.live t` | `hb : b ∈ V.allLive s t` |
| `Typed.alloc` / `RowPtrField.alloc` | `(hfresh : ∀ t', b ∉ s.live t')` | `(hfresh : ∀ t', b ∉ V.allLive s t') (hpe : ∀ t' o, OfRow b o → s.live t' o = [])` (plus `Typed.allocAt` / `Typed.deallocAt` / `RowPtrField.allocAt` / `RowPtrField.deallocAt`) |
| `Typed.setVal_row_abs` | `hA hT (hb : b ∈ s.live t) hv` | `(hord : V.PoolOrd) hA hT (hb : b ∈ V.allLive s t) hv` |
| `Typed.row_{u8,u32,u64,bool}`, `Typed.setVal_row`, `Typed.setVal_inl` | `b ∈ s.live t` | `b ∈ V.allLive s t` |

### 4. Generic store (`Amcc.View.GStore` and `Footprint`)

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `Slot` | `.pool (t : Fin V.np)` | `.pool (t : Fin V.np) (o : Obj)`, plus `.sval (o : Obj) (f : Ident)` |
| `SlotVal` | `.ix (rows : List Nat) (cap : Nat)` | `.ix (rows : List Nat) (cap : Nat) (blk : Option Nat)`, plus `.sval (v : List UInt8)` |
| `SameOutside.live` / `SameOutside.free` | `{t} (hn : ¬ fp (.pool t)) : st'.db.live t = st.db.live t` | `{t} {o} (hn : ¬ fp (.pool t o)) : st'.db.live t o = st.db.live t o` (and `free`) |
| `DbInv` / `GWf` derived lemmas | `DbInv.live_nodup t`, `free_nodup t`, `free_not_live`, `live_apart`, `GWf.next_not_live`, `next_not_free` (no owner arg) | per-owner `DbInv.live_nodup t o`, `free_nodup t o`, `free_not_live` (`∀ t' o'`), `live_apart_at` (`t = t' ∧ o = o'`), `GWf.next_not_live` / `next_not_free` (`∀ t' o'`), plus `allLive` variants (`allLive_nodup`, `free_not_allLive`, `live_apart`, `next_not_allLive`) |
| `poolAllocMaybe_*` / `poolDelete_*` / `poolReserve_*` | no `oa : OwnArg` parameter (`poolAllocMaybe_pre db`, `poolDelete_pre t db mb`, `poolReserve_pre n`, etc.) | take `oa : OwnArg` (`poolAllocMaybe_pre t db oa`, `poolDelete_pre t db oa mb`, `poolReserve_pre t db oa n`, etc.); for root pools `oa = .root` |
| `poolDelete_pre` | checks live membership, `notInAnyIxB`, `ownedIxsEmptyB`, `ownedTarysUnallocB` | also checks `isOwnerB V db (V.poolOwn t) po` and `ownedPoolsEmptyB V db t b` (trivially `true` when no pool is row-owned) |
| `DbInv` constructors / preservation | `dbInv_alloc_{head,fresh}`, `dbInv_dealloc`, `aryEmpty_{alloc,dealloc}` | `dbInv_allocAt_{head,fresh}`, `dbInv_deallocAt`, `aryEmpty_{allocAt,deallocAt}` |

### 5. What stayed unchanged

- **Generated C (`*_gen.h`, `*_gen.c`)**: byte-identical to `v1.0.0` for every accepted schema.
- **Root-pool generic-store shims and signatures**: when `V.poolOwn t = .root`, `ownArgTys .root = []`, so:
  - `GOp.poolAllocMaybe t`, `GOp.poolDelete t`, and `GOp.poolReserve t` have the exact same VLang argument lists and return types (`[] → some (.h t)`, `[.h t] → none`, `[.int] → some .int`);
  - generated C shim names (`gs_<Pool>_AllocMaybe`, `gs_<Pool>_Delete`, `gs_<Pool>_Reserve`) and C parameter lists (`(_inst)`, `(_inst, row)`, `(_inst, n)`) are unchanged;
  - existing VLang client programs over root pools need no source edits (only proof updates where postconditions reference `db.live t (.glob view.g)` and unpack `oa = .root` from `Store.law`, as seen in `contrib/vlang/VLang/AmccStoreClient.lean`).
- **Root-pool view abbreviations**: `V.alloc`, `V.dealloc`, `pool_allocMaybe_{head,empty,}_callAt`, `pool_alloc_callAt`, `pool_delete_callAt`, and `pool_delete_indexed_callAt` remain available for root pools, with `V.allLive s t` definitionally equal to `s.live t (.glob V.g)` and `hroot : V.poolOwn t = .root := by rfl` inferred automatically on `Laws.lean` `callAt` helpers.

---

## What is proved

Every theorem below is machine-checked by the Lean 4 kernel (`v4.26.0`) using
only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
no `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe`.

| Layer | Scope | Key theorems |
| --- | --- | --- |
| Leaf allocator contract | Vendored `verified-alloc v0.1.0` (`e7b29d6`) instantiating `Stmt.alloc` | `Valloc.Contract` (`Amcc/Alloc.lean`), verified by `scripts/check-vendored.sh` |
| Per-operation CSubset call specs | All core reftypes (`Tpool`, `Llist`, `Rbtree`/`Atree`, `Thash`/`Ohash` scalar & `Smallstr`, `Bheap`, `Tary`, `Inlary`, `Smallstr`, `Ptrary`, `Upptr`, `Count`, `XrefMaybe`/`Unxref`) + extensions (`Lru`, `Winmm`, `Wheel`, `Rangemap`, `Ufind`, Kafka/ssim codecs) | `Amcc/Gen/*Proof.lean`, instantiated per schema in `<Stem>Specs.lean`, catalogued by `Manifest.manifest_complete` & `Manifest.manifest_specs_exist` |
| Database view & frame laws | Abstract database `View.State`, `V.Abs`, cross-references, `Typed`, `RowPtrField`, exact allocator state | `Amcc/View/{Abs,Alloc,Delete,Field,Op,Ary,Ix,IxStr,NoAF,ExactAlloc,Laws}.lean`, instantiated in `<Stem>View.lean` |
| 26-operation generic store & coverage | Unified `GOp` / `GState` / `GAbs` / `SameOutside` / `op_shim_callAt` / `c17Ok_storeProg` + coverage check | `Amcc/View/{Footprint,GStoreBase,GStoreAry,GStoreIx,GStoreRsv,GStore}.lean`, instantiated in `<Stem>Store.lean` with `store_coverage_complete` |
| **Start-state base case (CSubset & generated)** | Zero-initialised globals (`initGlobals p`), empty heap (`hp = []`, `next = 0`, `ah = []`) represent `V.empty V.rootFieldZero`; `WfState V` inhabited by the real start state with empty pools/indexes/arrays | `Amcc/View/Start.lean`: `initGlobals_of_wf`, `gAbs_startMem`, `gAbs_startMem_ext`, `wfStartState`, `startState_empty`; emitted in every `<Stem>Store.lean`: `view_startOk`, `store_start_gAbs`, `storeProg_start_gAbs`, `storeStart`, `storeStart_gAbs`, `storeStart_empty` |
| **Start-state base case (ISO C17)** | Parsed `CSem.CProgram` static zero-initialisation (C17 6.7.9p10) refines CSubset `startMem` and discharges `MemRep`, `MemTyped`, `AllSizesOk`, and `HostTyped` at `startHeapTypes := fun _ => none` | `Amcc/Codegen/CStart.lean`: `cStartMem_of_resolveC`, `cStartMem_of_resolveC_noRo`, `cStartMem_of_resolveC_zeroRo`, `cStartMem_of_printed`, `cStartMem_of_printed_normPrint`, `transfer_callAt_from_start` |
| ISO C17 refinement & print/parse readback | Universal `C17Ok` safety, printed C17 header/source parse-back (`PrintableOkFast` / `normPrint`), and `CCallFun` refinement | `Amcc/Codegen/{CCompileProof,PrintParseProof,FastCheck}.lean`, `Amcc/Gen/C17Safety.lean`, instantiated in `<Stem>C17.lean` |
| **VLang compilation & from-start transfer** | Verified compilation of VLang clients against `storeProg` through to printed ISO C17, including execution directly from `cStartMem` with zero memory hypotheses | `contrib/vlang/VLang/AmccStore.lean`: `compile_correct_c17`, `compile_correct_c17_normPrint`, `compile_correct_c17_normPrint_start`; `contrib/vlang/VLang/AmccStoreClient.lean` (`committer.ssim`); `contrib/vlang/VLang/ExchangeStoreClient.lean` (`exchange.ssim`: `order_lifecycle_c17`, `partition_new_c17_start`, `partition_new_c17_start_granted`) |

---

## What is trusted / assumed

### Trusted computing base (outside Lean proofs)

- **Lean 4 kernel** (`v4.26.0`) and `lake` build toolchain.
- **C17 compiler, linker, CPU, and OS loader**: proofs target `CSem` (AMCC's formal ISO C17 operational semantics on the parsed AST of the printed `*_gen.h` and `*_gen.c`), not machine code. Covered experimentally by `gcc`/`clang -Wall -Wextra -Werror`, ASan/UBSan, and differential fuzzing (`scripts/smoke.sh`, `scripts/fuzz.sh`).
- **Leaf C runtime (`runtime/valloc.h`, `runtime/amcc_alloc.h`, `runtime/amcc_region.c`)**: `runtime/valloc.h` is bit-identical to the verified-alloc export checked by `scripts/check-vendored.sh`; the thin C glue in `runtime/amcc_alloc.h` and the OS region provider (`mmap`/`malloc`) are assumed to satisfy `Valloc.Contract` / `CSubset.Alloc`.

### Remaining hypotheses in start-state and from-start client theorems

The start-state theorems discharge all five memory hypotheses of the C17 transfer theorem (`GAbs`, `MemRep`, `MemTyped`, `AllSizesOk`, `HostTyped`) plus argument typing (`htyargs`) for standard generated schemas (`p.ro = []`, `p.hosts = []`). The hypotheses that remain cannot be discharged statically inside AMCC:

1. **Clean static start before the first verified call (C17 6.7.9p10)**: `cStartMem` models the state after C static storage zero-initialisation of `g_<Root>` with an empty heap (`hp = []`, `next = 0`). The enclosing C program's `main` must not mutate `g_<Root>` or run unverified constructors/code that violate this start state before invoking the first verified entry point.
2. **Read-only globals (`p.ro ≠ []`, `EnvRep cro ro`, `EnvTyped p startHeapTypes ro …`)**: every schema emitted by `genSchema` has `p.ro = []`, so `cStartMem_of_printed` / `cStartMem_of_printed_normPrint` discharge `ro = []` with no hypothesis. When an extended program declares `p.ro ≠ []` and the kernel populates `ro` before the first call, the caller must supply `EnvRep` and `EnvTyped` for those runtime values (if left zero-initialised, `cStartMem_of_resolveC_zeroRo` discharges both automatically).
3. **External host oracle (`p.hosts ≠ []`, `HostRep chost host`, `HostTyped p host`)**: every `genSchema` schema has `p.hosts = []`, so `Host.none`/`CHost.none` discharge both automatically. Programs linking external host calls must supply `HostRep`/`HostTyped` for the host implementation.
4. **Caller entry-point arguments (`hinst`, `hnoH`, `hrargs`)**:
   - `hinst : CRep.ValHasTy q startHeapTypes instV (.ptr cfg.instTy)` identifies the instance pointer passed as `_inst` (discharged by `rootPtr_valHasTy_start` for `&g_<Root>`).
   - `hnoH : ∀ v ∈ args, ∀ t b, v ≠ .h t (some b)` excludes passing a non-null row handle before any heap block has been allocated (vacuous when `args = []` or only scalars/`NULL` are passed).
   - `hrargs : Forall₂ ValRep cargs …` states that the C caller's `CSem.Val` arguments represent `&g_<Root>` and the abstract VLang arguments at the C FFI boundary.
5. **Allocator policy (`al : CSubset.Alloc`, `al.grant …`)**: all start-state theorems hold universally for every allocator `al` (covering both grant and clean refusal). Proving that an allocation succeeds rather than cleanly refusing (as in `partition_new_c17_start_granted`) requires a hypothesis on `al.grant` matching the linked runtime allocator.

---

## Known limits

- **Deleting a row that owns a non-empty or previously reserved `Tpool`**: `poolDelete_pre` requires `ownedPoolsEmptyB` (`live = [] ∧ free = []` for every pool owned by the row), because `Tpool` has no `Release` operation to free its free-list blocks.
- **Standalone `Atree` vs `Rbtree`**: `Atree` is lowered to `Rbtree` (`Gen.atreeAsRbtree`) and proved via `Rbtree` specs rather than a separate AVL tree emitter.
- **`Tary` growth**: copies into a new block rather than calling `realloc`.
- **Direct field access inside embedded structs in `GOp`**: embedded `Val` structs are supported as owners of pools/indexes/`Tary`s (`Own.sub`, `Own.rootSub`); scalar/upptr `GOp.fieldGet`/`fieldSet` targets remain root and row fields.

---

## Verification

Reproduce all release 1.1.0 checks from a clean checkout:

```bash
lake build
lake build amcc
./scripts/check-vendored.sh
./scripts/schema-proofs.sh
./scripts/schema-proofs.sh /path/to/external/*.ssim
```
