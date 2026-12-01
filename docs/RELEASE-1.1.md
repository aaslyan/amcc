# AMCC 1.1.0 Release Notes

## 1. What this release is

AMCC **1.1.0** (`version = "1.1.0"` in `lakefile.toml`, Lean `v4.26.0` pinned
in `lean-toolchain`) is a verified schema-to-C17 data-structure generator
implementing the core OpenACR `amc` `.ssim` schema model. Given an accepted
`.ssim` schema, `amcc --ssim` emits C17 headers and sources (`<stem>_gen.h`,
`<stem>_gen.c`) alongside generated Lean 4 modules: the C-subset AST
(`<Stem>.lean`), per-function call specifications (`<Stem>Spec*.lean`,
`<Stem>Specs.lean`), an abstract database view (`<Stem>View.lean`), a
32-operation generic store bundle with a kernel-checked coverage theorem (over
pools, indexes, arrays, and fields) and start-state base-case proofs
(`<Stem>Store.lean`), a schema model (`<Stem>Model.lean`), and a
generator-identity check (`<Stem>Check.lean`).

This release builds on **AMCC 1.0.0** (`v1.0.0`, `e1950a6`) and is intended as
a frozen baseline for downstream verified projects (`multi-asset-exchange`,
`stream-engine`) to pin without sibling checkouts. Across all 49 accepted
schemas (37 in `scripts/ssim/` plus 12 external project schemas), generated
`*_gen.c` and `*_gen.h` files are **no longer byte-identical** to `v1.0.0`:
they equal `v1.0.0` plus only the new non-trapping `<Field>_AbsReserveMaybe`
and `<Field>_Release` prototypes and function definitions added for `Thash`,
`Ohash`, and `Bheap` (160 added functions — 80 `AbsReserveMaybe` and 80
`Release` — across 24 schemas; 50 of 98 files are unchanged before stripping,
and **98/98 files are byte-identical** to `v1.0.0` once those added
`*_AbsReserveMaybe` and `*_Release` prototypes and definitions are stripped).

## 2. Since 1.0.0

Everything below is added on top of `v1.0.0` (`e1950a6`); every `v1.0.0`
generated C function and prototype remains byte-identical, with only
`<Field>_AbsReserveMaybe` and `<Field>_Release` added for `Thash`, `Ohash`,
and `Bheap`:

1. **Row-owned pools (`Tpool`)**:
   - Pools can belong to any live owner (`Own.root`, `Own.rows t`,
     `Own.inl t a n`, `Own.sub t f fs`, `Own.rootInl a n`, `Own.rootSub f fs`),
     not only the root global `g_<Root>` (e.g. `Partition.order`,
     `Partition.book`, `Partition.level`, etc. in `exchange.ssim`).
   - `VSch.poolOwn`, `VSch.PoolOrd`, `VSch.allLive`, `VSch.ownersOf`,
     `VSch.allocAt`, `VSch.deallocAt`, `pool_allocAt*`, `pool_deleteAt*`, and
     owner-indexed `GOp.{poolAllocMaybe,poolDelete,poolReserve}` lift row-owned
     pools through both the database view and the generic store.
   - `poolDelete_pre` enforces `ownedPoolsEmptyB` and `ownedIxsUnallocB`
     alongside `ownedIxsEmptyB` and `ownedTarysUnallocB` so deleting an owning
     row cannot orphan child rows or leak child free-list, `Tary`, or index
     buffers.
2. **Embedded (`Val` struct) and root-inline (`Inlary`) owners**:
   - `Obj.sub r f fs` and `Own.{rootInl,rootSub,sub}` allow pools, indexes, and
     `Tary` arrays inside embedded `Val` structs and root-level `Inlary` fields
     with path-disjointness (`SubClash`, `NotNest`, `SubPref`) and
     zero-initialisation (`ZeroOk.{ozS,pzI,pzS,tzS}`).
3. **Non-trapping index reservation (`<Field>_AbsReserveMaybe` in generated C and `ixReserveMaybe` in the store)**:
   - Generated C now emits `bool <Owner>_<field>_AbsReserveMaybe(owner…, uint32_t n)`
     for `Thash` (unique and non-unique, scalar and string key), `Ohash`, and
     `Bheap` (`Amcc/Gen/Thash.lean`, `Amcc/Gen/Ohash.lean`, `Amcc/Gen/Seq.lean`),
     using the same growth rule and resulting layout as trapping `AbsReserve`.
     It makes room for `n` elements in total, returning `true` on success (so a
     following trapping insert finds room without calling the allocator) and
     `false` with the index and allocator state (apart from the recorded
     refusal) unchanged when the allocator refuses. Never traps.
   - Proved per-function call specs (`ThashC.G.absReserveMaybe_spec`,
     `ThashC.Th.absReserveMaybe_spec` in `Amcc/Gen/ThashGrow.lean`;
     `OhashC.Oh.absReserveMaybe_spec` in `Amcc/Gen/OhashReserve.lean`;
     `BheapC.Bh.absReserveMaybe_spec` in `Amcc/Gen/BheapGrow.lean`) and
     view-level rules (`thash_absReserveMaybe_callAt`,
     `ohash_absReserveMaybe_callAt`, `bheap_absReserveMaybe_callAt` in
     `Amcc/View/IxMaybe.lean`), registered in `Amcc/Gen/Manifest.lean`,
     `docs/CAPABILITIES.tsv`, and `docs/STATEMENTS.txt`.
   - `GOp.ixReserveMaybe k` (`Amcc/View/GStoreRsv.lean`) now delegates directly
     to the generated `<Field>_AbsReserveMaybe` function in a 2-statement shim
     without weakening `ixReserveMaybe_shim_callAt`, tracking backing block
     identity in `View.State.iblk` and `SlotVal.ix` so clients can handle
     allocation refusal without trapping and then insert allocator-free
     (`Amcc/View/NoAF.lean`).
4. **Index buffer release (`<Field>_Release` in generated C, `ixRelease` in the store, and leak-free `poolDelete_pre`)**:
   - Generated C now emits `void <Owner>_<field>_Release(owner…)` for `Thash`
     (unique and non-unique, scalar and string key), `Ohash`, and `Bheap`
     (`Amcc/Gen/Thash.lean`, `Amcc/Gen/Ohash.lean`, `Amcc/Gen/Seq.lean`).
     Under the precondition that the index is empty, it frees the backing
     buffer (`amcc_free_n`) if allocated (`> 0`) and resets the owner's fields to
     their exact start-state zeros (`NULL`, `0`, `0`), so a later reserve or
     insert behaves as on a fresh index. Never traps, never allocates.
   - Proved per-function call specs (`ThashC.G.release_spec`,
     `ThashC.Th.release_spec` in `Amcc/Gen/ThashGrow.lean`;
     `OhashC.Oh.release_spec` in `Amcc/Gen/OhashReserve.lean`;
     `BheapC.Bh.release_spec` in `Amcc/Gen/BheapGrow.lean`) and view-level
     rules (`thash_release_callAt`, `ohash_release_callAt`,
     `bheap_release_callAt` in `Amcc/View/IxMaybe.lean`), registered in
     `Amcc/Gen/Manifest.lean`, `docs/CAPABILITIES.tsv`, and
     `docs/STATEMENTS.txt`.
   - `GOp.ixRelease k` (`Amcc/View/GStoreRsv.lean`) wraps `<Field>_Release` in
     a 1-statement shim (`ixRelease_pre`, `ixRelease_run`, `ixRelease_spec`,
     `ixRelease_fp`, `ixRelease_frame`, `ixRelease_shim_callAt`), resetting
     `cap := 0`, `iblk := none`, and recording `.free ob` on `ah` when
     `iblk = some ob`. `Amcc.Alloc.vmachine_free_alloc_heap` (`Amcc/Alloc.lean`)
     proves that freeing a freshly granted heap block restores the verified
     `Valloc.Heap` live-block view, pools, and placement map to their state
     before the reserve.
   - `poolDelete_pre` (`Amcc/View/GStoreBase.lean`) now requires
     `ownedIxsUnallocB V db t b = true` (`db.iblk k o = none` for every index
     owned by row `b`, proved sound by `poolDelete_pre_no_ix_leak`), closing
     the leak where deleting a row whose empty index still held a live buffer
     would lose that block when `allocAt` zeroes the recycled row.
5. **String-keyed `Thash`, `Smallstr` store operations, and string `hashFind`**:
   - `Amcc/View/IxStr.lean` lifts both unique and non-unique `Smallstr`
     (`rpascal`) keyed `Thash` indexes (`thashStrV`, `thashStrNuV`) into the
     database view (`VSch.strFlds`, `View.State.sval`, `Slot.sval`) and generic
     store (`IxMeta.thashStr`, `ixProof_thashStr`, `ixProof_thashStrNu`), with
     allocator-free insert lemmas and string-key freshness checks in `fitB`.
   - `Amcc/View/Str.lean` and `Amcc/View/GStoreStr.lean` add five `rpascal`
     `Smallstr` store operations (`strClear`, `strPush`, `strLen`, `strGetByte`,
     `strEq`) with silent clipping at capacity `N` (`Smallstr.addM N`), extend
     `hashFind` to unique string-keyed `Thash` via a live probe row, make pools
     carrying `rpascal` `Smallstr` fields deletable (`poolDelOk = true`), and
     export direct CSubset span theorems (`strSetSpan_callAt`,
     `hashFindStr_span_callAt`, clipping via `Smallstr.setM N := bs.take N`).
   - `WriteOk` scopes key-field scalar writes to rows live in each index's
     element pool (`b ∈ V.allLive s (V.elem k)`), allowing different pools to
     reuse common field names such as `id` or `key`.
6. **Sub-object and pool-pointer field coverage**:
   - `fieldGet` and `fieldSet` generalize `FTgt` to `Own` (`root`, `rootInl`,
     `rootSub`, `rows`, `inl`, `sub`), reaching scalar and pool-row pointer
     fields in embedded `Val` struct chains of arbitrary depth and in inline
     array elements on both root and pool rows (`VSch.{rootInlVals,rootSubVals,subVals}`).
   - Pointers to pool rows (`FieldTy.upptr pt`) are exposed on every `Own`
     target; pointers to non-pool sub-objects (`p_side`, `c_call`, `p_cascade`)
     and root globals (`p_partition` when `Partition` is root) are explicitly
     excluded with reasons in `storeExclusions` (their targets are already
     addressable via owner handle + static path/index).
7. **Kernel-checked store coverage over containers and fields (`store_coverage_complete`)**:
   - Every generated `<Stem>Store.lean` emits `storeDeclaredPools`,
     `storeDeclaredIxs`, `storeDeclaredTarys`, `storeDeclaredFields`,
     `storeExclusions` (categories `"pool"`, `"ix"`, `"tary"`, `"field"`,
     `"ctype"`), and `theorem store_coverage_complete : storeCoverageOk ... = true := by decide`.
   - `scripts/store-coverage.sh` (run automatically by `scripts/schema-proofs.sh`)
     cross-checks all four declared lists and exclusions against the raw
     `.ssim` schema so no declared pool, index, `Tary`, or field can be
     silently omitted.
8. **Start-state base-case theorems (`Amcc/View/Start.lean`, `Amcc/Codegen/CStart.lean`)**:
   - **CSubset level (`Amcc/View/Start.lean`)**: defines `startMem?` /
     `startMem` from `initGlobals p`, `startState V al`, decidable O(1)
     structural check `V.startOkB` (covering root, root inline arrays, and root
     embedded structs via `V.emptyAt V.rootFieldZeroAt`), coupling
     `gAbs_startMem` / `gAbs_startMem_ext`, `wfStartState : WfState V`, and
     `startState_empty`.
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
9. **End-to-end VLang client proof files (`contrib/vlang/VLang/`)**:
   - `contrib/vlang/VLang/AmccStoreClient.lean` (`committer.ssim`): verifies
     `reserve_append_index` and `release_and_delete_seg` through to ISO C17
     (including `aryReserveMaybe`, `aryRelease`, and `poolDelete`).
   - `contrib/vlang/VLang/ExchangeStoreClient.lean` (`exchange.ssim`): verifies
     `order_lifecycle` (row-owned pool `Partition.order`, row-owned `Thash`
     `Book.ind_order`, row-owned `Llist` `Level.zd_order`), `subobj_roundtrip`
     (reading and writing `Partition.call.cursor` and `Book.side[1].mask` via
     `Own.sub` / `Own.inl`), the from-start client `partition_new`
     (`partition_new_c17_start`, `partition_new_c17_start_granted`, executing
     from `cStartMem` with zero memory hypotheses), and `book_reserve_release`
     (`book_reserve_release_spec`, `book_reserve_release_valloc_restored`,
     `book_reserve_release_c17`: reserves `Book.ind_order`, inserts and removes
     an `Order`, releases the hash via `ixRelease`, deletes the `Book` row via
     `poolDelete`, and proves the verified `Valloc.Heap` allocator state is
     restored with zero blocks lost).
   - `contrib/vlang/VLang/RefdataStoreClient.lean` (`refdata.ssim`): verifies
     `symbol_name_roundtrip` (`strClear`, `strPush`, `ixN`, `ixReserveMaybe`,
     `ixInsert`, string-keyed `hashFind` via a probe `Symbol`, `strLen`,
     `strGetByte`, `poolDelete`) through to ISO C17, both from any well-formed
     state (`symbol_name_roundtrip_c17`) and directly from `cStartMem` with
     zero memory hypotheses (`symbol_name_roundtrip_c17_start`).

## 3. Porting from 1.0.0

Projects that only consume the generated C (`*_gen.h`, `*_gen.c`) or
per-operation `CSubset` specs (`<Stem>Specs.lean`) require **no changes**.
Projects whose Lean proofs cite `Amcc.View` or `Amcc.View.GStore` directly
need the mechanical updates below to account for owner-indexed pools and the
new `View.State` / `Slot` fields.

### 3.1 Database state (`View.State`) and pool membership

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `View.State.live` | `live : Fin np → List Nat` (`s.live t`) | `live : Fin np → Obj → List Nat` (`s.live t (.glob V.g)` for a root pool, or `V.allLive s t`) |
| `View.State.free` | `free : Fin np → List Nat` (`s.free t`) | `free : Fin np → Obj → List Nat` (`s.free t (.glob V.g)` for a root pool) |
| `View.State` extra fields | `live`, `free`, `val`, `ix`, `cap`, `ary`, `ablk`, `amax` | adds `sval : Obj → Ident → List UInt8 := fun _ _ => []` and `iblk : Fin ni → Obj → Option Nat := fun _ _ => none` (pattern matches on `State.mk` gain 2 binders) |
| All live rows of pool `t` | `s.live t` | `V.allLive s t` (for root pools where `V.poolOwn t = .root`, `V.allLive s t` is definitionally `rfl`-equal to `s.live t (.glob V.g)`) |
| `VSch.AbsF` | `AbsF m s (F : Fin V.np → List Nat)` with `pool : ∀ t, …`, `freeN : ∀ t, …` | `AbsF m s (F : Fin V.np → Obj → List Nat)` with `pool : ∀ t o, V.OwnerK s (V.poolOwn t) o → …`, `pempty`, `freeN : ∀ t o, …`, `sbytes`, `sval`, `iblk`; `clear`/`live`/`ready` use `V.allLive s` |
| `VSch.ZeroOk.root` | field `root : ∀ t, (V.pool t).glob = some V.g` | field `poolGlob : ∀ t, (V.pool t).glob = if V.poolOwn t = .root then some V.g else none`; helper theorem `ZeroOk.root (hZ : V.ZeroOk) {t} (hr : V.poolOwn t = .root) : (V.pool t).glob = some V.g` |

### 3.2 Pool state transitions, frame rules, and view-level call rules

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

### 3.3 Field writes, cross-references, and `Typed` / `RowPtrField`

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `VSch.WriteOk` | `∀ k, g ∉ (V.ix k).on ∧ (g ∈ (V.ix k).rn → ∀ b, y = .row b → (∀ o, b ∉ s.ix k o) ∧ V.keyF k = some g ∧ (V.ix k).kOk g v (V.keyN k v))` | `∀ k, g ∉ (V.ix k).on ∧ (g ∈ (V.ix k).rn → ∀ b, y = .row b → b ∈ V.allLive s (V.elem k) → (∀ o, b ∉ s.ix k o) ∧ V.keyF k = some g ∧ (V.ix k).kOk g v (V.keyN k v))` |
| `abs_live_of_mem_ix` | `b ∈ s.ix k o → b ∈ s.live (V.elem k)` | `b ∈ s.ix k o → b ∈ V.allLive s (V.elem k)` (definitionally `s.live (V.elem k) (.glob V.g)` for root pools) |
| `xrefMaybe_callAt` / `unxref_callAt` / `ohash_fit` | `hb : b ∈ s.live t` | `hb : b ∈ V.allLive s t` |
| `Typed.alloc` / `RowPtrField.alloc` | `(hfresh : ∀ t', b ∉ s.live t')` | `(hfresh : ∀ t', b ∉ V.allLive s t') (hpe : ∀ t' o, OfRow b o → s.live t' o = [])` (plus `Typed.allocAt` / `Typed.deallocAt` / `RowPtrField.allocAt` / `RowPtrField.deallocAt`) |
| `Typed.setVal_row_abs` | `hA hT (hb : b ∈ s.live t) hv` | `(hord : V.PoolOrd) hA hT (hb : b ∈ V.allLive s t) hv` |
| `Typed.row_{u8,u32,u64,bool}`, `Typed.setVal_row`, `Typed.setVal_inl` | `b ∈ s.live t` | `b ∈ V.allLive s t` |

### 3.4 Generic store (`Amcc.View.GStore` and `Footprint`)

| Symbol | 1.0.0 form | 1.1.0 form |
| --- | --- | --- |
| `Slot` | `.pool (t : Fin V.np)` | `.pool (t : Fin V.np) (o : Obj)`, plus `.sval (o : Obj) (f : Ident)` |
| `SlotVal` | `.ix (rows : List Nat) (cap : Nat)` | `.ix (rows : List Nat) (cap : Nat) (blk : Option Nat)`, plus `.sval (v : List UInt8)` |
| `SameOutside.live` / `SameOutside.free` | `{t} (hn : ¬ fp (.pool t)) : st'.db.live t = st.db.live t` | `{t} {o} (hn : ¬ fp (.pool t o)) : st'.db.live t o = st.db.live t o` (and `free`) |
| `DbInv` / `GWf` derived lemmas | `DbInv.live_nodup t`, `free_nodup t`, `free_not_live`, `live_apart`, `GWf.next_not_live`, `next_not_free` (no owner arg) | per-owner `DbInv.live_nodup t o`, `free_nodup t o`, `free_not_live` (`∀ t' o'`), `live_apart_at` (`t = t' ∧ o = o'`), `GWf.next_not_live` / `next_not_free` (`∀ t' o'`), plus `allLive` variants (`allLive_nodup`, `free_not_allLive`, `live_apart`, `next_not_allLive`) |
| `poolAllocMaybe_*` / `poolDelete_*` / `poolReserve_*` | no `oa : OwnArg` parameter (`poolAllocMaybe_pre db`, `poolDelete_pre t db mb`, `poolReserve_pre n`, etc.) | take `oa : OwnArg` (`poolAllocMaybe_pre t db oa`, `poolDelete_pre t db oa mb`, `poolReserve_pre t db oa n`, etc.); for root pools `oa = .root` |
| `poolDelete_pre` | checks live membership, `notInAnyIxB`, `ownedIxsEmptyB`, `ownedTarysUnallocB` | also checks `isOwnerB V db (V.poolOwn t) po`, `ownedIxsUnallocB V db t b` (all owned indexes released, `iblk = none`, preventing buffer leaks on recycle), and `ownedPoolsEmptyB V db t b` (trivially `true` when no pool is row-owned) |
| `DbInv` constructors / preservation | `dbInv_alloc_{head,fresh}`, `dbInv_dealloc`, `aryEmpty_{alloc,dealloc}` | `dbInv_allocAt_{head,fresh}`, `dbInv_deallocAt`, `aryEmpty_{allocAt,deallocAt}` |
| `FTgt` / `fieldGet_*` / `fieldSet_*` | inductive `FTgt := .root \| .row t`; `parseTgtArg`, `tgtLiveB`, `tgtObj` | `abbrev FTgt := Own` (`.row t` becomes `.rows t`, plus `.rootInl`, `.rootSub`, `.inl`, `.sub`); `fieldGet_*` / `fieldSet_*` take `Own` and `OwnArg` via `parseOwnArg` / `ownObj` / `isOwnerB` |
| `StoreCfg` / `StoreProofs` / `IxMeta` | 26 `GOp` ops; `IxMeta.thashStr t` | 32 `GOp` ops (`ixRelease`, `strClear`, `strPush`, `strLen`, `strGetByte`, `strEq`, plus string-keyed `hashFind`); `StoreCfg.strFields`, `StoreProofs.str`, `IxMeta.hashStrKey`, `IxMeta.thashStr t key`, `IxProof.hashStr?`, `HasIxReserve.hlkRel` |
| `storeCoverageOk` | `storeCoverageOk V cfg declPools declIxs declTarys excl` | adds `declFields` (`storeDeclaredFields`) and `"field"`/`"ctype"` exclusion categories |
| `VSch.empty` / `startState` | `V.empty V.rootFieldZero` | `V.emptyAt V.rootFieldZeroAt` (`V.empty` remains an abbreviation for root-only zeroing) |

### 3.5 Runtime allocator (`runtime/amcc_alloc.h`, `AMCC_STATE_IMPL`)

In 1.0.0, `runtime/amcc_alloc.h` defined `static amcc_state amcc_g;`, giving
every translation unit that included the header its own private heap and pools.
In 1.1.0, `runtime/amcc_alloc.h` declares `extern amcc_state amcc_g;` and
defines `amcc_g` only when `AMCC_STATE_IMPL` is defined before including the
header, ensuring one shared heap and pool table across all translation units:

- **Default region source (`runtime/amcc_region.c`)**: already defines
  `AMCC_STATE_IMPL` and includes `"amcc_alloc.h"`. Projects that link
  `runtime/amcc_region.c` require no changes.
- **Custom region source**: in the single translation unit that defines
  `amcc_region(void *ctx, size_t bytes)`, add `#define AMCC_STATE_IMPL` before
  `#include "amcc_alloc.h"` (and drop any local multi-TU patch to
  `amcc_alloc.h`). All translation units including `amcc_alloc.h` must compile
  with matching `AMCC_MAX_POOLS` and `AMCC_FAST_SLOTS`.

### 3.6 What stayed unchanged

- **Every `v1.0.0` generated C function and prototype (`*_gen.h`, `*_gen.c`)**: byte-identical to `v1.0.0` across all 49 accepted schemas. The only generated C diff vs `v1.0.0` is the addition of `<Field>_AbsReserveMaybe` and `<Field>_Release` prototypes and definitions for `Thash`, `Ohash`, and `Bheap` (160 added functions — 80 `AbsReserveMaybe` + 80 `Release` — across 24 schemas; 50/98 files unchanged before stripping and 98/98 files byte-identical once stripped).
- **Root-pool generic-store shims and signatures**: when `V.poolOwn t = .root`, `ownArgTys .root = []`, so:
  - `GOp.poolAllocMaybe t`, `GOp.poolDelete t`, and `GOp.poolReserve t` keep the exact same VLang argument lists and return types (`[] → some (.h t)`, `[.h t] → none`, `[.int] → some .int`);
  - generated C shim names (`gs_<Pool>_AllocMaybe`, `gs_<Pool>_Delete`, `gs_<Pool>_Reserve`) and C parameter lists (`(_inst)`, `(_inst, row)`, `(_inst, n)`) are unchanged;
  - existing VLang client programs over root pools need no source edits (only proof updates where postconditions reference `db.live t (.glob view.g)` and unpack `oa = .root` from `Store.law`, as seen in `contrib/vlang/VLang/AmccStoreClient.lean`).
- **Root-pool view abbreviations**: `V.alloc`, `V.dealloc`, `pool_allocMaybe_{head,empty,}_callAt`, `pool_alloc_callAt`, `pool_delete_callAt`, and `pool_delete_indexed_callAt` remain available for root pools, with `V.allLive s t` definitionally equal to `s.live t (.glob V.g)` and `hroot : V.poolOwn t = .root := by rfl` inferred automatically on `Laws.lean` `callAt` helpers.

## 4. What is proved

Every theorem cited below is checked by the Lean 4 kernel with only the three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Guarantee | Theorem / generated theorem name | Where it lives |
| --- | --- | --- |
| Per-function call specifications for `Tpool`, `Llist`, `Rbtree` (`Atree`), `Thash` (unique/non-unique, scalar/string key, incl. `AbsReserveMaybe`, `Release`), `Ohash` (incl. `AbsReserveMaybe`, `Release`), `Bheap` (incl. `AbsReserveMaybe`, `Release`), `Tary` (incl. `AbsReserveMaybe`, `Release`), `Lary`, `Inlary`, `Ptrary`, `Smallstr`, `Varlen`, `Fbuf`, `Bitfld`, `Bitset`, `Pmask`, `Charset`, `Fconst`, `Ccmp`, `CcmpS`, `Fcmp`, `Sort`, `Alias`, `Delptr`, `Init`, `Bitcurs`, `Msgs`, `Kafka`, `SsimLoad`, `Xref`, `Delete`, `Cascdel`, `BitLib`, `Lru`, `Winmm`, `Wheel`, `Rangemap`, `Ufind`, and `T5b` (`fdec`, `substr`, `numstr` reads) | `Amcc.Gen.*.*_spec`; universal `Amcc.Gen.SsimGuarantee.ssim_*_guarantee`; generated `Generated.<stem>.<Owner>_<field>_<Op>` | `Amcc/Gen/*Proof.lean`, `Amcc/Gen/SsimGuarantee.lean`, generated `<Stem>Spec*.lean` / `<Stem>Specs.lean` |
| Capability manifest completeness and theorem existence (678 call specifications, 9,528 theorems audited for standard axioms) | `Amcc.Gen.Manifest.manifest_unique`, `manifest_complete`, `manifest_specs_exist` | `Amcc/Gen/Manifest.lean`, `docs/CAPABILITIES.tsv`, `docs/STATEMENTS.txt` (checked by `./scripts/statements.sh`) |
| Whole-database abstract view (`VSch`, per-owner `live`/`free`, row/root/inline/embedded-struct owners and sub-object value fields, `Tary` arrays, non-trapping `AbsReserveMaybe` index reserve and `Release` buffer free, scalar/upptr and `Smallstr` fields, allocator coupling) | `Amcc.View.VSch.Abs`, `NamesOk`, `ZeroOk`, `str_write_frame`, `{thash,ohash,bheap}_{absReserveMaybe,release}_callAt`, `Amcc.Alloc.vmachine_free_alloc_heap`; generated `Generated.<stem>.view`, `view_names`, `view_zero` | `Amcc/Alloc.lean`, `Amcc/View/Abs.lean`, `Amcc/View/Ix.lean`, `Amcc/View/IxStr.lean`, `Amcc/View/IxMaybe.lean`, `Amcc/View/Str.lean`, `Amcc/View/NoAF.lean`, generated `<Stem>View.lean` |
| 32-operation generic store contract: well-formedness preservation, allocator-free relational specs, slot footprint framing, leak-free `poolDelete_pre` (`ownedIxsUnallocB`, `poolDelete_pre_no_ix_leak`), and trap-free C-subset shim refinement over any `ExtOf` program extension (incl. sub-object fields, `Smallstr` ops, string `hashFind`, `ixRelease`, and direct span lemmas) | `Amcc.View.GStore.runRaw_gWf`, `GStore.law`, `GStore.frame`, `GStore.op_shim_callAt`, `GStore.allShims_c17Ok`, `GStore.c17Ok_storeProg`, `GStore.sameOutside_empty`, `poolDelete_pre_no_ix_leak`, `strSetSpan_callAt`, `hashFindStr_span_callAt`; generated `Generated.<stem>.storeCfg`, `storeProofs`, `storeProg_wf`, `storeProg_c17Ok` | `Amcc/View/ExactAlloc.lean`, `Footprint.lean`, `GStoreBase.lean`, `GStoreAry.lean`, `GStoreIx.lean`, `GStoreRsv.lean`, `GStoreStr.lean`, `GStore.lean`, generated `<Stem>Store.lean` |
| Store coverage completeness (every declared `Tpool`, index, `Tary`, and plain field is either exposed in `storeCfg`/sub-object containers or listed in `storeExclusions` with a non-empty reason) | `Amcc.View.GStore.storeCoverageOk`; generated `Generated.<stem>.store_coverage_complete` (`by decide`) | `Amcc/View/GStore.lean`, generated `<Stem>Store.lean`, cross-checked against `.ssim` by `scripts/store-coverage.sh` |
| Start-state base case (CSubset & per-schema generated): zero-initialised globals (`initGlobals p`), empty heap (`hp = []`, `next = 0`, `ah = []`) represent `V.emptyAt V.rootFieldZeroAt`; `WfState V` inhabited by the real start state with empty pools, indexes, and arrays | `Amcc.View.initGlobals_of_wf`, `Amcc.View.GStore.{gAbs_startMem, gAbs_startMem_ext, wfStartState, startState_empty}`; generated `Generated.<stem>.{view_startOk, store_start_gAbs, storeProg_start_gAbs, storeStart, storeStart_gAbs, storeStart_empty}` | `Amcc/View/Start.lean`, `Amcc/Gen/Statements.lean`, generated `<Stem>Store.lean` |
| Start-state base case (ISO C17): parsed `CSem.CProgram` static zero-initialisation (C17 6.7.9p10) refines `startMem` and discharges `MemRep`, `MemTyped`, `AllSizesOk`, and `HostTyped` at `startHeapTypes := fun _ => none` | `Codegen.CStart.{cStartMem_of_resolveC, cStartMem_of_resolveC_noRo, cStartMem_of_resolveC_zeroRo, cStartMem_of_printed, cStartMem_of_printed_normPrint, transfer_callAt_from_start}` | `Amcc/Codegen/CStart.lean` |
| ISO C17 safety (`C17Ok`), CSubset-to-C17 compilation refinement, and header/impl print/parse round-trip | `Amcc.Gen.C17Safety.genSchema_c17Ok`, `Codegen.CCompileProof.printed_c_refines_callAt`, `printed_c_refines_callFun`, `Codegen.FastCheck.wf_of_wfFast`, `c17Ok_of_wf_and_extra`, `program2_print_roundtrip_any_direct`, `program2_print_roundtrip_any_norm`, `SsimGuarantee.ssim_printed_c_callAt`; generated `c17_wf_ok`, `c17_safety_ok`, `c17_readback_ok` | `Amcc/Gen/C17Safety.lean`, `Amcc/Codegen/CCompileProof.lean`, `Amcc/Codegen/FastCheck.lean`, `scripts/schema-proofs.sh` |
| End-to-end VLang clients over the generic store transferred to printed ISO C17 (`CSem.CCallFun`), including execution directly from `cStartMem` with zero memory hypotheses and verified allocator restoration after `ixRelease` + `poolDelete` | `VLang.AmccStore.{compile_correct_c17, compile_correct_c17_normPrint, compile_correct_c17_normPrint_start}`; `VLang.AmccStoreClient.{reserve_append_index_spec, release_and_delete_seg_spec, reserve_append_index_c17, release_and_delete_seg_c17}` (`committer.ssim`); `VLang.ExchangeStoreClient.{order_lifecycle_spec, order_lifecycle_c17, subobj_roundtrip_spec, subobj_roundtrip_c17, partition_new_spec, partition_new_c17_start, partition_new_c17_start_granted, book_reserve_release_spec, book_reserve_release_valloc_restored, book_reserve_release_c17}` (`exchange.ssim`); `VLang.RefdataStoreClient.{symbol_name_roundtrip_spec, symbol_name_roundtrip_c17, symbol_name_roundtrip_c17_start}` (`refdata.ssim`) | `contrib/vlang/VLang/AmccStore.lean`, `AmccStoreClient.lean`, `ExchangeStoreClient.lean`, `RefdataStoreClient.lean` |

The 32 operations of `Amcc.View.GStore.GOp` are:

- **Pools (`Tpool`, root-owned or row/inline/embedded-owned, 3 ops)**: `poolAllocMaybe`, `poolDelete`, `poolReserve`.
- **Scalar and pool-row pointer fields on any `Own` target (root, pool row, embedded `Val` struct chain, or inline array element, 2 ops)**: `fieldGet`, `fieldSet`.
- **Dynamic arrays (`Tary`, 8 ops)**: `aryReserveMaybe`, `aryAllocRoom`, `aryN`, `aryGetField`, `arySetField`, `aryRemoveLast`, `aryRemoveAll`, `aryRelease`.
- **Generic `VIx` indexes (`Llist`, `Rbtree`/`Atree`, `Ohash`, unique/non-unique scalar and string-keyed `Thash`, `Bheap`, 6 ops)**: `ixInsert`, `ixRemove`, `ixN`, `ixCap`, `ixFirst`, `ixNext`.
- **`Rbtree` ordered reads (5 ops)**: `rbLast`, `rbPrev`, `rbFind`, `rbFirstGe`, `rbLastLt`.
- **Hash key lookup (1 op)**: `hashFind` (`Ohash`, unique scalar `Thash`, and unique string-keyed `Thash` via a live probe row).
- **Non-trapping index capacity growth & buffer release (2 ops)**: `ixReserveMaybe`, `ixRelease` (`Thash`, `ThashNu`, string-keyed `Thash`, `Ohash`, `Bheap`).
- **Strings (`rpascal` `Smallstr` on pool rows, 5 ops)**: `strClear`, `strPush` (silently clips at capacity `N`), `strLen`, `strGetByte`, `strEq`.

Across the 13 downstream project schemas (`multi-asset-exchange/schema/*.ssim`,
`stream-engine/schema/*.ssim`), 12 are accepted by `Dmmeta.check` (5,796
generated theorems including start-state lemmas, `AbsReserveMaybe`, and
`Release` specs; 2,195 functions covered, 0 functions listed as not covered).
All 12 achieve 100% container coverage
(`exchange` 10/24/2, `book` 2/4/0, `refdata` 3/4/0, `stream` 9/25/0, `store`
4/9/1, `committer` 6/6/2, `cmdst` 4/4/0, `appender` 3/4/0, `msgstore` 2/2/0,
`repair` 2/2/0, `client` 1/0/0, `cursor` 1/0/0), and 8 of 12 (`refdata`,
`appender`, `client`, `cmdst`, `committer`, `cursor`, `msgstore`, `repair`)
have 0 field exclusions; the remaining 4 (`book`, `exchange`, `store`,
`stream`) exclude only unstored ctypes (`Trade`, `Report`, `Posting`, `Params`),
pointers to non-pool/root objects (`Level.p_side`, `Order.p_side`,
`CascadeFrame.p_cascade`, `Partition.c_call`, `Book.p_partition`,
`Client.p_partition`), and `Lary` (`Partition.log` / `PartRec` in `stream.ssim`).
Across the 39 repository schemas in `scripts/ssim/`, 37 are accepted (10,484
generated theorems, 3,759 functions covered, 3 `Numstr.SetnumMaybe` functions in
`t5b.ssim` listed as not covered).

## 5. What is trusted / assumed

The trusted computing base for executing AMCC-generated C consists of:

1. **Lean 4 kernel and standard axioms.** Lean `v4.26.0` plus `propext`,
   `Classical.choice`, and `Quot.sound` (verified across the entire library by
   `./scripts/statements.sh`, across `Amcc.View.Start` / `Codegen.CStart`, and
   across every schema built by `./scripts/schema-proofs.sh`).
2. **C compiler, linker, and libc.** The compiler (`gcc` / `clang`) and C
   library used to compile `<stem>_gen.c`, `runtime/amcc_region.c`, and any
   linked application code.
3. **Runtime C files under `runtime/`.**
   - `runtime/amcc_alloc.h` (hand-written C): declares one program-wide
     allocator state (`extern amcc_state amcc_g;`, defined in exactly one TU
     under `#ifdef AMCC_STATE_IMPL`) and implements `amcc_alloc`, `amcc_free`,
     `amcc_alloc_n`, `amcc_free_n`, and `amcc_zero_row`. Routes fixed-size rows
     (`< 4096` B, 8-byte aligned, up to `AMCC_MAX_POOLS = 32` distinct sizes)
     through a direct-indexed `amcc_g.fast[size >> 3]` table to per-size
     `valloc` pools (no readiness check on the fast path), routes dynamic
     arrays to the `valloc` TLSF heap (`AMCC_ALIGN = 8`), and zeroes allocated
     rows and arrays. Must match `Amcc.Alloc.routeBySize` and return zeroed,
     non-overlapping 8-byte-aligned memory or `NULL`.
   - `runtime/amcc_region.c` (hand-written C): defines `AMCC_STATE_IMPL` before
     `#include "amcc_alloc.h"` (providing the single `amcc_g` definition) and
     implements the default `amcc_region(ctx, bytes)` calling `malloc(bytes)`
     (the only `malloc` call in the runtime). Must return a fresh region of at
     least `bytes` bytes or `NULL`.
   - `runtime/valloc.h` (22,591 bytes): vendored copy of
     `deps/verified-alloc/alloc.h` (`verified-alloc` tag `v0.1.0`, commit
     `e7b29d6`), checked byte-identical by `./scripts/check-vendored.sh`.
4. **Vendored allocator (`deps/verified-alloc`) — proved vs assumed.**
   - *Proved in `deps/verified-alloc`*: `Valloc.Instances` proves the Lean
     TLSF/pool models satisfy `Valloc.Contract`, and `Valloc/Refine/*` proves
     refinement to `Valloc`'s C printer that emitted `alloc.h`.
   - *Proved in AMCC (`Amcc/Alloc.lean`)*: `Amcc.Alloc.ofValloc` instantiates
     `CSubset.Alloc` from `Valloc.Contract`; `refuse_pool` and `refuse_heap`
     prove that refusal happens only when no spare block fits and the region
     source cannot supply a chunk.
   - *Assumed / not formally linked*: `refuse_pool` assumes the replayed heap is
     well-formed and pools are linked to it (the induction over arbitrary
     allocation histories is not proved in `Amcc/Alloc.lean`), and AMCC does not
     formally link `runtime/valloc.h`'s byte-level C execution into
     `Amcc.Codegen.CSem`.
5. **Formal semantics definitions.** `Amcc/CSubset/Eval.lean` and
   `Amcc/Codegen/CSem.lean` are trusted as faithful models of ISO C17
   execution. `bash scripts/smoke.sh` provides an empirical differential check
   comparing compiled C binaries against the Lean semantics on representative
   drivers.
6. **`.ssim` front end and CLI I/O.** `Amcc/Dmmeta/Ssim.lean` and `Main.lean`
   read `.ssim` text from disk and write `.h`/`.c`/`.lean` files. Generated
   proofs are stated against the parsed `Dmmeta.Db` term in `<Stem>.lean`, and
   `amcc --parse-back` / `c17_readback_ok` check that the printed C parses back
   to the proved AST (`Amcc/Generated/<Mod>Check.lean` checks that `program`
   equals `genSchema` on the checked-in schemas).

### Remaining hypotheses in start-state and from-start client theorems

The start-state theorems discharge all five memory hypotheses of the C17
transfer theorem (`GAbs`, `MemRep`, `MemTyped`, `AllSizesOk`, `HostTyped`) plus
`htyargs` for standard generated schemas (`p.ro = []`, `p.hosts = []`). What
remains cannot be discharged statically inside AMCC:

- **Clean static start before the first verified call (C17 6.7.9p10)**:
  `cStartMem` models C static storage zero-initialisation of `g_<Root>` with an
  empty heap (`hp = []`, `next = 0`). The enclosing program's `main` must not
  mutate `g_<Root>` or run unverified code/constructors that violate this state
  before invoking the first verified entry point.
- **Read-only globals (`p.ro ≠ []`, `EnvRep cro ro`, `EnvTyped p startHeapTypes ro …`)**:
  every `genSchema` schema has `p.ro = []`, so `cStartMem_of_printed` /
  `cStartMem_of_printed_normPrint` discharge `ro = []` with no hypothesis. When
  an extended program declares `p.ro ≠ []` and the kernel writes runtime
  configuration into `ro` before the first call, the caller must supply `EnvRep`
  and `EnvTyped` for those runtime values (if left zero-initialised,
  `cStartMem_of_resolveC_zeroRo` discharges both automatically).
- **External host oracle (`p.hosts ≠ []`, `HostRep chost host`, `HostTyped p host`)**:
  every `genSchema` schema has `p.hosts = []`, so `Host.none` / `CHost.none`
  discharge both automatically. Programs linking external host calls must
  supply `HostRep` / `HostTyped` for the host implementation.
- **Caller entry-point arguments (`hinst`, `hnoH`, `hrargs`)**:
  `hinst` identifies the `_inst` pointer (discharged for `&g_<Root>` by
  `rootPtr_valHasTy_start`); `hnoH` excludes passing a non-null row handle
  before any heap block exists (vacuous when `args = []` or only scalars/`NULL`
  are passed); `hrargs` states that the C caller's `CSem.Val` arguments
  represent `&g_<Root>` and the abstract VLang arguments at the C FFI boundary.
- **Allocator policy (`al : CSubset.Alloc`, `al.grant …`)**: all start-state
  theorems quantify universally over any allocator `al` (covering both grant
  and clean refusal). Proving that an allocation succeeds rather than cleanly
  refusing (as in `partition_new_c17_start_granted`) requires a hypothesis on
  `al.grant` matching the linked runtime allocator.

## 6. Known limits

- **Uncovered generated functions (`Numstr.SetnumMaybe`, `Atree`).**
  `Numstr.SetnumMaybe` is emitted without a call specification (the only 3
  functions listed as `not covered` across all 49 accepted schemas, in
  `scripts/ssim/t5b.ssim`: `Row_num_SetnumMaybe`, `Row_small_SetnumMaybe`,
  `Row_sn_SetnumMaybe`); clients cannot cite a proved spec for it. `Atree`
  fields are lowered to `Rbtree` (`Gen.atreeAsRbtree`), so callers receive
  red-black tree code and `Rbtree` proofs rather than AVL tree balancing.
- **Client C17 theorem shape (`ok ∨ soft trap`).** `compile_correct_c17`,
  `compile_correct_c17_normPrint`, and `compile_correct_c17_normPrint_start`
  prove that a compiled VLang function has zero ISO C17 undefined behavior and
  either returns the proved abstract result/state or takes a VLang soft trap;
  ruling out soft traps is proved separately at the VLang level (as done in
  `AmccStoreClient`, `ExchangeStoreClient`, and `RefdataStoreClient` under their preconditions).
- **No pool-release operation (`ownedPoolsEmptyB`).** A row-owned `Tpool` has
  `Alloc`, `AllocMaybe`, `Reserve`, and `Delete` and nothing that hands its
  free-list blocks back to the allocator (same as `amc`'s `Tpool`).
  Consequence: `poolDelete_pre` requires `ownedPoolsEmptyB db t b = true`
  (`live = [] ∧ free = []` for every owned pool), so a row whose owned `Tpool`s
  have ever had a row allocated or reserved cannot be deleted through the store
  contract. Neither downstream project deletes such a row (only `Partition`
  owns pools, and partitions live for the whole run). Adding support later
  requires emitting a `Tpool` `Release` function that walks and frees free-list
  blocks, proving its spec, and adding a `GOp` and shim.
- **Row-owned `Tary` and index buffer deletion.** Unlike `amc`'s `Uninit`
  destructor, AMCC's `Tpool.Delete` does not automatically free backing blocks
  of `Tary`, `Thash`, `Ohash`, or `Bheap` fields owned by the deleted row.
  Consequence: callers must empty any owned index and call `<Field>_Release`
  (`ixRelease` / `aryRelease`) before `Tpool.Delete` / `poolDelete` to satisfy
  `ownedIxsUnallocB` and `ownedTarysUnallocB` and return the backing buffers to
  the allocator.
- **Rejected fragment schemas.** `Dmmeta.check` requires an `amcc.root` ctype
  and declarations for all referenced ctypes. Consequence: standalone fragments
  such as `multi-asset-exchange/schema/kernel.ssim` (`field Db.config: ctype Db
  is not declared`) and `scripts/ssim/{smallstr,upptr}.ssim` (`no root ctype`)
  are rejected and must be combined with a full root schema before running
  `amcc --ssim`.
- **Generic-store exclusion kinds (`storeExclusions`).** The store contract
  excludes: `Ptrary` (`Ptrary reftype has no VIx store contract`), `Lary`
  (`Lary reftype has no store contract`, e.g. `Partition.log` and its
  `Lary`-only element `PartRec` in `stream.ssim`), indexes whose elements are
  not allocated from a `Tpool`, pointers whose target is not a pool row
  (embedded sub-objects or the root global; reachable via owner handle + static
  path/index), non-`rpascal` `Smallstr` (padded) and `Smallstr` fields not on
  pool rows, non-scalar `Tary` element leaves, unstored ctypes (e.g. `Trade`,
  `Report`, `Posting`, `Params`), and specialized reftypes (`Bitfld`, `Charset`,
  `Varlen`, `Fbuf`, `Ufind`, `Opt`, `Delptr`, `Alias`, scalar `Inlary`).
  Consequence: those fields still have per-function call specs in
  `<Stem>Specs.lean`, while `store_coverage_complete` requires every omission
  from `storeCfg` to appear in `storeExclusions` with a non-empty reason.
- **Fixed size and index bounds.** `Tary` and `VIx` lengths are bounded below
  `2^29`, hash bucket/slot counts below `2^30`, `Tpool.Reserve` counts and
  `N`/`Cap` widths below `2^32`, and `GStore` integer ABI values in
  `[0, 2^64 - 1]`. Consequence: calls beyond these bounds fail store
  preconditions (or trap in raw generated `Alloc`/`Reserve`).
- **`LibraryModel.lean` keyword collision.** `scripts/ssim/library.ssim`
  declares a field named `open` (a Lean 4 keyword in generated record syntax);
  `Library.lean`, `LibrarySpecs.lean`, `LibraryView.lean`, and
  `LibraryStore.lean` build and are verified, while `LibraryModel.lean` is not
  imported by `Amcc.lean`.

## 7. Performance

Measured in `docs/BENCH.md` on `scripts/ssim/round1.ssim` at `N = 10⁶` rows
against OpenACR `amc` (`24bfc98`, C++ `bin/abt -cfg release`), AMD Ryzen AI 9
HX 370 (x86-64, Ubuntu 24.04), GCC 13.3.0 `-O3 -msse4.2`, pinned to core 2,
median of 5 idle runs. Row size matches `amc`: `sizeof(Item) = 176` bytes
(3 cache lines; down from 232 B pre-fix). Because every `v1.0.0` generated
function in AMCC 1.1.0 is byte-identical to `v1.0.0` (only new
`*_AbsReserveMaybe` and `*_Release` functions were added), all generated-code
timings match 1.0.0.

### Headline results at `N = 10⁶` (ns/op, `AMCC (ii) -flto` vs `amc (abt)`)

| Operation | `amc (abt)` | `AMCC (ii) -flto` | Ratio (`AMCC/amc`) |
| --- | ---: | ---: | ---: |
| `Tpool Alloc (new row)` | 28.6 | 26.6 | 0.93x |
| `Tpool Alloc (free list)` | 86.5 | 85.9 | 0.99x |
| `Tpool Delete` | 45.6 | 32.5 | 0.71x |
| `Llist Insert` / `Remove` / `Iter` | 16.6 / 27.7 / 102.5 | 13.8 / 21.2 / 106.0 | 0.83x / 0.77x / 1.03x |
| `Tree Insert` (`Rbtree` vs `Atree`) | 1127.7 | 860.9 | 0.76x |
| `Tree Remove` (`Rbtree` vs `Atree`) | 806.3 | 161.3 | 0.20x |
| `Tree Find` / `First` / `Iter` | 247.5 / 5.0 / 120.2 | 238.0 / 0.2 / 117.7 | 0.96x / 0.04x / 0.98x |
| `Thash InsertMaybe` (seq / rand) | 51.1 / 71.8 | 49.1 / 71.9 | 0.96x / 1.00x |
| `Thash Find hit` (seq / rand) | 22.0 / 31.9 | 23.2 / 32.8 | 1.05x / 1.03x |
| `Thash Remove` (seq / rand) | 44.9 / 53.5 | 25.5 / 32.3 | 0.57x / 0.60x |
| `Bheap Insert` / `RemoveFirst` / `Remove` | 41.2 / 453.1 / 138.5 | 34.8 / 300.2 / 106.4 | 0.84x / 0.66x / 0.77x |
| `Tary Alloc` / `RemoveLast` / `Find` | 1.0 / 0.8 / 2.9 | 0.6 / 0.4 / 2.9 | 0.60x / 0.50x / 1.00x |
| `XrefMaybe (5 indexes)` | 1228.0 | 987.2 | 0.80x |
| `Unxref (5 indexes)` | 965.0 | 316.4 | 0.33x |

### Slower items (deferred past 1.1.0)

- **Hash find-miss** (`Thash Find miss` 21.5 vs 19.0 ns = **1.13x** seq and
  30.1 vs 28.2 ns = **1.07x** rand at 10⁶; 1.74x seq at 10³; `Ohash Find miss`
  2.15x seq at 10³, 1.05x seq / 0.87x rand at 10⁶): pure-CSubset Mix13 +
  `bswap32` hash vs `amc`'s hardware `crc32q` instruction, plus 4 KB page dTLB
  misses on the 16 MB bucket table. Deferred.
- **Open-addressing hash remove** (`Ohash Remove` vs `amc` chained `Thash`:
  58.0 vs 44.9 ns = **1.29x** seq, 115.0 vs 53.5 ns = **2.15x** rand at 10⁶;
  1.90x–2.18x rand across 10³–10⁶): backward-shift deletion touches multiple
  probe slots vs O(1) chain unlink in chained `Thash`. Deferred.
- **Array grow (`Tary Reserve`, no `realloc`)** (7.8 vs 1.0 ns/elem = **7.80x**
  at 10⁶; 2.67x at 10³): `Tary` allocates a new block, copies elements, and
  frees the old block instead of using `realloc`/`mremap`. Deferred.
- **Unchecked array read (`Tary qFind`)** (3.0 vs 2.1 ns = **1.43x** at 10⁶;
  2.00x at 10³ sub-ns noise): 4 KB page dTLB pressure vs `amc`'s 2 MB
  `MAP_POPULATE` regions. Deferred.
- **Small-pool start-up (`Tpool Alloc` at small N)** (`Tpool Alloc (new row)`
  38.1 vs 28.7 ns = **1.33x** at 10³, 39.3 vs 32.9 ns = **1.19x** at 10⁴;
  faster at 10⁵ 0.74x and 10⁶ 0.93x; `Tpool Alloc (free list)` 2.6 vs 2.2 ns =
  **1.18x** at 10³, 0.99x–1.00x at 10⁴–10⁶): full 176 B zeroing on recycle.
  Deferred.

## 8. Notes for projects pinning this release

- **Self-contained dependency graph.** No sibling `verified-alloc` checkout is
  needed: `lakefile.toml` pins `valloc` to the trimmed vendored tree at
  `deps/verified-alloc` (`v0.1.0`, commit `e7b29d6`), verified by
  `./scripts/check-vendored.sh`.
- **`CSubset.BinOp.shl`.** `Amcc.CSubset.Syntax.BinOp` includes `.shl`;
  downstream code matching on `BinOp` must handle it.
- **Non-trapping `<Field>_AbsReserveMaybe` and `<Field>_Release` for `Thash`, `Ohash`, `Bheap`, and `Tary`.**
  These are AMCC additions not emitted by `amc`:
  - **Before any insert that must not trap** (for example, network-facing
    stream/order creation under memory pressure), call
    `<Owner>_<field>_AbsReserveMaybe(owner…, <Owner>_<field>_N(owner…) + 1)`
    before `InsertMaybe` / `Insert`. On `false`, the index and its existing
    entries are unchanged and the caller can return failure cleanly instead of
    trapping; on `true`, the following insert is guaranteed to find room and
    perform zero allocations.
  - **Start-up provisioning that must fail cleanly** (for example, pre-sizing
    hash tables and binary heaps during engine creation) should call
    `<Owner>_<field>_AbsReserveMaybe(owner…, cap)` instead of trapping
    `AbsReserve` / `Reserve`, propagating failure when it returns `false`.
  - **Before deleting a row that owns a `Thash`, `Ohash`, `Bheap`, or `Tary`**
    (or when reclaiming an empty index's buffer), empty the index and call
    `<Owner>_<field>_Release(owner…)` (or `ixRelease` / `aryRelease` through
    the generic store) before `Tpool.Delete` / `poolDelete`. This replaces
    hand-written `amcc_free_n` calls reaching into generated struct fields
    (such as `ind_order_slots`, `ind_stop_slots`, and `bh_expiry_elems` in
    `amcc_book_free`), leaves the fields identical to start state (`NULL`/`0`/
    `0`) so later reserves/inserts work as on a fresh index, and satisfies
    `ownedIxsUnallocB` / `ownedTarysUnallocB` in `poolDelete_pre`.
- **Generated C changes from the speed branch.** Scalar `Thash`/`Ohash` uses
  Stafford Mix13 + `bswap32` (`bswap32(hi32((k ^ (k >> 33)) ·
  0xBF58476D1CE4E5B9))`), `Rbtree` `LowerBound` is branchless, insert paths
  guard `Reserve`/`AbsReserve` calls inline, and non-pinned ctypes pack flags
  and co-locate index links with keys (`Amcc/Gen/Schema.lean`, `pinnedCtypes`
  preserves wire/file layouts).
- **Per-owner `View.State.live`/`free` and `Slot.pool`.** `View.State.live` and
  `View.State.free` have type `Fin np → Obj → List Nat`, and `Slot.pool` takes
  `(t : Fin V.np) (o : Obj)`. For root pools (`V.poolOwn t = .root`),
  `V.allLive db t` is definitionally `db.live t (.glob V.g)`. See Section 3 for
  the full porting table from `v1.0.0`.
- **Owner arguments on pool ops.** `GOp.poolAllocMaybe`, `poolDelete`, and
  `poolReserve` take `ownArgTys (V.poolOwn t)` as leading runtime arguments
  (empty for root pools, so root-pool VLang call sites keep the same signature;
  `[ownerHandle]` for row-owned pools).
- **`ixReserveMaybe`, `ixRelease`, `Smallstr` ops, and string-keyed `Thash`.**
  `GOp` has 32 operations: `ixReserveMaybe` and `ixRelease` give non-trapping
  growth and empty-index buffer release for `Thash`/`ThashNu`/`Ohash`/`Bheap`;
  `strClear`, `strPush`, `strLen`, `strGetByte`, and `strEq` read and write
  `rpascal` `Smallstr` fields on pool rows (clipping silently at capacity `N`,
  tracked in `View.State.sval` / `Slot.sval`); and `hashFind` supports unique
  string-keyed `Thash` via a live probe row (with direct CSubset span theorems
  `strSetSpan_callAt` and `hashFindStr_span_callAt` in `Amcc.View.GStoreStr`).
- **Generated `<Stem>Store.lean` exports.** Clients import `<Prefix>.<Stem>Store`
  to access `storeCfg`, `storeProofs`, `storeProg_wf`, `storeProg_c17Ok`,
  `storeDeclaredPools`, `storeDeclaredIxs`, `storeDeclaredTarys`,
  `storeDeclaredFields`, `storeExclusions`, `store_coverage_complete`,
  `view_startOk`, `store_start_gAbs`, `storeProg_start_gAbs`, `storeStart`,
  `storeStart_gAbs`, `storeStart_empty`, and named aliases `p_<Pool>`,
  `i_<Owner>_<Ix>`, `a_<Owner>_<Tary>`, `f_<Owner>_<Chain>_<Field>`,
  `sf_<Elem>_<Field>`, and `af_<Owner>_<Tary>_<Leaf>`.
- **One program-wide allocator state (`AMCC_STATE_IMPL`).** `runtime/amcc_alloc.h`
  declares `extern amcc_state amcc_g;` and defines it only under
  `#ifdef AMCC_STATE_IMPL`. Link `runtime/amcc_region.c` (which defines
  `AMCC_STATE_IMPL` and `amcc_region`) or define `AMCC_STATE_IMPL` before
  `#include "amcc_alloc.h"` in the single unit that provides your custom
  `amcc_region`.
- **`--module-prefix`.** Pass `--module-prefix <Prefix>` to `amcc --ssim <file>
  --out <dir> --module-prefix <Prefix>` when checking generated Lean files into
  a downstream repository under a custom module prefix (e.g. `Generated`).

## 9. How to check it yourself

Measured wall-clock times below are from a clean archive on a 24-thread Linux
machine (AMD Ryzen AI 9 HX 370, Ubuntu 24.04, `nproc = 24`, default 8 MB stack
`ulimit -s = 8192`).

```bash
# 1. Verify vendored verified-alloc hashes and runtime/valloc.h (<1 s)
./scripts/check-vendored.sh

# 2. Cold build of the Lean library and checked-in generated proofs (~5m 12s on 24 threads)
lake build

# 3. Build the amcc generator binary (~21 s after lake build)
lake build amcc

# 4. Axiom audit, call-spec fingerprints, and CAPABILITIES.tsv (~18m 17s)
./scripts/statements.sh

# 5. Full acceptance gate on all 39 repo schemas (37 accepted, 2 fragments skipped; ~14m 10s)
./scripts/schema-proofs.sh

# 6. Full acceptance gate + store coverage on external schemas (~14m 8s for 13 project schemas)
./scripts/schema-proofs.sh /path/to/schema1.ssim /path/to/schema2.ssim

# 7. Store coverage check alone (<5 s per schema)
./scripts/store-coverage.sh /path/to/schema.ssim

# 8. Differential C smoke test: compile with -Wall -Wextra -Werror, run, parse-back,
#    multi-TU amcc_g sharing, ASan/UBSan random allocator refusal tests for AbsReserveMaybe,
#    and ASan/UBSan/LeakSanitizer Release leak tests (~35 s warm)
bash scripts/smoke.sh

# 9. Quick benchmark harness sanity pass against an OpenACR checkout (~26 s on 24 threads)
REPS=1 GPROF=0 bash scripts/bench-compare.sh /path/to/openacr 1000 10000

# 10. Full timed benchmark run (reproduces docs/BENCH.md; run on an idle host)
CHECK_IDLE=1 bash scripts/bench-compare.sh /path/to/openacr
```
