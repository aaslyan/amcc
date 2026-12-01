# TLA+ model

Phase 5: a TLA+ model of the heap, the pool and the region protocol,
checked with TLC. Files are in `tla/`:

| File | What |
| --- | --- |
| `Valloc.tla` | state, operations, actions |
| `Laws.tla` | invariants and action properties, named after the laws |
| `heap.cfg`, `grow.cfg`, `pool.cfg`, `real.cfg` | the configurations |
| `mut_*.cfg` | the same as `heap.cfg` with a deliberate bug |
| `Slack.tla`, `Slack.cfg` | `slack_le` as arithmetic |

Run: `java -cp tla2tools.jar tlc2.TLC -workers 16 -config heap.cfg Laws.tla`
(TLC 2.19; the runs below used `~/tla-plus/tla2tools.jar` on `server`).

## What is modelled

The spec follows the Lean model (`Valloc/Model/Heap.lean`, `Pool.lean`)
step for step, and adds the bitmaps that the Lean model leaves to the
refinement.

- **State.** `h`: the regions (base, length, physical blocks as address,
  size and free flag), one free list per class (LIFO), `fl_bitmap` and
  `sl_bitmap` (as sets of bits), and the live payloads. `user`: blocks the
  user allocated. `pool`: free rows, current chunk, next fresh row, chunks
  and live rows. `ev`: a history variable for the last operation, used
  only by the action properties and kept out of the state `VIEW`.
- **Heap.** `Fit` is `tlsf_fit` / `allocate`: rejects bad requests, looks
  up the search class, runs the C's two-level bitmap search, takes the head
  of the list, cuts the leading gap for alignment above 8, cuts off the
  tail, marks the block used. `Release` is `tlsf_free`: merges with a free
  previous block and a free next block, pushes the result. `AddRegion`:
  padding to 8, one free block and the sentinel, or an empty region if it
  is too small; a region over the limit is refused.
- **Region source.** An oracle. Asked for `min(MAXREG, max(GROW,
  growSize))` bytes, it either fails or returns a base from `SBASES` that
  is disjoint from every region. It fails once `MAXREGS` regions exist.
  `Alloc` is `tlsf_alloc`: fit; if that fails and there is a source, ask
  once, add the region, fit again. TLC explores every oracle answer.
- **Pool.** Alloc (free list, then fresh row, then a new chunk whose row 0
  is handed out), free, reserve (a counted loop of chunks, stops at the
  first failure) and destroy (frees every chunk, newest first). The pool
  takes chunks through `tlsf_alloc` with growth, as `tlsf_chunk_source`
  does in `alloc.h`.

Byte-level constants are the C's: header 16, granule 8, minimum block 16,
gap `32 + ...`, `need = adjust + al + 24`, grow size `t + t/2^SLL + 64`.
The class mapping is the C's with two parameters: `SLL`
(`SL_INDEX_COUNT_LOG2`, C: 5) and `FLC` (`FL_INDEX_COUNT`, C: 24). Then
`SMALL_BLOCK_SIZE = 4·2^SLL`, the largest region and the largest request
are `2^(FLC+SLL+1)` (C: 2^30), and `slack = need + need/2^SLL + 46`.

## Invariants and the laws they mirror

State invariants (`INVARIANTS` in the configs):

| TLA+ | Mirrors |
| --- | --- |
| `Inv_LenPos`, `Inv_LenLe` | `Region.Ok.len_pos`, `len_le` |
| `Inv_Shape` | `Region.Ok.shape`: the blocks tile the region from the first header to the sentinel (`Chain`) |
| `Inv_Small` | `Region.Ok.small` |
| `Inv_Sizes`, `Inv_Granule` | `Region.Ok.sizes`; header addresses are multiples of 8 (DESIGN §9.1) |
| `Inv_NoAdjFree` | `Region.Ok.noadj` |
| `Inv_Disjoint` | `Inv.disjoint` |
| `Inv_Spans` | `Inv.spans` |
| `Inv_ClassLt` | `Inv.size` with `class_lt`: every block has a class below the class count |
| `Inv_Lists` | `Inv.lists`: list `c` holds exactly the free blocks of class `c` |
| `Inv_Nodup` | `Inv.nodup` |
| `Inv_Live` | `Inv.live` |
| `Repr_Bitmaps` | the C's representation: a bitmap bit is set exactly when its list (level) is non-empty |
| `Repr_Search` | `tlsf_search` on the bitmaps finds the class `State.search` finds (`Refine/Search`) |
| `ViewWF_RegionsDisjoint`, `ViewWF_LiveDisjoint`, `ViewWF_LiveWithin`, `ViewWF_LivePos` | `View.WF` (`wf_empty`, `wf_addRegion`, `wf_alloc`, `wf_free`) |
| `Live_Owned` | every live block is the user's or a pool chunk, not both |
| `PInv_ChunkOk`, `PInv_Disjoint`, `PInv_CurOk`, `PInv_Perm` | `PInv` |
| `Pool_ChunksLive` | `Linked` (`chunks_live`) |
| `Pool_RowsInChunks`, `Pool_RowAligned`, `Pool_RowsNodup` | `Pool.rows_in_chunks`, `row_aligned`, `rows_nodup` |
| `Pool_AllocAvail` | `Pool.alloc_avail` |

Action properties (`PROPERTIES`, `Prop_<name> == [][<name>]_vars`), checked
on every transition:

| TLA+ | Mirrors |
| --- | --- |
| `Heap_AddRegionView` | `Heap.addRegion_view`; a refused region changes nothing |
| `Heap_AllocSome` | `Heap.alloc_some`: aligned, at least `n` bytes, the only change (plus the grown region) |
| `Heap_AllocNone` | `Heap.alloc_none`, good fit: if the fit over the current regions fails, no free extent of the view has `slack n al` bytes |
| `Heap_AllocAddRegion` | `Heap.alloc_addRegion`: after a fresh region of `growSize` bytes, the request succeeds |
| `Heap_AllocGrowNone` | `tlsf_alloc` fails only if the fit failed and growth failed (source failed, or the request needs more than the largest region) |
| `Heap_FreeView` | `Heap.free_view` |
| `Heap_FreeRestores` | after a free, the block's bytes are a free extent of the view |
| `Pool_AllocSome`, `Pool_AllocNone`, `Pool_FreeView` | `Pool.alloc_some`, `alloc_none`, `free_view` |
| `Pool_ReserveView`, `Pool_ReserveOk`, `Pool_ReserveFail` | `Pool.reserve_view`, `reserve_ok`, `reserve_fail` |
| `Pool_DestroyView` | `Pool.destroy_view` |

Constant checks (`ASSUME` in `Laws.tla`): the mapping facts of
`Params.lean` (`classLow_insertClass_le`, `lt_classLow_insertClass_succ`,
`le_classLow_searchClass`, `classLow_searchClass_le`, `classLow_768`) over
every size up to the largest region; `Heap.slack_le` when `SLL = 5`.

## Configurations and results

TLC 2.19, 16 workers on `server`, all clean.

| Config | Parameters | Distinct states | Generated | Depth | Time |
| --- | --- | --- | --- | --- | --- |
| `heap.cfg` | SLL 2, FLC 5 (max region 256); no source; user regions at 3 and 512 of 40, 200, 300 (refused) bytes; n ∈ {0,1,24,60,250}, al ∈ {1,3,16,32} | 4,026,522 | 101,866,257 | 33 | 5 min 42 s |
| `grow.cfg` | as heap, source at 1024, one user region, ≤ 2 regions; n ∈ {1,60,250}, al ∈ {1,32} | 1,145,081 | 13,123,681 | 31 | 1 min 22 s |
| `pool.cfg` | pool of 2 rows × 16 bytes, align 16, reserve k ∈ {1,3}, plus heap allocs of 24; source at 1024, user region 200 | 2,096,409 | 15,397,660 | 34 | 1 min 17 s |
| `real.cfg` | SLL 5 (the C's 32 lists, small blocks below 128), FLC 3 (max region 512); regions from the source only; n ∈ {1,200}, al ∈ {8,64} | 257,110 | 2,653,781 | 51 | 28 s |

Each law's premise is reached (checked once with negated properties): a
grown region that satisfies the request, a grown region that cannot
(n = 250), a pool chunk taken through growth, a failed pool alloc, a failed
reserve, a failed fit with free space present, destroy with two chunks.

`Slack.tla`: `slack_le` has no counterexample for slBits = 5 and
`n + al ≤ 8192`. For slBits = 2 it fails at `(n, al) = (1, 16), (2, 16),
(3, 16)` (slack 116 against a bound of 113): the law's constants
`2·al + 5·overhead` rely on slBits = 5, since the class rounding applies to
`need`, which includes `al + 24`. This is why `Laws.tla` checks `slack_le`
only for `SLL = 5`. The law is stated for the C's slBits = 5 and holds there.

### Mutations

| Config | Bug | Result |
| --- | --- | --- |
| `mut_nomerge.cfg` | `tlsf_free` skips both merges | `Inv_NoAdjFree` violated, 5-state trace (add, add, alloc, free) |
| `mut_trim.cfg` | trailing split when `s + 16 ≤ size` (remainder may be 0 bytes) | `Inv_Sizes` violated, 5-state trace |
| `mut_noalign.cfg` | alignment above 8 skips the leading gap | `Prop_Heap_AllocSome` violated, 4-state trace |
| `mut_skipclass.cfg` | the search starts one class above the search class | **not detected** (1,817,222 states, 2 min 41 s; also not in `real.cfg`) |

The last one is a limit, not a bug: `slack` has 46 bytes of margin plus a
class of rounding, so at these sizes a search that skips one class still
meets the good-fit law. The law bounds waste; it does not pin down the
search class. The differential test (same addresses as the C) is what
catches that kind of error.

## Limits

- Small scale: regions of at most 256 or 512 bytes, at most two regions,
  a few request sizes and alignments, one pool. The class mapping is
  parameterised; `SLL = 2` is not the C's value, and `real.cfg` uses the
  C's second level with fewer first levels.
- One pool. Several pools sharing the heap are not modelled (their laws
  are per pool, and other heap allocations are already interleaved).
- Addresses are numbers; the source returns bases from a fixed set.
  Overlapping or misaligned memory from the source is outside the oracle's
  promise and not explored. Freeing an address that is not live is
  undefined in the C and not modelled.
- No concurrency (the heap is single-threaded by design) and no liveness:
  every operation is one atomic step, so there is nothing to make progress
  on. The bitmap check `Repr_Search` is the only refinement-style check.
- The model checks the laws on reachable states of these configurations;
  it proves nothing about other sizes. The Lean proofs cover all sizes.

## Discrepancies found

None in the algorithm: the TLA+ model, written from the Lean model and
`alloc.h`, passes every law in every configuration. Noted while writing it:

1. **The pool's chunk source grows; the Lean `Pool` laws use the fit
   without growth.** `tlsf_chunk_source` calls `tlsf_alloc`, which refines
   `allocGrow`. `Pool.alloc_some`, `alloc_none` and `reserve_fail` are
   stated over `Heap.alloc`, which for `Tlsf` is `allocate` (no growth).
   With a source, a C pool alloc can succeed by growing the heap where
   `Heap.alloc h` is `none`, so `alloc_some`'s second case (`Heap.alloc h
   ... = some (c.addr, h')`) does not describe that step. The model checks
   the C's behaviour, with the growth version of these laws. No law in
   `Contract.lean` covers `allocGrow`; DESIGN §6 mentions `Heap.allocGrow`
   "in the laws".
2. **DESIGN §6** says growth asks for `max(grow_bytes, n + al + 64)`;
   §3a, the model (`growSize`) and `alloc.h` (`tlsf_grow`) use
   `t + t/32 + 64` with `t = need n al`.
3. **docs/CONTRACT.md**, the heap table, still gives the old `slack_le`
   bound `n + n/2^SL + al + 2·overhead`; the law and the changes table have
   `2·al + 5·overhead`.
4. `tlsf_grow` writes `t >> 5`, not `t >> SL_INDEX_COUNT_LOG2`; equal for
   the C's parameters.
