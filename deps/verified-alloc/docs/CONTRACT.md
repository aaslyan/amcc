# The allocator laws

`docs/Contract-from-MAE.lean` is a copy of the exchange's
`spec/Mem/Contract.lean`, written in Phase 5 for later proof (exchange plan
item O-13). Phase 1 moves it to `Valloc/Contract.lean` under namespace
`Valloc` and proves it for the model. The laws may be refined if a proof shows
one is wrong or too weak. Every change is recorded here with its reason,
because the exchange cites these statements.

## Heap (TLSF)

The view is the regions given to the heap and the live blocks handed out
(`Blk = [addr, addr + size)`).

| Law | Says |
| --- | --- |
| `empty_view`, `wf_empty` | an empty heap has no regions and no blocks |
| `addRegion_view`, `wf_addRegion` | adding a disjoint, non-empty region adds exactly it |
| `alloc_some` | a block handed out is aligned, at least the size asked, and is the only change |
| `wf_alloc` | blocks stay disjoint, inside regions, and non-empty |
| `alloc_none` | **good fit:** allocation fails only if no free extent has `slack n al` bytes |
| `slack_le` | `slack n al ≤ n + n/2^SL + 2·al + 5·overhead`, the size-class rounding plus alignment and headers (constants for SL = 5, the C's) |
| `free_view`, `wf_free` | freeing a live block removes exactly it |
| `grow_fit` | `grow` (= `tlsf_alloc`) first uses the regions the heap has |
| `grow_some`, `wf_grow` | a block from `grow` is aligned, at least the size asked; the only other change is at most one new region |
| `grow_none` | `grow` fails only if the plain fit failed and the region source gave nothing, or gave a region too small for the request (it stays in the heap) |

Time (proved, `Valloc/C/ConstTime.lean`): on every heap state and every
argument, a call takes at most a fixed number of steps of the C semantics
(a step is one expression node, one statement, or one call; the region
source counts as one step):

| function | steps at most |
| --- | --- |
| `tlsf_alloc` (including growth through the source) | 1471 |
| `tlsf_free` | 536 |
| `tlsf_add_region` | 169 |
| `tlsf_block_size` | 13 |
| `pool_alloc` (including a new chunk from the heap) | 2682 |
| `pool_free` | 15 |

`costCall` counts the steps of an execution, following the semantics (the
loop iterations and the functions it actually runs); `boundCall` is
computed from the program text for code without loops, and `call_bound`
proves the first is at most the second. The pool's bounds assume its chunk
source is the heap's (`tlsf_chunk_source`). The model is a specification
and may scan; the C's bitmaps compute the same class, which the refinement
proves.

Proved in Phase 1: `Valloc.Model.Tlsf` is a `Heap` and
`Valloc.Model.PoolM H cfg` is a `Pool` over any `Heap H`
(`Valloc.Instances`), with only the standard axioms.

## Pool (fixed-size rows on the heap)

| Law | Says |
| --- | --- |
| `alloc_some` | a row handed out was not live; it is the only change |
| `free_view` | freeing removes exactly that row; it may be reused |
| `rows_in_chunks` | every live row is a whole `rowSize` slot of a chunk |
| `rows_nodup` | live rows are distinct |
| `chunks_live` | every chunk is a live block of the heap |
| `alloc_none` | allocation fails only if no row was free and the heap could not supply the next chunk, even by growing |

## What the exchange needs from these

The exchange's store contract assumes `orderAlloc_fresh` and
`levelAlloc_fresh`: an allocation yields new usable memory and damages
nothing allocated. Those follow from `Pool.alloc_some`, `rows_nodup` and
`rows_in_chunks`. Phase 7 states that derivation in the exchange, as a short
lemma, not a new proof of the allocator.

## Changes from the exchange's text

Decided with the user on 2026-10-24 (details in `docs/DESIGN.md` §10).

| Change | Reason |
| --- | --- |
| `al` is a power of two in `alloc_some`, `alloc_none`, `wf_alloc` | alignment is done by masking; other values have no meaning for TLSF |
| `addRegion_view`, `wf_addRegion` require `r.size ≤ maxRegion` (2^30) | the largest TLSF class holds blocks below 2^30 with `FL_INDEX_MAX = 30` |
| `slack_le`: `slack n al ≤ n + n/2^slBits + 2·al + 5·overhead` | the old bound `n + n/2^SL + al + 2·overhead` is false: it misses the rounding to 8 and to the 16-byte minimum, region padding, and the `al + 24` the alignment path searches for |
| new law `alloc_addRegion`: after adding a fresh region of `growSize n al` bytes, `alloc` succeeds | states what growing the heap buys; with it, a pool fails only when the region source fails |
| `Pool` takes the heap as an argument and returns it (`alloc : P → H → Option (Nat × P × H)`), instead of owning it | one heap serves every pool in the program |
| `Pool.alloc` leaves the heap alone or does exactly one `Heap.alloc` of a chunk; `chunks_live` is stated for the heap the operations ran on | other pools' chunks stay live; the pool's proof uses the heap's laws only |
| `Pool.nextChunk` is a fixed number of rows (comment said "doubles") | the basis (`pool.hpp`) grows by a fixed `PoolSize` |
| new: `Pool.avail`, `Pool.reserve`, `Pool.destroy` with laws | reservation, the open point below; `destroy` returns the chunks |
| new `Heap.grow` with `grow_fit`, `grow_some`, `grow_none`, `wf_grow` (user decision, 2026-10-24) | `tlsf_alloc` grows from the region source; the laws now describe it. A region the source gave that still did not fit the request stays in the heap, as in the C |
| `Pool` takes chunks with `Heap.grow`; `Pool.alloc : P → H → Option Nat × P × H` returns the heap on failure too; `alloc_none` says `grow` gave no chunk; `reserve_view` allows new regions; `reserve_fail` says some `grow` gave no chunk (same decision) | the C's pools take chunks through `tlsf_alloc`, which grows; the old laws assumed a heap that never grows |

## Open points (settled)

- **Reservation:** settled by `avail`/`reserve`: `0 < avail p` makes
  `alloc` succeed without the heap, `alloc`/`free` move `avail` by one,
  `reserve k` ensures `k ≤ avail`. "The next `k` allocations succeed" is a
  theorem.
- **Byte vs word addresses:** bytes. A `Blk.addr` is a region's abstract
  base plus a byte offset.

## Open points as first written

- **Reservation:** the exchange reserves capacity before an entry call, so
  that hot-path allocations cannot fail. State "after `reserve k`, the next
  `k` allocations succeed" as a law (exchange plan, allocation policy, Oct
  18).
- **Byte vs word addresses:** the laws use `Nat` addresses. Fix the unit
  (bytes) and how word offsets map to it.
