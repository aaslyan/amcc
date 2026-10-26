# BENCH — round 1's hot operations, ns/op

What the generated code costs, measured on `scripts/ssim/round1.ssim` at 10³
to 10⁶ rows. Reproduce with `HOST=server bash scripts/bench.sh` (or without
`HOST`, locally, with no profile).

## Method

- **Code.** `amcc --ssim scripts/ssim/round1.ssim` generates `round1_gen.c`.
  `bench/round1_bench.c` drives it. They are built with `gcc -O2` against the
  verified-allocator runtime (`runtime/amcc_alloc.h` on `valloc.h`, and
  `runtime/amcc_region.c` as the region source). The generator is unchanged.
- **Sizes.** One process per size N; `g_Root` holds the state.
- **Steady state.** Each structure is filled with N rows (not timed). Then,
  in rounds, a window of M = N/10 distinct random rows is taken out (timed:
  the remove) and put back with new random keys (timed: the insert). This
  runs until 10⁶ operations of each kind are done, so the size stays between
  0.9·N and N.
- **Lookups.** `Find` and `First` run at size N, on random keys that exist.
- **Timing.** `clock_gettime(CLOCK_MONOTONIC)` around each batch of M
  operations. Each cell is the median of 5 runs, pinned to one core with
  `taskset`.
- **Profile.** gprof only: the same driver built with `gcc -O2 -pg`, run at
  10⁶ rows, flat profile.
- **Machine.** AMD Ryzen AI 9 HX 370 (x86-64, Linux, Ubuntu 24.04), gcc
  13.3.0.

**Which index is which.**

| Row label | Field |
|---|---|
| llist | `Root.zd_parked` |
| rbtree | `Root.rb_item`, keyed by `qty` |
| thash | `Root.ind_item`, keyed by `id` |
| bheap | `Root.bh_item`, keyed by `deadline` |
| tpool | `Root.item_pool` |

- **xref.** `Item_XrefMaybe` and `Item_Unxref` cover `Item`'s five indexes
  for an unparked row with a deadline: `ind_item`, `Bucket.zd_item`,
  `Owner.zd_item`, `bh_item`, `rb_item`. `zd_parked`'s `inscond` is false.
- **Up-pointers.** Before each `XrefMaybe` the row's two up-pointers are set
  again, untimed, because `Unxref` clears them.
- **Row size.** `sizeof(Item)` is 224 bytes.

## ns/op

| operation                      |  10³ |  10⁴ |  10⁵ |   10⁶ |
|--------------------------------|-----:|-----:|-----:|------:|
| Llist Insert                   |  1.6 |  1.7 |  2.7 |  22.6 |
| Llist Remove                   |  2.1 |  2.3 |  7.3 |  34.9 |
| Rbtree Insert                  | 64.7 |  122 |  274 |  1109 |
| Rbtree Remove                  | 30.6 | 37.9 | 75.2 |   176 |
| Rbtree Find                    | 44.1 | 91.5 |  223 |   848 |
| Rbtree First                   |  0.8 |  0.8 |  0.8 |   0.8 |
| Thash InsertMaybe              |  5.7 | 13.9 | 68.8 |   224 |
| Thash Find                     |  2.5 |  7.4 | 33.9 |   100 |
| Thash Remove                   |  6.5 |  6.6 | 41.1 |   105 |
| Tpool Alloc (new row)          | 47.3 | 49.4 | 62.3 |  54.5 |
| Tpool Alloc (off the free list)|  3.5 |  7.6 | 21.4 |   120 |
| Tpool Delete                   |  2.6 |  3.6 | 20.2 |  37.6 |
| Bheap Insert                   | 15.2 | 15.7 | 18.5 |  57.3 |
| Bheap RemoveFirst              | 37.3 | 63.7 |  114 |   425 |
| Item_XrefMaybe (5 indexes)     | 80.8 |  158 |  582 |  1406 |
| Item_Unxref (5 indexes)        | 58.0 | 84.4 |  283 |   435 |

## The open-addressing Thash beside the chained one

`Root.ind_oitem` is an open-addressing `Thash` (`open:Y`, `docs/DIVERGENCE.md`
§4.13) over the same rows, keyed by the same `id`: same driver, same keys,
measured in round 2 (same machine, same method). The chained rows are from
the same run.

| operation                      |  10³ |  10⁴ |  10⁵ |   10⁶ |
|--------------------------------|-----:|-----:|-----:|------:|
| Thash InsertMaybe (chained)    |  6.8 | 13.9 | 73.8 |   236 |
| Thash InsertMaybe (open)       |  3.6 | 14.9 | 44.6 |   113 |
| Thash Find (chained)           |  2.5 |  4.5 | 35.6 |   100 |
| Thash Find (open)              |  1.1 |  4.3 | 14.9 |  44.2 |
| Thash Remove (chained)         |  3.7 |  6.8 | 42.0 |  99.8 |
| Thash Remove (open)            |  3.2 | 14.5 | 45.0 |   129 |

- **`Find` costs less than half at scale** (44 ns against 100 ns at 10⁶): a
  probe reads one slot (row pointer and cached hash side by side) and the row
  only on a hash match, about one cache miss for the slot and one for the row.
  The chained table reads the bucket, then the key and link of each row on the
  chain.
- **`InsertMaybe` too** (113 ns against 236 ns): the same probe finds a
  duplicate or the free slot, with no row read on the way.
- **`Remove` costs a little more** (129 ns against 100 ns): it reads the row's
  stored hash, probes for its slot, then shifts the cluster after it back,
  where the chained table only unlinks.
- The load is at most one half (the slots are at least twice the rows), so
  clusters stay short; at 10⁶ rows the slot array is 2²¹ slots of 16 bytes.

Runs vary by about ±20% at 10⁵, the size where the working set leaves the
caches. Below and above it they agree within a few percent.

## A Tpool row against a bare pool allocation

Each Tpool row is its own allocator block (phase-1 decision 4). Getting a
new one is `amcc_alloc(sizeof(Item))`, which does three things:
- finds the pool for that size (a linear scan over at most `AMCC_MAX_POOLS`
  sizes; three here);
- calls `pool_alloc`;
- zeroes the row with `memset`.

The comparison, on the same heap:

| operation                                  |  10³ |  10⁴ |  10⁵ |  10⁶ |
|--------------------------------------------|-----:|-----:|-----:|-----:|
| Tpool `Alloc`, new row                     | 47.3 | 49.4 | 62.3 | 54.5 |
| `amcc_alloc(224)`                          | 15.1 | 57.5 | 41.7 | 47.6 |
| bare `pool_alloc` + `memset(224)`          | 14.2 | 49.8 | 42.3 | 45.9 |
| bare `pool_alloc` (row never touched)      |  1.8 |  1.8 | 11.0 | 12.3 |
| Tpool `Delete` + `Alloc` off the free list |  6.1 | 11.2 | 41.6 |  157 |
| bare `pool_free` + `pool_alloc`            |  3.0 |  4.9 | 15.6 | 99.3 |

- **New rows: the cost is first-touching fresh memory.** A bare `pool_alloc`
  costs 2–12 ns. Writing the 224 fresh bytes costs 40–50 ns of page faults
  and cache fills, whichever allocator handed them out. From 10⁴ rows up,
  Tpool's new row costs what `amcc_alloc` costs, within the noise.
  - The pool for the row's size is found by a linear scan over at most
    `AMCC_MAX_POOLS` sizes (three here); it was not separately visible in
    these numbers.
  - At 10³, Tpool's 47 ns against 15 ns is warm-up: the Tpool test runs
    first in the process, when the heap is still growing from the region
    source.
- **No per-row memory overhead.** A row being its own block costs no memory
  per row: the pool keeps no header per row, only one link word per chunk of
  64 rows (0.06% at 224 bytes).
- **Rows off the free list: Tpool costs about 1.5–2× the bare pool.**
  - `Delete` calls `Item_Unxref`, which reads the row's six membership flags
    (one cache line).
  - `Alloc` clears the row field by field (29 stores), where the bare
    `pool_alloc` touches only its link word.
  - At 10⁶ rows both are dominated by cache misses on the random row.

## gprof flat profile, 10⁶ rows (all tests in one run)

| % time | function | calls |
|---:|---|---:|
| 31.7 | `Root_rb_item_Place` | 4 000 000 |
| 11.4 | `Root_ind_item_Find` | 3 000 000 |
|  8.3 | `Root_rb_item_Find` | 1 000 000 |
|  7.6 | `Root_bh_item_Downheap` | 3 914 725 |
|  7.1 | `frame_dummy` | 4 000 000 |
|  5.5 | `Root_ind_item_InsertMaybe` | 4 000 000 |
|  4.0 | `Root_bh_item_Upheap` | 7 944 484 |
|  4.0 | `Root_rb_item_RemoveFixup` | 2 594 695 |
|  3.3 | `Root_rb_item_TreeRemove` | 4 000 000 |
|  1.9 | `amcc_alloc` | 6 125 038 |

`frame_dummy` is a symbol gprof could not resolve: code it cannot name, most
likely an inlined helper. The allocator's own functions (`tlsf_fit`,
`pool_alloc`) are under 1%.

## Reading the numbers

- **The red-black tree's descent is the cost at scale.**
  - `Place` (the descent of an insert) takes a third of all samples, and
    `Find` descends the same way. Each level is a dependent load from a
    random row, so at 10⁶ rows a lookup costs about 20 cache misses: about
    850 ns for `Find` and 1.1 µs for `Insert`.
  - `Remove` is cheaper (176 ns) because it starts at the row and only walks
    to a neighbour.
  - `First` is a field read (0.8 ns): the tree keeps its head.
- **Constant-time operations.** The lists and `Tpool` cost one or two cache
  misses: 20–40 ns at 10⁶. The hash costs one bucket access plus the chain,
  about 100 ns at 10⁶.
- **The binary heap.** `Insert` is cheap: rows with random keys rarely move
  up. `RemoveFirst` walks down about log₂N levels, and every comparison
  dereferences a row pointer. `amc`'s `Bheap` stores pointers in the same
  way.
- **`XrefMaybe` is the sum of its five inserts**, about 1.4 µs at 10⁶.
  - Most of it is the tree insert.
  - The rest is two walks of the hash chain: `XrefMaybe` first checks the
    unique key with `Root_ind_item_Find` (the all-or-nothing pre-check of `docs/DIVERGENCE.md`
    §4.8), and `InsertMaybe` repeats the same duplicate walk. That is
    why `Root_ind_item_Find` has 3M calls for 1M lookups.
  - `Unxref` is the sum of five removes.

## Possible improvements seen (not made; the generator is unchanged)

- **The duplicate hash walk in `XrefMaybe`.** The pre-check `Find` and
  `InsertMaybe`'s own duplicate check walk the same chain. It costs one
  hash lookup per `XrefMaybe` (about 100 ns of 1.4 µs at 10⁶). A fix would
  have to keep the all-or-nothing guarantee `XrefMaybe` is proved to have.
- **Calls that are not inlined.** `InsertMaybe` calls `Reserve`, which calls
  `AbsReserve`, on every insert, even when there is room. This was under 1%
  of the profile.
- **`amcc_pool`'s size lookup.** Every `amcc_alloc` and `amcc_free` scans
  the pool table by size. It is cheap with three row sizes, and grows with
  the number of distinct row sizes (at most `AMCC_MAX_POOLS` = 32).
