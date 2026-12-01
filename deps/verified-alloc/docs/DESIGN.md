# Design

Phase 0 output. It fixes the C semantics, the memory representation, the
block layout, the parameters, the oracle boundary, the typed layer and the
C++ wrapper. Section 9 lists what the basis does that the port changes, and
section 10 the points that need the user's decision because they change a
law.

## 1. Layers and modules

```
Valloc.Contract     laws: Heap, Pool                        (Phase 1)
Valloc.Instances    the model is a Heap and a Pool          (Phase 1)
Valloc.Model.*      executable TLSF + pool, law proofs      (Phase 1)
Valloc.C.*          C syntax, semantics, alloc.h in Lean    (Phase 3)
Valloc.Refine.*     per-function refinement C → model       (Phase 3)
Valloc.Print        prints the Lean C as alloc.h's core     (Phase 3)
```

`Valloc.Contract` and `Valloc.Instances` import only core Lean (no Mathlib,
no `Std` beyond what core ships), so a user's build grows by seconds. No
Mathlib anywhere: the exchange doesn't use it and the proofs don't need it.

Repository layout:

```
alloc.h                    the C (one header, C11)
compat/tlsf/*.hpp          C++ wrapper with tlsf-allocator's API
Valloc/ ...                Lean
tests/                     unit, differential, stress, fault injection
tla/                       TLA+ model and TLC configs
bench/                     benchmark driver (sources from reference/, unchanged)
scripts/check.sh           incremental checker (METHODOLOGY §3)
docs/                      DESIGN, CONTRACT, TRUSTED, BENCH, fingerprints.txt
```

## 2. Parameters

Same constants as `tlsf.hpp` unless noted.

| Name | Value | Note |
| --- | --- | --- |
| `SL_INDEX_COUNT_LOG2` | 5 | 32 second-level lists per first level |
| `ALIGN_SIZE_LOG2` | 2 | kept for the mapping only (small classes are 4 bytes wide) |
| `FL_INDEX_MAX` | 30 | largest class `[2^30, 2^31)` |
| `FL_INDEX_SHIFT` | 7 | `SMALL_BLOCK_SIZE = 128` |
| `FL_INDEX_COUNT` | 24 | |
| `GRANULE` | 8 | **new:** every block size and header address is a multiple of 8 (§9.1) |
| `HDR` (`block_header_overhead`) | 16 | `prev_phys` + `size` |
| `BLOCK_MIN` | 16 | room for the two free-list links |
| `MAX_REGION` | 2^30 | **new:** largest region `add_region` accepts (§9.3); a 1 GiB region fits |
| `MAX_REQUEST` | 2^30 | **new:** `n + align` above this fails at once (§9.3) |

Target: LP64 only (`size_t`, pointers and `uintptr_t` are 64-bit).
`alloc.h` checks this with `_Static_assert`.

## 3. Block layout

As in `tlsf.hpp`:

```
offset  field          used block       free block
0       prev_phys      ptr or NULL      ptr or NULL
8       size | flags   payload bytes    payload bytes
16      next_free      user payload     ptr or NULL
24      prev_free      user payload     ptr or NULL
...
```

- `size` is the payload size, a multiple of 8, at least 16 (0 for the
  sentinel). Bit 0 is *free*, bit 1 is *prev free*.
- The payload starts at header + 16. The next physical header is at
  header + 16 + size.
- A region `[base, base + len)` is laid out as: padding to the next
  multiple of 8, the first block's header (`prev_phys = NULL`), its
  payload, a 16-byte sentinel (`size = 0`, used), and padding to the end
  (`len` rounded down to 8). A region is usable if that leaves a first
  block of at least `BLOCK_MIN`; a smaller region is recorded and stays
  empty.
- Regions are independent: no merging across regions, so no comparison
  of pointers into different objects (TLSF-2.4.6 merges adjacent areas;
  `tlsf.hpp` and Conte don't).

Control structure (`tlsf_t`, caller-owned, any storage):

```c
typedef struct tlsf {
    uint32_t fl_bitmap;
    uint32_t sl_bitmap[FL_INDEX_COUNT];
    unsigned char* heads[FL_INDEX_COUNT * SL_INDEX_COUNT];  /* class index fl*32+sl */
} tlsf_t;
```

Nothing in region memory points at `tlsf_t`, so the struct can be moved by
copying it (the C++ wrapper's move constructor relies on this, as the
basis does).

Pool chunk layout: `rows_per_chunk` rows of `row_size` bytes from the chunk's
first byte, then one 8-byte trailer word holding the next chunk in the
pool's chunk list (§9.5). A free row holds the free-list link in its first 8
bytes.

## 3a. The algorithm, exactly

The C and the model both follow this; the differential test compares
addresses, so any difference is a bug in one of them.

Notation: `fls(x)` = index of the highest set bit, `ffs(x)` = of the lowest;
`ci = fl*32 + sl` is the class index; `NONE = 768`.

- `adjust(n) = max(16, roundup(n, 8))`.
- `need(n, al) = adjust(n)` if `al ≤ 8`, else `adjust(n) + al + 24`.
- `insert_class(s)`: `s < 128` → `s / 4`; else `f = fls(s)`,
  `(f - 6)*32 + ((s >> (f - 5)) ^ 32)`.
- `search_class(s)`: `s ≥ 128` → `s += (1 << (fls(s) - 5)) - 1`; then
  `insert_class(s)`. A result `≥ 768` means "too big".
- `search(ci)`: `fl = ci/32`, `sl = ci%32`; `m = sl_bitmap[fl] & (~0 << sl)`;
  if `m = 0`: `f = fl_bitmap & (~0 << (fl+1))`, and if `f ≠ 0`,
  `fl = ffs(f)`, `m = sl_bitmap[fl]`. Result `fl*32 + ffs(m)` if `m ≠ 0`,
  else `NONE`. The block taken is the head of that class list.
- Free lists: insert at the head; remove by unlinking.
- **alloc(n, al)**: fail if `n = 0`, `al` not a power of two, or
  `n + al > 2^30`. `s = adjust(n)`, `t = need(n, al)`, `ci =
  search_class(t)`; fail if `ci ≥ 768` or `search(ci) = NONE`. Take the
  head `b` of the class found and unlink it.
  - If `al > 8`: `p = b + 16`, `gap = 32 + ((al - ((p + 32) & (al-1))) &
    (al-1))`. New header `r = b + gap` with size `size(b) - gap`; `b` keeps
    `gap - 16` bytes, stays free and goes back to its class list (head);
    continue with `r`.
  - Trailing trim: if `size(b) ≥ s + 32`, split at `s`; the remainder
    (`size(b) - s - 16`) is free and goes to the head of its class list.
  - Mark `b` used (and clear the next header's prev-free bit). Return
    `b + 16`.
  - If that failed and the heap has a region source: ask it for
    `min(2^30, max(grow_bytes, t + t/32 + 64))` bytes; if it gives memory,
    add the region and run the search once more.
- **free(p)**: `p = NULL` → nothing. `b = p - 16`, mark free (set the next
  header's prev-free bit). If `b`'s prev-free bit is set, unlink the
  previous block and absorb `b` into it. If the next block is not the
  sentinel and is free, unlink it and absorb it. Insert the result at the
  head of its class list.
- **add_region(mem, bytes)**: fail if `bytes > 2^30`. `pad = (8 - mem %
  8) % 8`. If `bytes ≥ pad + 48`: one free block at `mem + pad` of size
  `((bytes - pad) & ~7) - 32`, `prev_phys = NULL`, then the sentinel; insert
  the block. Else record the region with no block. Success.
- **Pool alloc**: pop the free list if non-empty; else the next fresh row
  of the current chunk; else get a chunk of `rows*row_size + 8` bytes at
  `row_align` from the source, link it through its trailer, and hand out
  row 0 (rows 1.. are fresh).
- **Pool free**: push on the free list.
- **Pool reserve(k)**: count the available rows up to `k`
  (`pool_avail_upto`, a loop bounded by `k`; there is no stored counter, so
  alloc and free touch nothing extra); while `avail < k` (as a counted loop of
  `ceil((k - avail)/rows)` chunks): get a chunk and push rows
  `rows-1, ..., 0` on the free list (so row 0 is handed out first). Stops
  at the first failure.
- **Pool destroy**: free every chunk to the source, newest first.

## 4. The C subset

`alloc.h` is written in this subset; the Lean semantics (§5) covers exactly
it.

- **Types:** `uint32_t`, `uint64_t` (`size_t`), `unsigned char*`, and
  pointers to `tlsf_t` / `pool_t`. No signed arithmetic. No floats.
- **Expressions:** constants, locals, parameters, `+ - * / %` (divisors
  are nonzero constants), `& | ^ ~`, `<< >>` with counts checked below the
  width, comparisons, `!`, `&&`, `||`, casts between the two integer widths
  (truncation explicit), the `?:` operator.
- **Pointers:** `p + e` where the result stays inside `p`'s region (or one
  past its end); `p == q`, `p != q`, `p == NULL`; `(uintptr_t)p & (a - 1)`
  for alignment tests only.
- **Memory:** two accessors, `ld64(p, off)` / `st64(p, off, v)` and
  `ldp`/`stp` for pointer-valued words, defined with `memcpy` of 8 bytes.
  `memcpy` makes the access defined whatever the storage's declared type
  (the user may pass a `char` array), and compiles to one load or store.
  Fields of `tlsf_t` and `pool_t` are accessed directly.
- **Bit scans:** `fls64(x)` and `ffs32(x)` as primitives with precondition
  `x != 0`, implemented with `__builtin_clzll` / `__builtin_ctz` and a
  portable fallback (the basis's binary search). The semantics treats them
  as primitives (one step), which is what "constant time" means here.
- **Statements:** local declaration with initializer, assignment, field and
  array-element store, `ld/st`, `if`/`else`, `for (i = 0; i < e; i++)`
  with `e` evaluated once and `i` not assigned in the body, calls, and a
  single `return` at the end (SESE, as in the basis). No `while`, no
  `goto`, no recursion, no address-of on locals (out-parameters become
  return values; the mapping returns the class index `fl*32 + sl`).
- **The only indirect call** is the region source (§6).

Hot-path functions (`tlsf_alloc`, `tlsf_free`, `pool_alloc`, `pool_free`)
have no loops at all. Loops appear in `tlsf_init` (clearing 24 + 768
entries), `pool_reserve` and `pool_destroy` (bounded by a count field).

## 5. The C semantics in Lean

A deep embedding with a total, executable interpreter.

- **Values:** `u32 n`, `u64 n` (with `n < 2^w`), `ptr r o` (region id,
  byte offset), `null`, `undef`.
- **Memory:** byte-addressed, word-granular. Each region `r` has a length
  and a map from 8-aligned offsets to values. `ld64`/`st64` at an offset
  that is unaligned or outside `[0, len)` is undefined behaviour. Bytes of a
  live block's payload that the allocator never reads or writes are framed
  out: no allocator function reads them, and a lemma says user writes there
  don't change any allocator result. A byte-level memory would need pointer
  fragments for no gain: every word the allocator touches is aligned and 8
  bytes wide.
- **Control state:** `tlsf_t` and `pool_t` are records of scalar fields and
  fixed-size arrays; an out-of-range index is undefined behaviour.
- **Outcome:** `exec : Fn → Args → State → Outcome`, where `Outcome` is
  `ok result state` or `ub`. Every undefined behaviour of the subset (bad
  shift count, unaligned or out-of-bounds access, pointer arithmetic
  leaving a region, `fls(0)`, using `undef`, wrong value kind) yields `ub`.
  Total by structural recursion (statements) and by the call graph being
  ordered (a function calls only earlier ones). Loops run their evaluated
  bound.
- **Addresses:** the oracle assigns each region an abstract base `Nat`
  (§6). `addr (ptr r o) = base r + o` maps C pointers to the laws' `Nat`
  byte addresses.
- **Refinement**, per function: if the C state represents a model state and
  the arguments represent the model arguments, then `exec` is `ok` (no
  undefined behaviour), the result represents the model's result, and the
  final state represents the model's final state. Plus one frame lemma per
  function: words outside the blocks it touches are unchanged. One
  induction principle per statement form and one for the `for` loop;
  mirrored code (merge with prev / next) gets one generic lemma
  (METHODOLOGY §2).
- **Sync with `alloc.h`:** the Lean C is the source of truth from Phase 3.
  `Valloc.Print` prints it in `alloc.h`'s style; the core section of
  `alloc.h` (between `/* BEGIN GENERATED */` and `/* END GENERATED */`) is
  that output, and `scripts/check.sh` fails if they differ. Phase 2 writes
  `alloc.h` by hand in that fixed style; Phase 3 makes the printer match it.

## 6. The oracle boundary

One TLSF heap serves the whole program; it takes as many regions as it
needs, and every pool takes its chunks from it (user decision, §10 D).

```c
typedef void* (*tlsf_source_fn)(void* ctx, size_t bytes);

void tlsf_init(tlsf_t* h, tlsf_source_fn src, void* ctx, size_t grow_bytes);
uint32_t tlsf_add_region(tlsf_t* h, void* mem, size_t bytes);  /* 1, or 0 if bytes > MAX_REGION */
```

- The heap keeps the region source `src` (may be `NULL`: never grow) and a
  growth size `grow_bytes` (default 1 GiB; `malloc`/`mmap` of that size only
  reserves address space, pages are touched as blocks are used).
- `tlsf_alloc` first tries the regions it has. If none fits and `src` is
  set, it calls `src` once for `max(grow_bytes, t + t/32 + 64)` bytes, `t = need n al` (capped at
  `MAX_REGION`), adds the region and tries once more. `NULL` from `src` is a
  failure value and `tlsf_alloc` returns `NULL`; never undefined behaviour.
- Regions can also be handed over directly with `tlsf_add_region` (e.g. a
  static buffer, as the reference tests do).
- In the semantics the call to `src` is the oracle: it returns `null`, or a
  fresh region id with a length of at least what was asked, a base aligned
  to 16 and disjoint from every region so far. This is the only assumption
  (`docs/TRUSTED.md`). Memory passed to `tlsf_add_region` carries the same
  promise as a stated precondition.
- In the laws, `Heap.alloc` is the step without growth (good fit over the
  current regions), and `Heap.allocGrow` is `tlsf_alloc`: it fails only if
  the source failed (or the request is over `MAX_REQUEST`).

## 7. The C API and typed layer

```c
void*  tlsf_alloc(tlsf_t* h, size_t n, size_t align);   /* NULL on failure */
void   tlsf_free(tlsf_t* h, void* p);                   /* NULL is a no-op */
size_t tlsf_block_size(const void* p);

typedef struct chunk_source {                            /* where a pool gets memory */
    void* (*alloc)(void* ctx, size_t bytes, size_t align);
    void  (*free)(void* ctx, void* p);
    void* ctx;
} chunk_source;
chunk_source tlsf_chunk_source(tlsf_t* h);               /* the heap as a source */

uint32_t pool_init(pool_t* p, chunk_source src, size_t row_size, size_t row_align,
                 size_t rows_per_chunk);
void*  pool_alloc(pool_t* p);                            /* NULL on failure */
void   pool_free(pool_t* p, void* row);
uint32_t pool_reserve(pool_t* p, size_t k);              /* 1, or 0 */
void   pool_destroy(pool_t* p);                          /* returns every chunk */
```

A pool doesn't care where its memory comes from: it calls its
`chunk_source`, which has the heap's shape (allocate with size and
alignment, free). In the program every pool's source is the one heap
(`tlsf_chunk_source(&heap)`). The C++ wrapper plugs any `BackingAllocator`
into the same interface (§8).

In the proof, the pool is proved against **any source that satisfies the
`Heap` laws**: its refinement cites the laws, never TLSF's code, so the
two proofs stay separate. Pools sharing the heap don't disturb each other:
a pool's operations only add or remove its own chunks, and the laws say an
allocation changes nothing else live.

Typed layer, outside the proof (covered by tests and sanitizers):

```c
#define tlsf_new(h, T)   ((T*)tlsf_alloc((h), sizeof(T), _Alignof(T)))
#define POOL_DEFINE(T)   /* T##_pool: init / alloc / free / reserve / destroy returning T* */
```

`tlsf_new` takes the heap as its first argument (the brief wrote
`tlsf_new(T)`; a heap is needed). `POOL_DEFINE(T)` sets `row_size =
roundup(max(8, sizeof(T)), _Alignof(T))` and `row_align = max(8,
_Alignof(T))`, as `pool.hpp` does.

## 8. The C++ wrapper

`compat/tlsf/{tlsf,pool,stl,allocator,debug}.hpp`: same names, namespace,
signatures and exceptions as `reference/tlsf-allocator/include/tlsf/`, so the
reference tests and benchmarks build unchanged with `-I compat` instead of
`-I reference/tlsf-allocator/include`.

- `tlsf::Allocator(void* pool, size_t size)`: holds an `alignas(64)`
  `tlsf_t`, calls `tlsf_init` (no source: the basis never grows) and
  `tlsf_add_region`; throws
  `std::invalid_argument` for a null or too-small pool. `allocate` throws
  `std::bad_alloc` on `NULL`. Statistics (`AllocatorStats`, `TLSF_NO_STATS`)
  live in the wrapper and record the block size (`tlsf_block_size`) on both
  allocate and free, so `current_usage` returns to 0. Move copies the
  `tlsf_t`.
- `tlsf::Pool<T, PoolSize, BackingAllocator>`: wraps a `pool_t` whose
  `chunk_source` calls `BackingAllocator::allocate`/`deallocate`, one chunk
  of `PoolSize` rows at a time, so the reference tests' backing-call counts
  still hold. The destructor calls `pool_destroy`. With the default
  `SystemAllocator` it behaves as the basis does (`aligned_alloc`);
  `SharedAllocator` gives a pool on the shared TLSF heap.
- `stl.hpp`: `GlobalAllocator`, `StdAllocator`, `SharedAllocator`,
  `Deleter`, `make_unique`, container aliases, written over the wrapper's
  `Allocator`.
- Benchmarks build the same sources twice (original headers vs `compat/`)
  plus their built-in `malloc` baselines.

## 9. Where the port differs from the basis (decided, recorded)

1. **Granule 8.** `tlsf.hpp` rounds sizes to the requested alignment, so
   `allocate(20, 4)` leaves the next header 4-aligned and its pointer
   fields misaligned (undefined behaviour). The port rounds every size to
   8 (minimum 16). The size-class mapping and constants are unchanged.
2. **Alignment above 8 is honoured.** `tlsf.hpp` only rounds the size; the
   pointer is header + 16, so `allocate(128, 16)` or `Pool<Aligned64>` over
   the heap are aligned only by luck. The port uses Conte's scheme: for
   `al > 8` it searches for `size + al + 24`, places the payload at the
   first `al`-aligned address at least 32 bytes into the block, and returns
   the leading gap as a free block. `al ≤ 8` takes the basis's path
   unchanged, so the common case costs nothing. Non-power-of-two alignment
   fails.
3. **Size limits.** With `FL_INDEX_MAX = 30` the largest class holds blocks
   below 2^30. `tlsf.hpp` computes a class past `FL_INDEX_COUNT` for a pool
   of 1 GiB + 32 bytes or more and writes outside `blocks[]`; `n + al - 1` can
   overflow; `tlsf_fls` truncates `size_t` to 32 bits. The port rejects a
   region over `MAX_REGION` and a request with `n + al > MAX_REQUEST`
   before any arithmetic.
4. **Several regions** (`tlsf_add_region`), as KICKOFF asks; the basis has
   one pool.
5. **Pool chunk link at the end.** `pool.hpp` puts its chunk link before the
   first row, so rows sit at `8 mod row_size` from the chunk start
   (`Large4K`: offset 8). The law `rows_in_chunks` wants rows at multiples
   of `rowSize` from the chunk's address, so the link moves to a trailer.
   Same rows per chunk, same order of hand-out (free list first, then
   fresh rows).
6. **Pool chunks are a fixed `rows_per_chunk`,** as in `pool.hpp`. The
   contract's comment says the pool doubles; the comment will say fixed.
7. **Model representation.** The model keeps, per region, the physical
   block list (address, size, free) and, per class, the free list as a
   `List` of addresses, LIFO as in the basis. Flags, `prev_phys` and the
   free-list links are not stored; the C's representation relation derives
   them. The model makes the same choices as the C, so it returns the same
   addresses, which the differential test compares. Finding a block by
   address and unlinking from a class list are list operations in the model
   and O(1) in the C (the links); bitmap search and the mapping are
   loop-free in both.
8. **Sentinel flags kept exact.** `tlsf.hpp` skips the *prev free* bit on
   the sentinel (`if (!block_is_last(n))`). The port sets it there too, so
   "bit 1 says the previous block is free" holds for every header, which
   the representation relation needs. No observable difference.
9. **Status results are `uint32_t`** (1 success, 0 failure), not `int`, so
   the subset has no signed type.

## 10. Law decisions (user, 2026-10-24)

All recorded in `docs/CONTRACT.md` with reasons.

**A. Alignment.** `al` must be a power of two in `alloc_some`, `alloc_none`
and `wf_alloc`.

**B. Size limit.** `addRegion_view` and `wf_addRegion` require
`r.size ≤ maxRegion` (2^30), the most one class list can hold with the
basis's `FL_INDEX_MAX = 30`. `alloc_none` needs no size hypothesis:
the C rejects `n + al > 2^30` up front, and then `slack n al` exceeds every
region, so no free extent reaches it.

**C. `slack_le`.** A failed request of `n` can leave a free extent of about
`n + n/32 + 62` bytes (rounding to 8 and to the minimum block, the class
rounding, the free block's own header, the next header, region padding);
the alignment path adds `al + 24`. The old bound `n + n/2^SL + al +
2·overhead` misses `al = 1` and `al = 16`. New bound:
`slack n al ≤ n + n / 2^slBits + 2 * al + 5 * overhead` (80 bytes), with
`slack` defined exactly; Phase 1 proves it.

**D. One heap, many pools.** One TLSF heap for the program, grown by regions
from the system allocator as needed; all pools take chunks from it through
a source interface shaped like the heap's API (§6, §7). Pool operations
take the heap and return it: `alloc : P → H → Option (Nat × P × H)`,
`free : P → Nat → P`, `reserve`, `destroy : P → H → H`. A pool's `alloc`
leaves the heap alone or performs exactly one `Heap.alloc` of a chunk;
`chunks_live` holds for the heap the pool's operations ran on, so a pool's
chunks stay live while other pools use the same heap. The pool's laws hold
for any `[Heap H]`. Growth: a new law `alloc_addRegion` says a request
succeeds after adding a fresh region of at least `growSize n al` bytes; the
pool's `alloc_none` then means "the region source failed".

**E. Reservation.** `avail : P → Nat` (free rows plus unused rows of the
current chunk):
- `0 < avail p →` `alloc` succeeds and leaves the heap alone;
- `alloc` lowers `avail` by one, `free` raises it by one;
- `reserve p h k = some (p', h') → k ≤ avail p'`, and `none` only when the
  heap couldn't supply a chunk.

"After `reserve k`, the next `k` allocations succeed and touch no heap" is
a theorem (frees in between allowed). Nothing for the heap itself.

**F. Units.** Addresses are bytes; `Blk.addr` is the region's abstract base
plus a byte offset. No word addresses anywhere.

**F. Growth in the laws** (2026-10-24). `Heap.grow` is `tlsf_alloc`: fit,
then one region from the source, then fit again. Pools take chunks with it,
so the pool laws describe a heap that grows. A region the source gave that
still does not fit the request stays in the heap, as in the C.

## 11. Intended use

- One heap per thread (or a lock around a shared one); pools on that heap.
- Call `pool_reserve` before a latency-critical section, so allocation in
  it never reaches the heap or the region source.
- Pre-fault regions in the region source if first-touch page faults
  matter (e.g. `mmap` with `MAP_POPULATE`); `alloc.h` doesn't touch pages
  beyond the headers it writes.
- Memory is kept at its high-water mark: pools keep chunks until
  `pool_destroy`; the heap never returns regions.

## 12. To do

- **Statistics for health monitoring** (user request, not urgent):
  read-only `tlsf_stats(h, &s)` (regions and bytes, bytes in use and free,
  blocks, largest free block, times grown) and `pool_stats(p, &s)` (chunks,
  rows in use and free, high-water mark), cheap enough to poll from a
  process health page. They read state only, so the laws are unaffected.
