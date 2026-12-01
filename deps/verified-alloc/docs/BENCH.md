# Benchmarks

`alloc.h` against the original C++ library (`reference/tlsf-allocator`) and
the system `malloc`, on heap and pool workloads.

## Setup

- Machine: `mini`, Mac mini, Apple M5 Pro, 24 GB, macOS (Darwin 27.0.0).
- Compiler: Apple clang 17.0.0 (clang-1700.6.4.2), C++17.
- Flags: CMake `Release`, i.e. `-O3 -DNDEBUG`, plus `-Wall -Wextra`.
- Build: `cmake -S . -B build-rel -DCMAKE_BUILD_TYPE=Release && cmake --build build-rel`.
- Run: `build-rel/bench_alloc_compat 31` and `build-rel/bench_alloc_orig 31`
  (31 repetitions). An optional second argument runs only the workloads
  whose name contains it.

## Method

`bench/bench_alloc.cpp` is built twice: `bench_alloc_orig` against the original
headers, and `bench_alloc_compat` against `compat/` (alloc.h through the C++
wrapper). The compat build also calls alloc.h's C API directly. Both builds run
`malloc`/`free` on the same traces. Workload shapes come from the reference
benchmarks (`benchmark.cpp`, `benchmark_comprehensive.cpp`,
`benchmark_latency.cpp`, `benchmark_pool.cpp`).

Implementations (columns):

- `malloc`: system malloc/free (`posix_memalign` for alignment 64).
- `orig`: `tlsf::Allocator` / `tlsf::Pool` from the original library.
- `wrapper`: the same classes from `compat/` over alloc.h.
- `C`: alloc.h's C API (`tlsf_alloc`/`tlsf_free`, `pool_alloc`/`pool_free`).
  For the pool, `C` takes chunks from a TLSF heap and `C-sys` takes them from
  `aligned_alloc`, which is what `tlsf::Pool` uses by default.

Each run uses one 512 MiB pre-touched arena for every TLSF heap. Pools hold
64-byte objects in chunks of 1024 rows. Traces (sizes and which block to free)
are generated before timing, so they are the same for every implementation and
no RNG runs in the timed loop. Every allocation is written to, so
`malloc`/`free` pairs can't be optimised away. The C control structures live on
the heap and their address escapes, as in a real program.

In each repetition every implementation runs one untimed warm-up pass, one
timed pass (ns/op = elapsed / (allocs + frees)) and one pass that times each
operation on its own. Implementations take turns within a repetition. The
whole binary was run twice, 31 repetitions each time.

Workloads: "fixed" and "mixed" allocate N blocks, then free them in order.
"rand" is 1M random alloc/free steps with a cap on live blocks, then frees the
rest. "al64" asks for alignment 64.

## Results: ns per operation

Median of 31 repetitions, run 1 / run 2, with run 1's (min-max) below. Lower
is better.

| workload | malloc | orig | wrapper | C | C-sys |
| --- | --- | --- | --- | --- | --- |
| heap fixed 64B x100k | 4.04 / 4.90 (3.94-8.12) | 4.75 / 4.56 (4.39-5.53) | 4.65 / 4.69 (4.48-7.67) | 4.26 / 4.43 (3.91-5.33) | |
| heap fixed 1KB x50k | 15.20 / 15.68 (14.96-23.16) | 5.57 / 5.52 (5.09-6.06) | 5.17 / 5.22 (4.92-6.57) | 4.61 / 4.62 (4.36-5.50) | |
| heap fixed 16KB x10k | 16.07 / 16.13 (15.77-16.98) | 9.87 / 9.98 (9.08-46.87) | 10.55 / 10.47 (9.74-11.14) | 10.08 / 10.11 (8.92-10.23) | |
| heap mixed 16B-8KB x50k | 14.62 / 15.31 (14.41-17.18) | 8.78 / 9.68 (8.16-10.79) | 8.25 / 8.12 (7.74-9.21) | 6.63 / 6.76 (6.46-8.16) | |
| heap rand 64B-1KB, live<=500 | 11.84 / 12.04 (11.79-12.36) | 13.15 / 13.16 (13.05-13.37) | 13.80 / 13.82 (13.75-13.97) | 13.42 / 13.36 (13.40-13.52) | |
| heap rand 64B-2KB, live<=10k | 12.51 / 12.69 (12.45-12.62) | 13.75 / 13.74 (13.63-13.84) | 14.27 / 14.29 (14.24-14.43) | 13.91 / 13.88 (13.86-14.05) | |
| heap rand 16B-16KB al64, live<=2k | 15.72 / 15.91 (15.59-15.79) | 15.04 / 15.07 (14.94-15.30) * | 16.89 / 16.86 (16.81-16.94) | 16.54 / 16.50 (16.45-16.60) | |
| pool 64B x100k | 4.05 / 4.15 (3.92-4.25) | 1.49 / 1.50 (1.45-1.65) | 1.86 / 1.96 (1.86-1.98) | 1.83 / 1.75 (1.61-1.90) | 1.80 / 1.79 (1.77-2.07) |
| pool rand 64B, live<=1000 | 6.77 / 6.88 (6.63-7.06) | 2.86 / 2.85 (2.84-2.90) | 2.68 / 2.67 (2.65-2.79) | 2.88 / 2.88 (2.86-2.95) | 2.87 / 2.87 (2.82-2.95) |

\* The original library does not honour alignment above 8: it rounds the size
but returns header + 16. In a check of 1000 allocations at alignment 64, 750
were misaligned. alloc.h misaligned none (DESIGN 9.2). So this row compares
different work.

## Results: per-operation tail latency (ns)

p99.99 / median per-pass maximum / overall maximum, the worst of the two runs.
Each value includes one clock read. The macOS clock ticks every 41.7 ns, so
p50 to p99.9 are 0 or 42 ns for every allocator except malloc, and are not
shown.

| workload | malloc | orig | wrapper | C |
| --- | --- | --- | --- | --- |
| heap fixed 64B x100k | 250 / 3667 / 23625 | 83 / 542 / 19708 | 84 / 8292 / 21084 | 84 / 334 / 24458 |
| heap fixed 1KB x50k | 667 / 19625 / 1499667 | 83 / 125 / 22583 | 125 / 167 / 23792 | 125 / 166 / 20416 |
| heap fixed 16KB x10k | 8708 / 12000 / 11804375 | 1667 / 84 / 18917 | 166 / 125 / 3625 | 2375 / 125 / 14667 |
| heap mixed 16B-8KB x50k | 4083 / 31333 / 61541 | 84 / 166 / 22791 | 125 / 167 / 20166 | 125 / 167 / 19500 |
| heap rand 64B-1KB | 208 / 20791 / 25750 | 125 / 19125 / 24917 | 84 / 19666 / 25250 | 84 / 20625 / 33583 |
| heap rand 64B-2KB | 541 / 20166 / 35917 | 84 / 20250 / 25250 | 84 / 20500 / 30833 | 125 / 20542 / 28458 |
| pool 64B x100k | 167 / 3208 / 20542 | 83 / 334 / 19875 | 83 / 125 / 19458 | 83 / 292 / 19166 |
| pool rand 64B | 84 / 18167 / 27125 | 83 / 17708 / 26042 | 83 / 17792 / 22958 | 83 / 17500 / 24959 |

The ~20 us per-pass maximum in the 1M-step "rand" traces is the same for every
allocator, including both TLSFs and the pools. It is the OS (an interrupt or a
preemption somewhere in a ~15 ms pass), not the allocator.

## Cross-check with the reference benchmarks

The unchanged reference benchmarks (`benchmark_comprehensive`, `benchmark_pool`,
`benchmark_latency`, `_orig` vs `_compat`, 3 runs each) agree. For example,
comprehensive mixed 16B-8KB took 0.73-0.83 ms (compat) vs 0.79-0.81 ms (orig),
and interleaved 2.19 vs 2.15 ms. In the pool benchmark, 64B x100K took
0.20-0.21 vs 0.22 ms, and 64B interleaved 1M took 6.61-6.65 vs 6.45 ms.

## Findings

1. **Heap, alloc.h vs the original:** within a few percent everywhere.
   - Batch workloads: the C API is the fastest TLSF (mixed 6.6 vs 8.8 ns/op),
     and the wrapper is level with the original.
   - Random traces: the C API is 1-2% slower than the original and the wrapper
     4-5% slower (0.2-0.6 ns/op).
   - The wrapper's extra cost over the C API is its statistics, which read the
     block size back with `tlsf_block_size` on alloc and on free, and its
     throw check.
   - gprof (below) shows the same algorithmic work, so the remaining gap is
     argument checks and code generation.
2. **Heap vs malloc:** TLSF is 2-3x faster on batch 1KB/16KB/mixed. It has a
   far smaller tail: malloc's worst single operation is 1.5 ms on 1KB batches
   and 4-12 ms on 16KB batches, while TLSF's stays at the OS-noise level of
   ~20 us. macOS malloc is about 10% faster than both TLSFs on the small random
   traces.
3. **Pool:** alloc.h's pool is 2.3-2.5x faster than malloc. On random
   alloc/free it is level with the original (2.67-2.88 vs 2.86 ns/op). On the
   alloc-all/free-all batch it is **about 20% slower** (1.8-1.9 vs 1.5 ns/op).
   The backing makes no difference (C over a heap 1.75-1.83, C over
   `aligned_alloc` 1.80).
4. **Cause of the pool gap: the `avail` counter.** `pool_alloc` and
   `pool_free` keep `p->avail` (rows available without the source), which the
   reservation law needs (DESIGN 10.E). That is one load, add and store on
   `p->avail` per operation, in a loop the counter itself makes carry a
   dependency through memory.
   - Evidence: an experiment on a scratch copy of alloc.h with only the two
     `p->avail` updates in `pool_alloc`'s free-list branch and `pool_free`
     removed. The wrapper pool dropped from 1.86-1.96 to 1.51-1.52 ns/op, the
     original's speed.
   - Ruled out on the way, each measured on the wrapper: forcing
     `Pool::allocate` inline (`always_inline`) gave 1.89-1.94, and moving its
     throw to a cold function gave 1.86-1.87. Inlining and call overhead are
     not the cause.
   - On x86 (server, gcc 13 and clang 19, `-O3`) the gap does not show (pool
     batch: compat 2.85 vs orig 2.79 ns/op with gcc; 1.61 vs 1.87 with clang).
     It is specific to Apple M-series.
5. **A benchmark pitfall, fixed:** while alloc.h's C structures were locals
   whose address never escaped, clang kept their fields in registers across the
   loop. That made the C pool look 30% faster than the original (1.02 ns/op).
   The bench now heap-allocates them and publishes the address.

## gprof

gprof does not exist on macOS (Apple clang's `-pg` writes no `gmon.out`), so
the profiles were taken on `server` (Linux, AMD Ryzen AI 9 HX 370, gcc 13.3).
Build: `g++ -std=c++17 -O2 -pg -fno-inline -fno-ipa-icf -no-pie`. Run:
`bench_alloc 5 "<workload>"`, then `gprof -b -p`.

- **Call counts** (exact) per implementation on "heap rand 64B-1KB". The compat
  binary runs the wrapper and the C API, so its counts are halved here.

  | operation | original | alloc.h |
  | --- | --- | --- |
  | free-list inserts | `insert_free_block` 12,277,100 | `tlsf_link` 12,277,100 |
  | free-list unlinks | `remove_free_block` 12,277,095 | `tlsf_unlink` 12,277,095 |
  | merges | `block_remove` 4,776,600 | `tlsf_absorb` / `tlsf_remove` 4,776,600 |
  | trailing trims | `block_trim_free` 7,500,495 | `tlsf_trim_trailing` 7,500,495 |

  The two implementations do the same algorithmic work per operation.
- **Self time** for these 1-3 ns functions is below gprof's resolution
  (10 ms samples, plus `mcount` in every call), and some rows were misattributed
  (impossible call counts on non-allocator functions). gprof could rule out an
  algorithmic difference but not locate a sub-nanosecond one. The `avail`
  finding comes from the A/B experiment above.

## Fix applied (user decision, 2026-10-24)

The stored `avail` field is gone. `avail` is a model value
(`length free_list + (rows - next)`); in the C, `pool_reserve(k)` counts with
`pool_avail_upto(p, k)`, a loop bounded by `k` (cost O(k), outside the hot
path), and `pool_avail(p)` counts it all for tests. Law E is unchanged.

Pool rows after the change (mini, same build and method, median ns/op):

| workload | original C++ | alloc.h via wrapper | alloc.h C API |
|---|---|---|---|
| pool 64B batch | 1.51 | 1.50 | 1.43 |
| pool 64B random | 2.86 | 2.73 | 2.90 |

## Other machines (same benchmark, Release, median ns/op / worst single op)

**Laptop: Apple M5 (MacBook), Apple clang, `-O3`.**

| workload | malloc | alloc.h |
|---|---|---|
| heap 64 B | 5.7 / 12 µs | 4.8 / 10 µs |
| heap 1 KB | 18.0 / 1.6 ms | 5.1 / 12 µs |
| heap 16 KB | 14.4 / 6.0 ms | 11.3 / 6 µs |
| heap mixed 16 B-8 KB | 19.3 / 51 µs | 7.4 / 11 µs |
| heap random 64 B-1 KB | 14.6 / 30 µs | 15.1 / 17 µs |
| heap random 64 B-2 KB | 15.3 / 32 µs | 15.8 / 26 µs |
| heap random, align 64 | 19.4 / 45 µs | 18.9 / 11 µs |
| pool 64 B batch | 5.5 / 10 µs | 1.6 / 10 µs |
| pool 64 B random | 9.3 / 29 µs | 3.3 / 20 µs |

**Server: AMD Ryzen AI 9 HX 370, Linux, gcc 13, `-O3`, glibc malloc.**

| workload | malloc | original C++ | alloc.h |
|---|---|---|---|
| heap 64 B | 9.8 / 24 µs | 7.7 / 45 µs | 6.7 / 27 µs |
| heap 1 KB | 8.1 / 16 µs | 6.2 / 5 µs | 7.3 / 29 µs |
| heap 16 KB | 346 / 1.2 ms | 8.4 / 4 µs | 7.0 / 25 µs |
| heap mixed 16 B-8 KB | 277 / 5.0 ms | 48 / 22 µs | 18.5 / 6 µs |
| heap random 64 B-1 KB | 8.6 / 21 µs | 17.6 / 37 µs | 24.5 / 24 µs |
| heap random 64 B-2 KB | 31.3 / 203 µs | 27.6 / 22 µs | 26.8 / 36 µs |
| heap random, align 64 | 74 / 170 µs | 41 / 29 µs | 34 / 33 µs |
| pool 64 B batch | 11.0 / 134 µs | 2.7 / 24 µs | 2.8 / 45 µs |
| pool 64 B random | 8.9 / 24 µs | 4.8 / 33 µs | 3.3 / 19 µs |

Worst single operations of tens of µs are OS preemption (every allocator
shows them); malloc's ms-scale ones are its own (trimming, mmap). glibc's
malloc releases and refaults large blocks, hence 300+ ns at 16 KB and in
the mixed workload. On the random 64 B-1 KB workload glibc's thread cache
wins (8.6 vs 24.5 ns); the TLSFs pay for the class search and merging.
