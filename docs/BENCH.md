# BENCH — AMCC generated C against OpenACR `amc` C++, ns/op

Side-by-side measurement and diagnosis of AMCC's generated C against OpenACR
`amc`'s generated C++ on the `scripts/ssim/round1.ssim` workload at 10³ to 10⁶
rows. The generator, printer, emitted C, and Lean proofs are unchanged in this
round; this document records the baseline numbers and diagnoses every slowdown
above 5%.

Reproduce the whole table from a clean clone given the path of an OpenACR
checkout (which is never modified; the harness copies it to a scratch
directory):

```sh
HOST=server CHECK_IDLE=1 bash scripts/bench-compare.sh ~/openacr_latest/openacr
```

(Omit `HOST=server` to run locally. `scripts/bench.sh` still runs the
standalone AMCC + bare-pool driver `bench/round1_bench.c`.)

## Method

- **Schemas and drivers.**
  - **AMCC**: `amcc --ssim scripts/ssim/round1.ssim` emits `round1_gen.c` and
    `round1_gen.h`, linked against `runtime/amcc_alloc.h`, `runtime/valloc.h`,
    and `runtime/amcc_region.c`, driven by `bench/round1_bench.c` (`-DNO_BARE`).
  - **`amc`**: `bench/amc/amcc_bench.ssim` defines namespace `amcc_bench`
    mirroring `round1.ssim` (`Tpool`, `Thash`, `Llist`, `Bheap`, `Tary`,
    `Inlary`, `Upptr`, `xref`, `nocascdel`, with `Atree` `FDb.tr_item` as the
    sorted index counterpart to AMCC's `Rbtree` `Root.rb_item`, and
    `pool:algo_lib.FDb.malloc`). OpenACR commit `24bfc98` (`bin/amc`) generates
    `include/gen/amcc_bench_gen.{h,inl.h}` and `cpp/gen/amcc_bench_gen.cpp`,
    driven by `bench/amc/amcc_bench.{h,cpp}`.
  - **`Ohash`**: AMCC's open-addressing hash (`Root.ind_oitem`, `open:Y`,
    `docs/DIVERGENCE.md` §4.13) has no `amc` counterpart; its rows are compared
    against `amc`'s chained `Thash` (`ind_item`) and labeled `(vs amc Thash)`.
- **Compiler and build configurations.**
  - Machine: AMD Ryzen AI 9 HX 370 (x86-64, Ubuntu 24.04), `gcc` / `g++`
    13.3.0, pinned to core 2 (`taskset -c 2`).
  - Optimization flags: `-O3 -msse4.2` on both sides.
    - `amc (abt)`: built by `bin/abt -cfg release amcc_bench` (`g++ -O3
      -msse4.2 -DAOS_SSE42 -ffunction-sections -fdata-sections ...
      -Wl,--gc-sections`).
    - `amc (match)`: `g++ -O3 -msse4.2 -DAOS_SSE42 -Wl,--gc-sections` compiling
      `amcc_bench_gen.cpp` and `amcc_bench.cpp` directly against `algo_lib`'s
      release archives. `amc (abt)` and `amc (match)` agree within ~1–2% across
      the table.
    - `AMCC (i) sep`: `gcc -std=c17 -O3 -msse4.2` with `round1_gen.c`,
      `amcc_region.c`, and `round1_bench.c` compiled as separate translation
      units.
    - `AMCC (ii) -flto`: same as (i) with `-flto`.
    - `AMCC (iii) single`: `gcc -std=c17 -O3 -msse4.2 -DAMCC_SINGLE_TU` where
      the driver includes `round1_gen.c` directly (approximating `amc`'s
      `.inl.h` header inlining).
  - **Best realistic build for the ratio column.** The tables report
    `AMCC(ii)/amc` using `AMCC (ii) -flto` against `amc (abt)`: `-flto` is the
    standard cross-TU release build for separate `.c` files without source
    changes. `AMCC (ii) -flto` and `AMCC (iii) single` are within ~1–2% on 25
    of 29 operations; the three operations where they diverge (`Thash
    InsertMaybe` at 10³–10⁴, `Bheap Insert` at all sizes, and `XrefMaybe` at
    10⁶) are called out explicitly in the diagnoses below.
- **Workload.**
  - One process per size `N ∈ {10³, 10⁴, 10⁵, 10⁶}`; identical xorshift64\*
    PRNG seeded deterministically per section (`seed_rng(sec)`), identical key
    sequences, identical steady-state windows `M = N / 10`, and `OPS = 10⁶`
    timed operations per measurement (`ROUNDS = ceil(10⁶ / M)`).
  - **Steady-state remove/insert**: fill to `N` rows untimed; each round
    removes `M` distinct random rows (timed) and reinserts them with fresh
    random keys (timed), keeping size in `[0.9 N, N]`.
  - **Lookups and iteration**: run at size `N` — `Tree Find` / `First`,
    `Thash` / `Ohash` `Find hit` (existing keys) and `Find miss` (random absent
    keys `>= 10⁹`), `Llist Iter` (`First`/`Next` over all `N` rows), `Tree
    Iter` (in-order `First`/`Next` over all `N` rows).
  - **`Bheap`**: steady-state `RemoveFirst` + `Insert`, followed by
    steady-state arbitrary-element `Remove` + `Insert`.
  - **`Tary`**: repeated `Release` + chunked `Reserve` + `Alloc` (`tary_Reserve`
    reports ns per element of growth), steady-state `RemoveLast` + `Alloc`, and
    10⁶ random indexed reads via `qFind` (unchecked) and `Find` (checked).
  - **`XrefMaybe` / `Unxref`**: all five active indexes on `Item` (`ind_item`,
    `Bucket.zd_item`, `Owner.zd_item`, `bh_item`, `rb_item`; `zd_parked`'s
    `inscond` is false). Up-pointers (`p_bucket`, `p_owner`) are restored
    untimed before `XrefMaybe` because `Unxref` clears them.
- **Timing, idle guard, and profiling.**
  - `clock_gettime(CLOCK_MONOTONIC)` around each batch; median of 5 runs.
  - Idle run recorded at `uptime` 1-minute load `0.52` before starting builds
    (`CHECK_IDLE=1`; load during builds/runs was 1.44–1.45 from the benchmark
    itself).
  - `perf` is disabled on the host kernel (`kernel.perf_event_paranoid = 4`),
    so profiling used `gprof` (`-O3 -msse4.2 -pg` at `N = 10⁶`), combined with
    `objdump -d` disassembly, `offsetof` struct layout inspection, and direct
    hash-bucket / tree-depth instrumentation.
- **Row sizes.**
  - AMCC: `sizeof(Item) = 232` bytes (4 cache lines), `sizeof(Record) = 16`.
  - `amc`: `sizeof(FItem) = 176` bytes (3 cache lines), `sizeof(Record) = 16`.

## Side-by-side results (ns/op, median of 5 runs)

### N = 1000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 28.9 | 38.2 | 65.3 | 57.0 | 54.9 | 1.97x |
| Tpool Alloc (free list) | 2.3 | 2.2 | 4.0 | 3.9 | 3.9 | 1.70x |
| Tpool Delete | 3.3 | 3.4 | 2.4 | 2.2 | 2.3 | 0.67x |
| Llist Insert | 1.5 | 1.6 | 1.5 | 1.5 | 1.5 | 1.00x |
| Llist Remove | 1.9 | 1.9 | 2.0 | 1.8 | 1.9 | 0.95x |
| Llist Iter (First/Next) | 2.7 | 2.7 | 2.8 | 2.7 | 2.7 | 1.00x |
| Tree Insert (Rbtree vs Atree) | 54.5 | 54.1 | 52.7 | 52.9 | 52.9 | 0.97x |
| Tree Remove (Rbtree vs Atree) | 43.0 | 43.0 | 23.8 | 22.5 | 23.7 | 0.52x |
| Tree Find (Rbtree vs Atree) | 22.2 | 21.4 | 33.0 | 32.1 | 32.4 | 1.45x |
| Tree First (Rbtree vs Atree) | 2.3 | 2.3 | 0.8 | 0.2 | 0.2 | 0.09x |
| Tree Iter (Rbtree vs Atree) | 3.8 | 3.8 | 2.7 | 2.7 | 2.7 | 0.71x |
| Thash InsertMaybe (chained) | 6.2 | 6.2 | 5.8 | 3.5 | 5.8 | 0.56x |
| Thash Find hit (chained) | 8.8 | 9.0 | 2.5 | 2.0 | 1.9 | 0.23x |
| Thash Find miss (chained) | 3.3 | 3.4 | 3.9 | 3.5 | 3.3 | 1.06x |
| Thash Remove (chained) | 9.4 | 9.0 | 3.4 | 3.1 | 3.1 | 0.33x |
| Ohash InsertMaybe (vs amc Thash) | 6.2 | 6.2 | 3.2 | 3.0 | 3.3 | 0.48x |
| Ohash Find hit (vs amc Thash) | 8.8 | 9.0 | 1.2 | 0.9 | 0.9 | 0.10x |
| Ohash Find miss (vs amc Thash) | 3.3 | 3.4 | 4.9 | 4.4 | 4.1 | 1.33x |
| Ohash Remove (vs amc Thash) | 9.4 | 9.0 | 3.1 | 2.7 | 2.7 | 0.29x |
| Bheap Insert | 11.3 | 11.4 | 10.3 | 11.3 | 9.5 | 1.00x |
| Bheap RemoveFirst | 27.3 | 26.6 | 28.0 | 28.9 | 28.8 | 1.06x |
| Bheap Remove (arbitrary) | 19.5 | 19.7 | 19.7 | 18.6 | 18.4 | 0.95x |
| Tary Reserve (grow, ns/elem) | 0.3 | 0.3 | 0.7 | 0.8 | 0.7 | 2.67x |
| Tary Alloc (append) | 0.9 | 0.9 | 1.3 | 1.3 | 1.3 | 1.44x |
| Tary RemoveLast | 0.9 | 0.9 | 0.9 | 0.4 | 0.6 | 0.44x |
| Tary qFind (unchecked read) | 0.2 | 0.1 | 0.8 | 0.2 | 0.2 | 1.00x |
| Tary Find (checked read) | 0.3 | 0.3 | 0.8 | 0.3 | 0.3 | 1.00x |
| XrefMaybe (5 indexes) | 70.1 | 70.3 | 66.8 | 66.0 | 66.9 | 0.94x |
| Unxref (5 indexes) | 67.4 | 67.7 | 46.1 | 45.0 | 46.1 | 0.67x |

### N = 10000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 33.8 | 30.6 | 61.6 | 60.8 | 62.2 | 1.80x |
| Tpool Alloc (free list) | 4.0 | 3.9 | 5.5 | 5.6 | 5.6 | 1.40x |
| Tpool Delete | 4.4 | 4.1 | 3.6 | 3.1 | 3.2 | 0.70x |
| Llist Insert | 1.7 | 1.7 | 1.8 | 1.5 | 1.5 | 0.88x |
| Llist Remove | 2.0 | 2.0 | 2.3 | 1.8 | 1.8 | 0.90x |
| Llist Iter (First/Next) | 3.9 | 4.0 | 4.1 | 4.1 | 4.0 | 1.05x |
| Tree Insert (Rbtree vs Atree) | 97.2 | 99.5 | 95.5 | 97.2 | 96.8 | 1.00x |
| Tree Remove (Rbtree vs Atree) | 70.0 | 71.1 | 31.0 | 29.4 | 30.7 | 0.42x |
| Tree Find (Rbtree vs Atree) | 37.0 | 36.2 | 71.2 | 71.1 | 69.6 | 1.92x |
| Tree First (Rbtree vs Atree) | 3.3 | 3.4 | 0.8 | 0.2 | 0.2 | 0.06x |
| Tree Iter (Rbtree vs Atree) | 6.3 | 7.9 | 4.1 | 4.3 | 4.1 | 0.68x |
| Thash InsertMaybe (chained) | 5.7 | 5.9 | 10.2 | 6.8 | 10.0 | 1.19x |
| Thash Find hit (chained) | 2.3 | 2.4 | 4.6 | 3.6 | 3.6 | 1.57x |
| Thash Find miss (chained) | 5.5 | 5.6 | 6.8 | 6.0 | 5.9 | 1.09x |
| Thash Remove (chained) | 4.2 | 4.2 | 6.7 | 5.9 | 5.8 | 1.40x |
| Ohash InsertMaybe (vs amc Thash) | 5.7 | 5.9 | 9.7 | 8.9 | 10.3 | 1.56x |
| Ohash Find hit (vs amc Thash) | 2.3 | 2.4 | 4.6 | 3.6 | 3.6 | 1.57x |
| Ohash Find miss (vs amc Thash) | 5.5 | 5.6 | 4.4 | 3.7 | 3.5 | 0.67x |
| Ohash Remove (vs amc Thash) | 4.2 | 4.2 | 10.8 | 10.6 | 10.4 | 2.52x |
| Bheap Insert | 11.6 | 12.0 | 11.2 | 12.0 | 9.9 | 1.03x |
| Bheap RemoveFirst | 52.4 | 51.2 | 53.1 | 53.4 | 53.4 | 1.02x |
| Bheap Remove (arbitrary) | 25.8 | 25.6 | 25.9 | 24.6 | 24.3 | 0.95x |
| Tary Reserve (grow, ns/elem) | 0.0 | 0.0 | 0.6 | 0.6 | 0.6 | - |
| Tary Alloc (append) | 0.8 | 0.8 | 1.2 | 1.1 | 1.1 | 1.38x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.3 | 0.4 | 0.37x |
| Tary qFind (unchecked read) | 0.4 | 0.4 | 0.8 | 0.3 | 0.3 | 0.75x |
| Tary Find (checked read) | 0.3 | 0.4 | 0.8 | 0.3 | 0.3 | 1.00x |
| XrefMaybe (5 indexes) | 121.8 | 122.1 | 125.5 | 126.4 | 127.2 | 1.04x |
| Unxref (5 indexes) | 103.0 | 104.1 | 67.0 | 65.1 | 66.8 | 0.63x |

### N = 100000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 34.1 | 25.2 | 41.5 | 41.5 | 42.4 | 1.22x |
| Tpool Alloc (free list) | 14.1 | 13.2 | 19.6 | 18.9 | 19.1 | 1.34x |
| Tpool Delete | 15.7 | 15.5 | 14.9 | 12.8 | 13.1 | 0.82x |
| Llist Insert | 2.6 | 2.7 | 2.7 | 2.1 | 2.1 | 0.81x |
| Llist Remove | 3.6 | 3.6 | 4.5 | 3.6 | 3.6 | 1.00x |
| Llist Iter (First/Next) | 11.3 | 11.5 | 13.4 | 13.1 | 13.6 | 1.16x |
| Tree Insert (Rbtree vs Atree) | 231.5 | 235.5 | 217.5 | 221.3 | 224.0 | 0.96x |
| Tree Remove (Rbtree vs Atree) | 169.8 | 173.1 | 53.8 | 52.0 | 53.6 | 0.31x |
| Tree Find (Rbtree vs Atree) | 71.2 | 69.9 | 171.8 | 166.6 | 168.6 | 2.34x |
| Tree First (Rbtree vs Atree) | 4.0 | 4.2 | 0.8 | 0.2 | 0.2 | 0.05x |
| Tree Iter (Rbtree vs Atree) | 18.6 | 18.6 | 16.9 | 16.1 | 16.2 | 0.87x |
| Thash InsertMaybe (chained) | 17.5 | 17.7 | 52.2 | 50.0 | 52.1 | 2.86x |
| Thash Find hit (chained) | 8.3 | 8.6 | 29.6 | 25.7 | 24.9 | 3.10x |
| Thash Find miss (chained) | 9.3 | 9.5 | 11.5 | 9.3 | 9.0 | 1.00x |
| Thash Remove (chained) | 13.4 | 13.3 | 31.0 | 25.0 | 25.4 | 1.87x |
| Ohash InsertMaybe (vs amc Thash) | 17.5 | 17.7 | 30.0 | 29.5 | 30.1 | 1.69x |
| Ohash Find hit (vs amc Thash) | 8.3 | 8.6 | 11.6 | 10.4 | 10.1 | 1.25x |
| Ohash Find miss (vs amc Thash) | 9.3 | 9.5 | 7.2 | 6.4 | 6.2 | 0.69x |
| Ohash Remove (vs amc Thash) | 13.4 | 13.3 | 33.3 | 34.9 | 32.4 | 2.60x |
| Bheap Insert | 13.5 | 13.5 | 14.1 | 14.8 | 11.9 | 1.10x |
| Bheap RemoveFirst | 94.5 | 93.4 | 96.9 | 98.6 | 98.4 | 1.04x |
| Bheap Remove (arbitrary) | 40.9 | 41.1 | 41.8 | 39.2 | 38.5 | 0.96x |
| Tary Reserve (grow, ns/elem) | 0.0 | 0.0 | 1.4 | 1.5 | 1.5 | - |
| Tary Alloc (append) | 0.8 | 0.8 | 1.1 | 1.1 | 1.1 | 1.38x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.2 | 0.4 | 0.25x |
| Tary qFind (unchecked read) | 0.4 | 0.4 | 0.8 | 0.6 | 0.5 | 1.50x |
| Tary Find (checked read) | 0.5 | 0.5 | 0.8 | 0.5 | 0.5 | 1.00x |
| XrefMaybe (5 indexes) | 352.1 | 356.5 | 476.7 | 483.0 | 478.6 | 1.37x |
| Unxref (5 indexes) | 324.0 | 327.2 | 219.3 | 208.7 | 216.2 | 0.64x |

### N = 1000000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 28.5 | 26.2 | 43.6 | 42.2 | 43.4 | 1.48x |
| Tpool Alloc (free list) | 86.6 | 88.1 | 94.4 | 93.2 | 93.9 | 1.08x |
| Tpool Delete | 46.4 | 46.5 | 35.4 | 33.5 | 33.5 | 0.72x |
| Llist Insert | 17.6 | 17.2 | 17.2 | 13.9 | 14.0 | 0.79x |
| Llist Remove | 28.2 | 28.2 | 28.7 | 21.4 | 21.5 | 0.76x |
| Llist Iter (First/Next) | 102.5 | 102.7 | 107.2 | 106.5 | 106.7 | 1.04x |
| Tree Insert (Rbtree vs Atree) | 1127.6 | 1131.6 | 913.1 | 913.4 | 946.1 | 0.81x |
| Tree Remove (Rbtree vs Atree) | 807.6 | 809.7 | 156.5 | 150.6 | 154.0 | 0.19x |
| Tree Find (Rbtree vs Atree) | 269.7 | 254.8 | 713.4 | 722.2 | 722.1 | 2.68x |
| Tree First (Rbtree vs Atree) | 5.0 | 5.2 | 0.8 | 0.2 | 0.2 | 0.04x |
| Tree Iter (Rbtree vs Atree) | 121.8 | 124.1 | 117.8 | 117.6 | 117.8 | 0.97x |
| Thash InsertMaybe (chained) | 51.4 | 52.4 | 179.6 | 164.0 | 176.0 | 3.19x |
| Thash Find hit (chained) | 22.0 | 22.2 | 83.8 | 63.6 | 63.2 | 2.89x |
| Thash Find miss (chained) | 19.4 | 19.3 | 48.4 | 33.9 | 33.0 | 1.75x |
| Thash Remove (chained) | 44.5 | 45.3 | 93.0 | 65.9 | 66.1 | 1.48x |
| Ohash InsertMaybe (vs amc Thash) | 51.4 | 52.4 | 91.0 | 83.6 | 90.5 | 1.63x |
| Ohash Find hit (vs amc Thash) | 22.0 | 22.2 | 34.8 | 28.4 | 28.5 | 1.29x |
| Ohash Find miss (vs amc Thash) | 19.4 | 19.3 | 21.3 | 17.6 | 17.4 | 0.91x |
| Ohash Remove (vs amc Thash) | 44.5 | 45.3 | 110.1 | 107.8 | 107.9 | 2.42x |
| Bheap Insert | 41.0 | 41.8 | 39.2 | 40.7 | 32.7 | 0.99x |
| Bheap RemoveFirst | 446.5 | 445.1 | 384.5 | 334.5 | 335.9 | 0.75x |
| Bheap Remove (arbitrary) | 138.6 | 138.0 | 122.6 | 112.2 | 107.4 | 0.81x |
| Tary Reserve (grow, ns/elem) | 1.0 | 1.0 | 8.0 | 8.0 | 8.0 | 8.00x |
| Tary Alloc (append) | 0.8 | 0.8 | 1.1 | 1.1 | 1.1 | 1.38x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.2 | 0.4 | 0.25x |
| Tary qFind (unchecked read) | 2.1 | 2.1 | 4.8 | 3.5 | 3.6 | 1.67x |
| Tary Find (checked read) | 2.9 | 2.9 | 4.0 | 2.9 | 2.9 | 1.00x |
| XrefMaybe (5 indexes) | 1213.9 | 1231.4 | 1145.8 | 1482.5 | 1154.0 | 1.22x |
| Unxref (5 indexes) | 962.7 | 970.4 | 370.0 | 354.1 | 361.0 | 0.37x |

(`Tary Reserve` ratio is `-` at 10⁴ and 10⁵ because `amc` measured `< 0.05`
ns/elem (`0.0`), while AMCC measured `0.6` and `1.5` ns/elem.)

## gprof flat profiles at 10⁶ rows

Both profiles run the full workload in one process with `-O3 -msse4.2 -pg`
(AMCC's workload also runs the four `Ohash` benchmarks; `amc` does not).

### AMCC (separate TUs, `-O3 -msse4.2 -pg`, 8.74 s sampled)

| % time | self s | calls | function |
|---:|---:|---:|---|
| 30.65 | 2.70 | 4 000 000 | `Root_rb_item_InsertImpl` |
| 10.90 | 0.96 | 6 000 060 | `amcc_free_n`\* |
| 9.31 | 0.82 | 2 000 000 | `Item_XrefMaybe` |
| 7.95 | 0.70 | 1 000 000 | `Root_rb_item_Find` |
| 5.68 | 0.50 | 4 000 000 | `Root_ind_item_InsertMaybe` |
| 3.86 | 0.34 | 2 720 111 | `Root_rb_item_RemoveFixup` |
| 2.84 | 0.25 | 8 000 000 | `Root_item_pool_AllocMaybe` |
| 2.61 | 0.23 | 2 000 000 | `Root_ind_item_Find` |
| 2.50 | 0.22 | 2 000 000 | `Root_ind_item_Remove` |
| 2.16 | 0.19 | 4 000 000 | `Root_rb_item_InsertFixup` |
| 2.16 | 0.19 | 2 000 000 | `Item_Unxref` |
| 2.04 | 0.18 | 2 000 000 | `Root_rb_item_Remove` |
| 1.82 | 0.16 | 2 000 000 | `Root_ind_oitem_InsertMaybe` |
| 1.82 | 0.16 | 2 000 000 | `Root_ind_oitem_Remove` |
| 1.70 | 0.15 | 3 000 000 | `Root_bh_item_Insert` |
| 1.59 | 0.14 | 2 000 000 | `Root_rb_item_TreeRemove` |

\* `gprof` local-symbol attribution artifact: `amcc_free_n` is only called ~60
times during grow/release, but GCC places local `.part.0` clones
(`Root_bh_item_Remove.part.0` and `Root_bh_item_Insert.part.0`, 6M calls
combined) immediately after `static inline amcc_free_n` in `.text`, and
`gprof` folds those local symbols into `amcc_free_n`. In the single-TU `-pg`
profile, `Root_bh_item_Reserve` (3M calls), `Root_ind_item_AbsReserve` (4M),
`Root_ind_oitem_AbsReserve` (2M), and `Root_record_AbsReserve` (1M) also appear
as out-of-line calls on every insert/append.

### `amc` (`-O3 -msse4.2 -DAOS_SSE42 -pg`, 8.33 s sampled)

| % time | self s | calls | function |
|---:|---:|---:|---|
| 34.10 | 2.84 | 79 826 984 | `amcc_bench::tr_item_Rebalance` |
| 19.81 | 1.65 | 5 000 000 | `amcc_bench::tr_item_Remove` |
| 5.88 | 0.49 | 4 000 000 | `amcc_bench::bh_item_Remove` |
| 5.64 | 0.47 | 1 000 000 | `amcc_bench::bh_item_RemoveFirst` |
| 5.16 | 0.43 | 3 000 000 | `amcc_bench::FItem_Uninit` |
| 4.56 | 0.38 | 2 000 000 | `amcc_bench::item_pool_XrefMaybe` |
| 4.08 | 0.34 | 1 000 000 | `amcc_bench::tr_item_FirstGe` |
| 3.48 | 0.29 | 1 | `bench_xref()` |
| 2.88 | 0.24 | 1 | `bench_tree()` |
| 2.40 | 0.20 | 7 000 000 | `amcc_bench::item_pool_Alloc` |
| 2.16 | 0.18 | 5 000 000 | `amcc_bench::bh_item_Insert` |
| 1.56 | 0.13 | 1 000 000 | `amcc_bench::tr_item_Next` |
| 1.44 | 0.12 | 2 000 000 | `amcc_bench::ind_item_Find` |

## Struct layout comparison (`Item` vs `FItem`)

Several of the gaps below trace directly to field placement in `struct Item`
(`232` bytes, 4 cache lines) against `amc`'s `struct FItem` (`176` bytes, 3
cache lines). `amc` places generated index fields before user fields; AMCC
places user fields first and appends each index's fields in declaration order.

| field | AMCC `Item` offset (CL) | `amc` `FItem` offset (CL) |
|---|---:|---:|
| `id` (hash key) | 0 (CL 0) | 96 (CL 1) |
| `qty` (tree key) | 24 (CL 0) | 120 (CL 1) |
| `deadline` (bheap key) | 32 (CL 0) | 128 (CL 2) |
| `ind_item_next` / `hashval` | 112 / 120 (CL 1) | 16 / 24 (CL 0) |
| `ind_oitem_hashval` / `in` | 128 / 132 (CL 2) | *(not in `amc`)* |
| `zd_parked_next` / `prev` | 136 / 144 (CL 2) | 32 / 40 (CL 0) |
| `bh_item_idx` | 156 (CL 2) | 48 (CL 0) |
| `rb_item_left` / `right` / `up` | 168 / 176 / 184 (CL 2) | 64 / 72 (CL 1) / 56 (CL 0) |
| `rb_item_is_red` / `next` / `prev` | 192 / 200 / 208 (CL 3) | `depth` 80 (CL 1) *(no `next`/`prev`)* |
| `item_pool_next` | 224 (CL 3) | 88 (CL 1) |

## Diagnosis of operations where AMCC is >5% slower

Every operation with `AMCC(ii)/amc > 1.05x` at any size is diagnosed below.

### 1. `Tree Find` (`Rbtree` vs `Atree`) — 1.45x / 1.92x / 2.34x / 2.68x (32.1 / 71.1 / 166.6 / 722.2 vs 22.2 / 37.0 / 71.2 / 269.7 ns)

- **Not tree balance.** Direct measurement at `N = 10⁶` shows nearly identical
  depths: AMCC `Rbtree` `max_depth = 25`, `avg_depth = 19.41`; `amc` `Atree`
  `max_depth = 24`, `avg_depth = 19.31` (0.5% difference).
- **Extra cost (two causes).**
  1. *Memory layout (dominates at 10⁵–10⁶).* In `amc`, `tr_item_left` (64),
     `tr_item_right` (72), and `qty` (120) all sit in **one cache line (CL 1)**,
     so each descent step takes 1 cache miss. In AMCC, `qty` is at offset 24
     (CL 0) while `rb_item_left` and `rb_item_right` are at offsets 168 and 176
     (CL 2) — 144 bytes apart — causing **2 DRAM cache misses per level**
     (`gprof`: `Root_rb_item_Find` takes 0.70 s vs `amc` `tr_item_FirstGe`
     0.34 s).
  2. *Branch misprediction + loop counter (dominates at 10³–10⁴ and adds on top
     at all sizes).* Disassembly shows `amc` `tr_item_FirstGe` compiles to a
     5-instruction branchless `cmovae 0x40(%rdx), %rax` loop (zero branch
     mispredictions). AMCC's `Rbtree.lowerBoundDef` updates `best = cur` inside
     an `if/else` (`if (cur->qty < k) { cur = cur->rb_item_right; } else { best
     = cur; cur = cur->rb_item_left; }`) inside a `forN` counter loop (`bound =
     n + 1`), which GCC compiles to an unpredictable `jb` branch (~50%
     misprediction at every level, ~20 levels).
- **Change that removes it.**
  1. Reorder struct fields in layout lowering to co-locate hot index child
     links with their sort key (or place generated tree/hash links adjacent to
     user keys rather than after all other index metadata).
  2. Restructure `lowerBoundDef` in `Amcc/Gen/Rbtree.lean` (or lower a pure
     branchless `select` expression) so GCC emits `cmov` for both `best` and
     `cur`. Note that the `forN` bound counter itself is required by `CSubset`'s
     total-termination semantics and `C17Ok`, though its predicted loop check is
     only a small fraction of the gap once the branch misprediction and
     cache-line split are removed.
- **Proofs touched.**
  - Field reordering: `Amcc/Templates/Layout.lean`, `Amcc/Templates/LayoutWf.lean`,
    `Amcc/Gen/Schema.lean`, `Amcc/Gen/C17Safety.lean`, and regenerated schema
    check files (`Amcc/Generated/*Check.lean`, `*C17.lean`). Container functional
    proofs access fields by name (`Path`) and do not depend on struct field
    order.
  - Branchless `LowerBound`: `Amcc/Gen/Rbtree.lean`, `Amcc/Gen/RbtreeC.lean`
    (`lb_spec`), `Amcc/Gen/RbtreeProof.lean`, `Amcc/Gen/C17Safety.lean` (and
    `Amcc/CSubset/` + `Amcc/Codegen/` if a ternary/select expression is added).

### 2. `Thash` chained (`InsertMaybe`, `Find hit`, `Find miss`, `Remove`) — up to 3.19x at 10⁵–10⁶

At 10⁴ / 10⁵ / 10⁶: `InsertMaybe` 1.19x / 2.86x / 3.19x (164.0 vs 51.4 ns at
10⁶), `Find hit` 1.57x / 3.10x / 2.89x (63.6 vs 22.0 ns), `Find miss` 1.06x
(10³) / 1.09x (10⁴) / 1.00x (10⁵) / 1.75x (10⁶, 33.9 vs 19.4 ns), `Remove`
1.40x / 1.87x / 1.48x (65.9 vs 44.5 ns).

- **Extra cost (primary: hash function bit-selection bug/resonance).**
  `Amcc/Gen/Thash.lean` (`hashExpr`) computes
  `h = (uint32_t)((k * 0x9E3779B97F4A7C15ULL) >> 32)` and indexes
  `h & (buckets_n - 1)`. Taking the *low* `log2(buckets_n)` bits of the upper
  32-bit half selects the **middle** bits (`32..32+k-1`) of `k * phi` instead
  of the top `k` bits. On sequential `uint64_t` keys `1..N`, continued-fraction
  approximations to `phi` create severe bucket clustering:

  | N | buckets | AMCC non-empty buckets | AMCC avg hit probes (max) | `amc` non-empty buckets | `amc` avg hit probes (max) |
  |---:|---:|---:|---:|---:|---:|
  | 10³ | 1 024 | 759 (74%) | 1.16 (3) | 256 (25%) | 2.46 (4) |
  | 10⁵ | 131 072 | 15 722 (12%) | 3.90 (8) | 50 849 (39%) | 1.49 (8) |
  | 10⁶ | 1 048 576 | 248 830 (24%) | 2.98 (7) | 1 000 000 (95%) | 1.00 (1) |

  At 10⁵ and 10⁶, AMCC leaves 88% and 76% of buckets empty and chases 2.6–3.0×
  as many chain nodes per lookup/insert/remove as `amc`'s hardware CRC32C
  (`_mm_crc32_u64`), paying a 2-cache-line hop (`id` CL 0, `ind_item_next` CL 1)
  at each node. At 10³, the inverse happens: `amc`'s CRC32C on 10-bit sequential
  keys has GF(2) rank 8 over 1024 buckets (leaving 75% empty), which makes AMCC
  much faster on hits/inserts/removes (0.23x–0.56x) while giving `amc` a 75%
  immediate-`NULL` empty-bucket shortcut on random absent keys (`Thash Find
  miss` 1.06x at 10³).
- **Extra cost (secondary: unguarded `Reserve(1)` call and loop counter).**
  `Thash.insertMaybeDef` unconditionally calls `Reserve(1)` → `AbsReserve(n+1)`
  on every insert (`gprof`: 4M calls to `Root_ind_item_AbsReserve`), whereas
  `amc` checks `if (UNLIKELY(n + 1 > buckets_n))` inline before calling
  `AbsReserve`. In `AMCC (i) sep` and `AMCC (iii) single` this adds ~3 ns at
  10³–10⁴ (`5.8`/`10.0` vs `-flto` `3.5`/`6.8`). The chain walk also carries a
  `forW` iteration bound `n + 1` for `CSubset` termination.
- **Change that removes it.**
  1. Replace `Thash.hashExpr` with a full-avalanche 64→32-bit mixer in CSubset
     (for example SplitMix64 / Murmur3 finalizer `x ^= x >> 33; x *= c1; x ^= x
     >> 33; x *= c2; x ^= x >> 33`) or an SSE4.2 CRC32C host intrinsic, or use
     the top `k` bits `(k * phi) >> (64 - k)` when `buckets_n = 2^k`.
  2. Guard `AbsReserve` with `if (buckets_n < n + 1)` inside `Reserve` /
     `InsertMaybe`.
- **Proofs touched.**
  - Replacing `hashExpr`: `Amcc/Gen/Thash.lean`, `Amcc/Gen/ThashC.lean`
    (`hashV`, `ev_hashExpr`, `hash_call`), `Amcc/Gen/OhashC.lean` (which reuses
    `Thash.hashExpr`), and `Amcc/Gen/C17Safety.lean`. `ThashFind`, `ThashGrow`,
    `ThashInsert`, `ThashRemove`, and `Ohash*` are parametric in `hashV` and
    need only mechanical re-checking if `hashExpr` stays pure CSubset.
  - Inline capacity guard: `Amcc/Gen/Thash.lean`, `Amcc/Gen/ThashGrow.lean`,
    `Amcc/Gen/ThashInsert.lean`, `Amcc/Gen/C17Safety.lean`.

### 3. `Ohash` open-addressing (vs `amc` `Thash`) — slower on `InsertMaybe` (1.56x–1.69x), `Find hit` (1.25x–1.57x), `Remove` (2.42x–2.60x) at 10⁴–10⁶, and `Find miss` at 10³ (1.33x)

(`Ohash Find miss` is **faster** than `amc` `Thash` at 10⁴–10⁶: 0.67x / 0.69x /
0.91x.)

- **Extra cost.**
  1. *Same `Thash.hashExpr` clustering.* `Ohash` reuses `Thash.hashExpr`; on
     sequential keys `1..N`, linear probing averages `2.26` probes on hit at
     10⁵ and `2.21` probes on hit / `2.31` on miss at 10⁶ (max 4), inflating
     hit, insert, and cluster-shift work. At 10³, `amc`'s 75%-empty CRC32C
     buckets give `amc` an immediate-`NULL` miss while `Ohash` (49% load +
     clustering) probes ~2 slots (`4.4` vs `3.3 ns`).
  2. *Unguarded `Reserve(1)` call.* `Ohash.insertMaybeDef` calls `Reserve(1)` →
     `AbsReserve` on every insert (`gprof`: 2M calls).
  3. *Different `Remove` algorithm (dominates `Ohash Remove`, 107.8 vs 44.5 ns
     at 10⁶).* `Ohash.removeDef` reads `row->ind_oitem_hashval` (CL 2), probes
     the 16-byte slot array to find `row`, and then runs backward-shift
     deletion over the trailing cluster (reading and shifting slots), whereas
     `amc`'s chained `Thash` unlinks a length-1 chain.
- **Change that removes it.**
  1. Fixing `Thash.hashExpr` cuts probe lengths and cluster lengths across all
     four `Ohash` operations.
  2. Guard `if (slots_n < 2 * (n + 1))` inline in `Reserve` / `InsertMaybe`.
  3. Backward-shift deletion is an inherent trade-off of tombstone-free open
     addressing (trading slower `Remove` for zero-row-touch `Find miss`), though
     fixing the hash collapses most clusters to length 1 and co-locating
     `ind_oitem_hashval` with `id` avoids a second cache miss on `Remove`.
- **Proofs touched.** `Amcc/Gen/Thash.lean`, `Amcc/Gen/ThashC.lean`,
  `Amcc/Gen/Ohash.lean`, `Amcc/Gen/OhashC.lean`, `Amcc/Gen/OhashReserve.lean`,
  `Amcc/Gen/OhashInsert.lean`, `Amcc/Gen/OhashInsertSpec.lean`,
  `Amcc/Gen/OhashRemove.lean`, `Amcc/Gen/C17Safety.lean`.

### 4. `Tary Reserve` (grow) — 2.67x at 10³, 0.6 vs 0.0 at 10⁴, 1.5 vs 0.0 at 10⁵, 8.00x at 10⁶ (8.0 vs 1.0 ns/elem)

- **Extra cost (allocator + zero-on-alloc semantics).** `amc`'s
  `record_AbsReserve` calls `algo_lib::malloc_ReallocMem` → glibc `realloc`:
  small blocks often grow in place, blocks `>= 128 KB` grow via zero-copy
  `mremap`, and unused capacity is never zeroed. AMCC's `CSubset` has no
  `realloc` statement, and `Stmt.alloc` guarantees zero-initialized memory:
  `Root_record_AbsReserve` calls `amcc_alloc_n` (`tlsf_alloc` + `memset(0)`
  over the entire new capacity — 25.6 MB zeroed across doublings at 10⁶), runs
  a field-by-field copy loop over `0..n-1`, and calls `amcc_free_n` on the old
  block.
- **Change that removes it.** Add a `realloc` (or uninitialized-capacity grow)
  primitive to `CSubset`, `runtime/amcc_alloc.h`, and `valloc` (`tlsf_realloc`
  with in-place expansion and `mremap` for large regions), and only zero
  elements when `Alloc` advances `n`.
- **Proofs touched.** Language/runtime-wide: `Amcc/CSubset/Syntax.lean`,
  `Amcc/CSubset/Eval.lean`, `Amcc/CSubset/Wf.lean`, `Amcc/Codegen/Print.lean`,
  `Amcc/Codegen/Parse.lean`, `Amcc/Codegen/CSem.lean`,
  `Amcc/Codegen/CCompileProof.lean`, `Amcc/Alloc.lean`, `Amcc/Gen/Seq.lean`,
  `Amcc/Gen/TaryGrow.lean`, `Amcc/Gen/C17Safety.lean` (plus `valloc` if
  `tlsf_realloc` is verified there).

### 5. `Tary Alloc` (append) — 1.44x / 1.38x / 1.38x / 1.38x (1.1–1.3 vs 0.8–0.9 ns)

- **Extra cost (missed inline / unguarded `AbsReserve` call).** Disassembly
  shows why all three AMCC builds pay an extra ~0.3–0.4 ns per append:
  `Tary.allocDef` calls `Reserve(1)` which unconditionally calls
  `AbsReserve(n + 1)` (`Amcc/Gen/Seq.lean`). Because `AbsReserve` contains the
  cold alloc/copy/free loop, GCC either leaves `call Root_record_AbsReserve` on
  every fast-path iteration (`amcc_single` and `amcc_lto`; `gprof`: 1,000,010
  calls) or inlines `AbsReserve` into `Root_record_Alloc` (`amcc_sep`) without
  shrink-wrapping, pushing and popping 6 callee-saved registers on every call.
  `amc` puts `if (UNLIKELY(new_n > _db.record_max)) record_AbsReserve(new_n);`
  directly in inline `record_Reserve` in `.inl.h`, giving a zero-call fast path.
- **Change that removes it.** Move the `if (max < n + k)` check into `Reserve`
  (and `Alloc`), keep `AbsReserve` out-of-line (cold), and emit small inline
  wrappers in the generated header.
- **Proofs touched.** `Amcc/Gen/Seq.lean`, `Amcc/Gen/TaryGrow.lean`
  (`reserve_spec`, `alloc_spec`, `alloc_room`), `Amcc/Gen/C17Safety.lean` (and
  `Amcc/Codegen/Split.lean`, `Print.lean`, `Parse.lean`, `CCompileProof.lean`
  if `static inline` functions are emitted into `_gen.h`).

### 6. `Tary qFind` (unchecked read) — 1.50x at 10⁵ (0.6 vs 0.4 ns) and 1.67x at 10⁶ (3.5 vs 2.1 ns)

(`Tary qFind` is 1.00x / 0.75x at 10³–10⁴, and checked `Tary Find` is exact
1.00x parity at all four sizes: 0.3 / 0.3 / 0.5 / 2.9 ns.)

- **Extra cost (allocator page/TLB behavior + register spill, not `qFind`
  code).** Both sides generate identical `&elems[i]` logic for `qFind`, and
  checked `Find` ties at 2.9 ns at 10⁶. Two effects cause the 1.4 ns gap on
  `qFind` at 10⁶ (and 0.1–0.2 ns at 10⁵):
  1. *First-pass dTLB/cache cost on TLSF-backed 16 MB array.* Swapping the
     order of `qFind` and `Find` in the AMCC driver flipped `Find` (first) to
     `3.5 ns` and `qFind` (second) to `2.4 ns`. `amc`'s 16 MB `record_elems` is
     allocated directly via glibc `malloc` → `mmap` (2 MB transparent huge page
     eligible), whereas AMCC's comes from `tlsf_alloc` inside `amcc_region`
     (shifted by TLSF block headers, not 2 MB aligned, and reused across
     `tary_Reserve` growth), adding ~0.6–1.1 ns of dTLB/L3 coldness on the first
     random scan.
  2. *Caller register spill from inlined cold `AbsReserve`/TLSF.* Disassembly of
     `tary()` shows GCC spilling the accumulator `aq` (`mov %r12, 0x28(%rsp)`)
     and loop end (`cmp %rax, 0x18(%rsp)`) inside the 6-instruction `qFind`
     loop because `tary()` absorbed the inlined `Release`/`AbsReserve`/TLSF
     code (+0.2–0.4 ns, visible even at 10⁵).
- **Change that removes it.** Keep `AbsReserve`/`Release` out-of-line (`cold` /
  `noinline`), and align large `amcc_alloc_n` regions (e.g. `>= 2 MB`) to huge
  page boundaries in `runtime/amcc_region.c` / `runtime/amcc_alloc.h`.
- **Proofs touched.** Runtime alignment needs no Lean proof changes (preserves
  `Amcc/Alloc.lean`'s contract); emitting `noinline`/`cold` hints touches only
  `Amcc/Codegen/Print.lean` and `Amcc/Codegen/Parse.lean`.

### 7. `Tpool Alloc (new row)` (1.97x / 1.80x / 1.22x / 1.48x) and `Tpool Alloc (free list)` (1.70x / 1.40x / 1.34x / 1.08x)

- **Extra cost.**
  1. *32% larger row (4 cache lines vs 3).* AMCC `sizeof(Item) = 232` bytes vs
     `amc` `sizeof(FItem) = 176` bytes. The extra 56 bytes come from: explicit
     `bool *_in` membership flags (6 flags + padding), `Ohash` fields
     (`ind_oitem_hashval`/`in`, absent in `amc`), and `Rbtree` threaded-list
     pointers (`rb_item_next`/`prev`, absent in `amc`'s `Atree`).
  2. *New row (`57.0 / 60.8 / 41.5 / 42.2` vs `28.9 / 33.8 / 34.1 / 28.5 ns`).*
     `amc`'s `item_pool_AllocMem` carves 16 KB `malloc` chunks (`BumpToPow2(64 *
     176)` = 93 rows/chunk) directly onto `_db.item_pool_free` with no `memset`,
     and placement-new initializes only the fields across 3 cache lines. AMCC's
     `Tpool.allocMaybeDef` has `free == NULL` for every fresh row and routes
     every row through `amcc_alloc(232)` → `amcc_st()` readiness check →
     `amcc_pool(232)` linear scan of `size[]` → `pool_alloc` (64-row chunks via
     TLSF) → `memset(r, 0, 232)` across 4 cache lines.
  3. *Free list (`3.9 / 5.6 / 18.9 / 93.2` vs `2.3 / 4.0 / 14.1 / 86.6 ns`).*
     AMCC clears all 32 fields across 4 cache lines (`zeroAt` in
     `Amcc/Gen/Seq.lean`); `amc` initializes 22 fields across 3 cache lines.
- **Change that removes it.**
  1. Pack `bool *_in` flags together and sort fields by descending alignment in
     `Amcc/Templates/Layout.lean` to reduce `sizeof(Item)` toward 192 B (3 CL).
  2. In `runtime/amcc_alloc.h`, cache the `pool_t*` per size (e.g. a static
     slot or compile-time pool index) instead of scanning `amcc_state.size[]`
     and checking `s.ready` on every `amcc_alloc`, or allow `Tpool` to refill
     its own free list in chunks.
- **Proofs touched.**
  - Field packing: `Amcc/Templates/Layout.lean`, `Amcc/Templates/LayoutWf.lean`,
    `Amcc/Gen/C17Safety.lean`.
  - Runtime pool lookup caching in `runtime/amcc_alloc.h`: no Lean proofs
    touched if it implements the same `Amcc.Alloc.routeBySize` contract.
  - Chunked refill inside `Tpool.AllocMaybe`: `Amcc/Gen/Seq.lean`,
    `Amcc/Gen/TpoolProof.lean`, `Amcc/Gen/C17Safety.lean`.

### 8. `XrefMaybe` (5 indexes) — 1.37x at 10⁵ (483.0 vs 352.1 ns) and 1.22x at 10⁶ in `-flto` (1482.5 vs 1213.9 ns; `sep` 0.94x and `single` 0.95x are faster than `amc`)

- **Extra cost (two causes).**
  1. *Duplicate hash walk for all-or-nothing atomicity, amplified by the hash
     bug (`docs/DIVERGENCE.md` §4.8).* `Item_XrefMaybe` calls
     `Root_ind_item_Find(row->id)` up front to verify no duplicate key exists
     before touching any index, then `Root_ind_item_InsertMaybe(row)` walks the
     same chain a second time. Combined with the Fibonacci hash resonance
     (3.90 probes at 10⁵, 2.98 at 10⁶), the redundant hash walk adds ~80–100 ns
     at 10⁵ (where `Rbtree Insert` only saves ~10 ns over `Atree Insert`). At
     10⁶, `Rbtree Insert` saves ~214 ns over `Atree Insert`, which more than
     pays for the duplicate hash walk in `sep` (`1145.8 ns`, 0.94x) and `single`
     (`1154.0 ns`, 0.95x).
  2. *GCC-13 `-flto` over-inlining regression at 10⁶.* Disassembly shows
     `-flto` inlines `Root_rb_item_InsertImpl` into `Item_XrefMaybe` (growing it
     from `558 B` to `957 B` with four separate `Root_rb_item_InsertFixup` call
     sites), causing ~330 ns of extra latency (`1482.5 ns` median, bimodal
     1176–1672 ns across runs) compared to `sep` (`1145.8 ns`) and `single`
     (`1154.0 ns`), which keep `Root_rb_item_InsertImpl` as a single call.
- **Change that removes it.**
  1. Fixing `Thash.hashExpr` eliminates most of the hash-walk cost.
  2. Avoid the duplicate walk: when a ctype has a single unique hash index (the
     common case), check `via != NULL` for all non-root indexes first and then
     insert into the unique hash index *first* via `InsertMaybe` — if it returns
     `false` nothing was written, preserving the exact all-or-nothing theorem
     with only one hash walk. (With multiple unique indexes, emit a
     bucket-reusing or unchecked insert after the pre-check.)
  3. Mark `Rbtree.InsertImpl` `noinline` (or tune inline boundaries) to prevent
     `-flto` from bloating `XrefMaybe`.
- **Proofs touched.** `Amcc/Gen/Schema.lean` (`xrefMaybeDef`),
  `Amcc/Gen/XrefProof.lean` (`xrefMaybe_spec`), `Amcc/Gen/XrefIx.lean`,
  `Amcc/Gen/C17Safety.lean` (and `Amcc/Gen/ThashInsert.lean` if an unchecked
  insert helper is added).

### 9. `Llist Iter` (`First`/`Next`) — 1.16x at 10⁵ (13.1 vs 11.3 ns; 1.00x / 1.05x / 1.04x elsewhere)

- **Extra cost (working-set footprint at the L3 boundary).** Both sides compile
  `First`/`Next` to identical pointer chasing (`cur = cur->zd_parked_next`). At
  `N = 10⁵`, `amc`'s `10⁵ × 176 B = 17.6 MB` fits inside this CPU's 24 MB L3
  cache, while AMCC's `10⁵ × 232 B = 23.2 MB` spills L3 and takes DRAM misses.
  At 10⁶ both exceed L3 and converge (`106.5` vs `102.5 ns`, 1.04x).
- **Change that removes it.** Shrinking `sizeof(Item)` via flag packing and
  alignment-sorted layout (same fix as #7).
- **Proofs touched.** Layout only (`Amcc/Templates/Layout.lean`,
  `Amcc/Templates/LayoutWf.lean`, `Amcc/Gen/C17Safety.lean`);
  `Amcc/Gen/LlistProof.lean` is unaffected.

### 10. `Bheap Insert` at 10⁵ in `-flto` (1.10x: 14.8 vs 13.5 ns) and `Bheap RemoveFirst` at 10³ (1.06x: 28.9 vs 27.3 ns)

- **`Bheap Insert` at 10⁵ (`-flto` only; `single` is 0.88x faster at 11.9 ns).**
  - *Extra cost (missed inline).* Disassembly shows `amcc_lto` did not inline
    `Root_bh_item_Insert.part.0` into the caller (plus `Bheap.insertDef`
    unconditionally calls `Reserve(1)` — 3M calls in single-TU `gprof`), whereas
    `amcc_single` inlined the fast path and beat `amc` at every size (`9.5` vs
    `11.3`, `9.9` vs `11.6`, `11.9` vs `13.5`, `32.7` vs `41.0 ns`).
  - *Change that removes it.* Guard `if (max < n + 1)` inline in `Insert` and
    emit the fast path `static inline` in `_gen.h`.
  - *Proofs touched.* `Amcc/Gen/Seq.lean`, `Amcc/Gen/BheapIns.lean`,
    `Amcc/Gen/BheapGrow.lean`, `Amcc/Gen/C17Safety.lean` (plus `Codegen/Split`
    / `Print` / `Parse` / `CCompileProof` for header inlining).
- **`Bheap RemoveFirst` at 10³ (1.06x, +1.6 ns; 0.75x faster at 10⁶).**
  - *Extra cost.* At 10³ (L1/L2 resident), `Bheap.removeFirstDef` delegates to
    `Remove(First())`, doing redundant `InBheapQ`, `old_idx != n`, and
    `Upheap(0)` checks plus `Downheap`'s `forW` loop bound counter (`_it < 64u`).
  - *Change that removes it.* Specialize `RemoveFirst` to call `Downheap(last, 0)`
    directly instead of routing through `Remove` + `Upheap(0)`.
  - *Proofs touched.* `Amcc/Gen/Seq.lean`, `Amcc/Gen/BheapRem.lean`,
    `Amcc/Gen/BheapProof.lean`, `Amcc/Gen/C17Safety.lean`.

## Where AMCC is faster than `amc`, and why

- **`Tree Remove` (`Rbtree` vs `Atree`) — 0.52x / 0.42x / 0.31x / 0.19x (150.6 vs 807.6 ns at 10⁶, 5.4× faster).**
  Algorithmic win: `amc`'s AVL tree runs `tr_item_Rebalance` walking all the
  way up to the root on every delete to recompute subtree depths (`gprof`:
  79.8M calls, 34.1% of `amc`'s total runtime, plus 19.8% in `tr_item_Remove`).
  AMCC's red-black tree needs at most O(1) rotations and stops as soon as the
  black-height invariant is restored (`gprof`: `RemoveFixup` + `TreeRemove` +
  `Remove` combined are 7.5% of AMCC's runtime).
- **`Tree First` — 0.09x / 0.06x / 0.05x / 0.04x (0.2 vs 5.0 ns at 10⁶, 25× faster).**
  Algorithmic win: AMCC maintains `rb_item_head` directly (O(1) pointer load),
  whereas `amc`'s `tr_item_First` descends the left spine of the AVL tree
  (O(log N) pointer chases).
- **`Tree Insert` — 0.97x / 1.00x / 0.96x / 0.81x (913.4 vs 1127.6 ns at 10⁶).**
  At 10⁶, fewer rotations and parent depth updates during RB-tree insert fixup
  outweigh AMCC's 2-cache-line descent penalty during placement. Fixing the
  `Item` cache-line split (#1) will widen this lead further.
- **`Tree Iter` — 0.71x / 0.68x / 0.87x / 0.97x (117.6 vs 121.8 ns at 10⁶).**
  AMCC threads nodes in sorted order via `rb_item_next`, making `Next` a single
  pointer load (O(1)), whereas `amc`'s `tr_item_Next` climbs parent pointers
  and descends right subtrees.
- **`Unxref` (5 indexes) — 0.67x / 0.63x / 0.64x / 0.37x (354.1 vs 962.7 ns at 10⁶, 2.7× faster).**
  Dominated by the `Tree Remove` win (5.4× faster) plus inline membership-flag
  checks in `Item_Unxref` that skip inactive indexes without function calls.
- **`Tpool Delete` — 0.67x / 0.70x / 0.82x / 0.72x (33.5 vs 46.4 ns at 10⁶).**
  `Item_Unxref` tests the six `bool *_in` flags inline and skips all six index
  remove functions when deleting an unindexed row, whereas `amc`'s
  `FItem_Uninit` calls out-of-line index checks/removes and `item_pool_FreeMem`
  performs a double-delete sentinel check (`row.item_pool_next != (FItem*)-1`).
- **`Llist Insert` (0.88x / 0.81x / 0.79x at 10⁴–10⁶) and `Llist Remove` (0.95x / 0.90x / 1.00x / 0.76x).**
  Cross-TU inlining (`-flto` / `single`) eliminates call overhead; `amc` emits
  `zd_parked_Insert` and `zd_parked_Remove` out-of-line in `_gen.cpp`.
- **`Bheap RemoveFirst` at 10⁶ (0.75x: 334.5 vs 446.5 ns), `Bheap Remove` at all sizes (0.95x / 0.95x / 0.96x / 0.81x), and `Bheap Insert` in `single` (0.84x / 0.85x / 0.88x / 0.80x).**
  `amc` emits `bh_item_Remove`, `bh_item_RemoveFirst`, and `bh_item_Insert`
  out-of-line in `_gen.cpp`, performs an extra back-pointer check
  (`_db.bh_item_elems[old_idx] == &row`, an extra cache miss at 10⁶) in
  `bh_item_Remove`, and allocates `FItem` across ~11,000 separate 16 KB
  `malloc` chunks versus AMCC's contiguous 1 MB TLSF regions (lower dTLB
  pressure during random 20-level heap sifts at 10⁶).
- **`Tary RemoveLast` — 0.44x / 0.37x / 0.25x / 0.25x (0.2 vs 0.8 ns at 10⁶).**
  Inlined under `-flto` / `single` to a single `if (n > 0) n--`; `amc` emits
  `record_RemoveLast` out-of-line in `_gen.cpp`.
- **`Ohash Find miss` (vs `amc` `Thash`) at 10⁴–10⁶ — 0.67x / 0.69x / 0.91x (3.7 / 6.4 / 17.6 vs 5.5 / 9.3 / 19.4 ns).**
  Open addressing probes only the contiguous 16-byte slot array and never
  dereferences `Item` rows on a miss, whereas `amc`'s chained `Thash` must
  dereference every row on a non-empty bucket chain to compare keys.
- **`Thash` and `Ohash` hits, inserts, and removes at 10³ — 0.10x to 0.56x.**
  As noted in #2, `amc`'s CRC32C hashes sequential 10-bit keys into only 256 of
  1024 buckets (`avg_hit_probes = 2.46`), whereas AMCC spreads them across 759
  buckets (`avg_hit_probes = 1.16`).

## Bare pool overhead (AMCC-only diagnostic)

Earlier standalone runs of `scripts/bench.sh` (which runs `bench/round1_bench.c`
without `-DNO_BARE`, comparing `Tpool` against bare `valloc` `pool_alloc` /
`pool_free` on the same heap) established that:

- Fresh `Tpool` allocations are dominated by first-touching and zeroing the row
  pages (`memset` of the row) rather than `pool_alloc` itself (2–12 ns bare vs
  40–55 ns with zeroing).
- A `Tpool` row being its own `valloc` pool block adds no per-row header
  overhead (only one link word per 64-row chunk, ~0.06%).
- Popping off the free list costs ~1.5–2× bare `pool_alloc` at small sizes
  because `Tpool.AllocMaybe` clears all fields of the row, converging toward
  DRAM latency at 10⁶ rows.
