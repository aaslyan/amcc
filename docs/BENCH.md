# BENCH — AMCC generated C against OpenACR `amc` C++, ns/op

Side-by-side measurement of AMCC's generated C against OpenACR `amc`'s
generated C++ on the `scripts/ssim/round1.ssim` workload at 10³ to 10⁶ rows,
recording the pre-fix baseline (`7541432`), the five verified performance fixes
(`e0f0ac7`..`9987dd4`), the post-fix results, remaining >1.05x items, and
explicitly deferred items.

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
      release archives.
    - `AMCC (i) sep`: `gcc -std=c17 -O3 -msse4.2` with `round1_gen.c`,
      `amcc_region.c`, and `round1_bench.c` compiled as separate translation
      units.
    - `AMCC (ii) -flto`: same as (i) with `-flto`.
    - `AMCC (iii) single`: `gcc -std=c17 -O3 -msse4.2 -DAMCC_SINGLE_TU` where
      the driver includes `round1_gen.c` directly (approximating `amc`'s
      `.inl.h` header inlining).
  - **Ratio column.** Tables report `AMCC(ii)/amc` (`AMCC (ii) -flto` against
    `amc (abt)`). Where `AMCC (iii) single` differs materially (e.g., `Bheap
    Insert`, `Tary RemoveLast`, `Thash Find miss (rand)` at 10³), both builds
    are shown in the full tables.
- **Workload.**
  - One process per size `N ∈ {10³, 10⁴, 10⁵, 10⁶}`; identical xorshift64\*
    PRNG seeded deterministically per section (`seed_rng(sec)`), identical key
    sequences, identical steady-state windows `M = N / 10`, and `OPS = 10⁶`
    timed operations per measurement (`ROUNDS = ceil(10⁶ / M)`).
  - **Steady-state remove/insert**: fill to `N` rows untimed; each round
    removes `M` distinct random rows (timed) and reinserts them with fresh
    keys (timed), keeping size in `[0.9 N, N]`.
  - **Hash key distributions**: both sequential keys (`id_base + i`) and
    independent random 63-bit keys (`rnd() & ~(1ULL << 63)` with `seed_rng(9)`,
    added in `e0f0ac7` on both sides so hash performance is not tuned to one key
    distribution).
  - **Lookups and iteration**: `Tree Find` / `First`, `Thash` / `Ohash`
    `Find hit` and `Find miss`, `Llist Iter` (`First`/`Next` over all `N`
    rows), `Tree Iter` (in-order `First`/`Next` over all `N` rows).
  - **`Bheap`**: steady-state `RemoveFirst` + `Insert`, followed by
    steady-state arbitrary-element `Remove` + `Insert`.
  - **`Tary`**: repeated `Release` + chunked `Reserve` + `Alloc` (`tary_Reserve`
    reports ns per element of growth), steady-state `RemoveLast` + `Alloc`, and
    10⁶ random indexed reads via `qFind` (unchecked) and `Find` (checked).
  - **`XrefMaybe` / `Unxref`**: all five active indexes on `Item` (`ind_item`,
    `Bucket.zd_item`, `Owner.zd_item`, `bh_item`, `rb_item`; `zd_parked`'s
    `inscond` is false). Up-pointers (`p_bucket`, `p_owner`) are restored
    untimed before `XrefMaybe` because `Unxref` clears them.
- **Timing and idle guard.**
  - `clock_gettime(CLOCK_MONOTONIC)` around each batch; median of 5 runs.
  - Baseline idle run (`7541432`): `uptime` 1-minute load `0.52` at start.
  - Post-fix idle run (`d0ce9da`): `uptime` 1-minute load `0.24` at start,
    `1.01` after all 5 reps + `gprof` (1 user, load from the pinned benchmark
    process itself).
- **Row sizes.**
  - Baseline AMCC: `sizeof(Item) = 232` bytes (4 cache lines), `sizeof(Record) = 16`.
  - Post-fix AMCC: `sizeof(Item) = 176` bytes (3 cache lines), `sizeof(Record) = 16`.
  - `amc`: `sizeof(FItem) = 176` bytes (3 cache lines), `sizeof(Record) = 16`.

## Before vs After summary (`AMCC(ii) -flto / amc (abt)`)

Ratios `< 1.00x` mean AMCC is faster than `amc`. The 8 `(rand)` hash rows were
added in `e0f0ac7` and therefore have no pre-fix baseline entry.

| operation | 10³ before → after | 10⁴ before → after | 10⁵ before → after | 10⁶ before → after |
|---|---|---|---|---|
| Tpool Alloc (new row) | 1.97x → 1.33x | 1.80x → 1.19x | 1.22x → **0.74x** | 1.48x → **0.93x** |
| Tpool Alloc (free list) | 1.70x → 1.18x | 1.40x → **1.00x** | 1.34x → **0.99x** | 1.08x → **0.99x** |
| Tpool Delete | 0.67x → 0.70x | 0.70x → 0.72x | 0.82x → 0.71x | 0.72x → 0.71x |
| Llist Insert | 1.00x → 1.00x | 0.88x → 0.88x | 0.81x → 0.77x | 0.79x → 0.83x |
| Llist Remove | 0.95x → 1.00x | 0.90x → 0.90x | 1.00x → 0.89x | 0.76x → 0.77x |
| Llist Iter (First/Next) | 1.00x → 1.00x | 1.05x → 1.03x | 1.16x → **1.00x** | 1.04x → 1.03x |
| Tree Insert (Rbtree vs Atree) | 0.97x → 0.98x | 1.00x → 0.94x | 0.96x → **0.85x** | 0.81x → **0.76x** |
| Tree Remove (Rbtree vs Atree) | 0.52x → 0.59x | 0.42x → 0.44x | 0.31x → 0.31x | 0.19x → 0.20x |
| Tree Find (Rbtree vs Atree) | 1.45x → **0.82x** | 1.92x → **0.77x** | 2.34x → **0.79x** | 2.68x → **0.96x** |
| Tree First (Rbtree vs Atree) | 0.09x → 0.09x | 0.06x → 0.06x | 0.05x → 0.05x | 0.04x → 0.04x |
| Tree Iter (Rbtree vs Atree) | 0.71x → 0.71x | 0.68x → 0.53x | 0.87x → 0.88x | 0.97x → 0.98x |
| Thash InsertMaybe (chained) | 0.56x → 0.55x | 1.19x → **0.98x** | 2.86x → **0.74x** | 3.19x → **0.96x** |
| Thash Find hit (chained) | 0.23x → 0.47x | 1.57x → 1.96x | 3.10x → **0.67x** | 2.89x → **1.05x** |
| Thash Find miss (chained) | 1.06x → 1.74x | 1.09x → 1.21x | 1.00x → 0.90x | 1.75x → 1.13x |
| Thash Remove (chained) | 0.33x → 0.47x | 1.40x → 1.28x | 1.87x → **0.52x** | 1.48x → **0.57x** |
| Ohash InsertMaybe (vs amc Thash) | 0.48x → 0.55x | 1.56x → **0.74x** | 1.69x → **0.56x** | 1.63x → **1.05x** |
| Ohash Find hit (vs amc Thash) | 0.10x → 0.19x | 1.57x → **0.92x** | 1.25x → **0.68x** | 1.29x → 1.26x |
| Ohash Find miss (vs amc Thash) | 1.33x → 2.15x | 0.67x → 0.82x | 0.69x → 0.71x | 0.91x → 1.05x |
| Ohash Remove (vs amc Thash) | 0.29x → 0.43x | 2.52x → **0.95x** | 2.60x → **1.03x** | 2.42x → 1.29x |
| Thash InsertMaybe (rand) | (new) → **0.97x** | (new) → **0.78x** | (new) → **0.78x** | (new) → **1.00x** |
| Thash Find hit (rand) | (new) → **1.04x** | (new) → **0.96x** | (new) → **0.95x** | (new) → **1.03x** |
| Thash Find miss (rand) | (new) → 1.07x (0.99x sgl) | (new) → **1.03x** | (new) → **0.87x** | (new) → 1.07x |
| Thash Remove (rand) | (new) → **1.00x** | (new) → **0.82x** | (new) → **0.73x** | (new) → **0.60x** |
| Ohash InsertMaybe (rand, vs amc Thash) | (new) → 1.13x | (new) → **0.89x** | (new) → **0.82x** | (new) → 1.06x (1.05x sgl) |
| Ohash Find hit (rand, vs amc Thash) | (new) → **0.88x** | (new) → **0.80x** | (new) → **1.01x** | (new) → **0.95x** |
| Ohash Find miss (rand, vs amc Thash) | (new) → 1.15x | (new) → **0.81x** | (new) → **0.73x** | (new) → **0.87x** |
| Ohash Remove (rand, vs amc Thash) | (new) → 2.18x | (new) → 1.90x | (new) → 2.02x | (new) → 2.15x |
| Bheap Insert | 1.00x → **0.89x** | 1.03x → **0.96x** | 1.10x → **1.00x** | 0.99x → **0.84x** |
| Bheap RemoveFirst | 1.06x → **0.96x** | 1.02x → **0.91x** | 1.04x → **0.89x** | 0.75x → **0.66x** |
| Bheap Remove (arbitrary) | 0.95x → **0.90x** | 0.95x → **0.86x** | 0.96x → **0.81x** | 0.81x → **0.77x** |
| Tary Reserve (grow, ns/elem) | 2.67x → 2.67x\* | - → -\* | - → -\* | 8.00x → 7.80x\* |
| Tary Alloc (append) | 1.44x → **0.55x** | 1.38x → **0.50x** | 1.38x → **0.50x** | 1.38x → **0.60x** |
| Tary RemoveLast | 0.44x → 0.56x | 0.37x → 0.50x | 0.25x → 0.50x (0.25x sgl) | 0.25x → 0.50x (0.25x sgl) |
| Tary qFind (unchecked read) | 1.00x → 2.00x\* | 0.75x → 1.00x | 1.50x → **1.00x** | 1.67x → 1.43x\* |
| Tary Find (checked read) | 1.00x → 1.00x | 1.00x → 1.33x | 1.00x → 1.00x | 1.00x → 1.00x |
| XrefMaybe (5 indexes) | 0.94x → **1.01x** | 1.04x → **0.99x** | 1.37x → **0.80x** | 1.22x → **0.80x** |
| Unxref (5 indexes) | 0.67x → 0.71x | 0.63x → 0.63x | 0.64x → **0.42x** | 0.37x → **0.33x** |

(\* Deferred items; see **Deferred** below.)

## Post-fix side-by-side results (ns/op, median of 5 idle runs)

### N = 1000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 28.7 | 37.5 | 43.8 | 38.1 | 43.5 | 1.33x |
| Tpool Alloc (free list) | 2.2 | 2.2 | 2.7 | 2.6 | 2.6 | 1.18x |
| Tpool Delete | 3.3 | 3.5 | 2.5 | 2.3 | 2.3 | 0.70x |
| Llist Insert | 1.5 | 1.6 | 1.5 | 1.5 | 1.5 | 1.00x |
| Llist Remove | 1.9 | 1.9 | 2.0 | 1.9 | 1.9 | 1.00x |
| Llist Iter (First/Next) | 2.7 | 2.7 | 2.7 | 2.7 | 2.7 | 1.00x |
| Tree Insert (Rbtree vs Atree) | 52.8 | 52.8 | 52.7 | 51.7 | 52.6 | 0.98x |
| Tree Remove (Rbtree vs Atree) | 40.5 | 40.2 | 24.4 | 24.0 | 23.4 | 0.59x |
| Tree Find (Rbtree vs Atree) | 22.1 | 21.9 | 20.4 | 18.1 | 18.3 | 0.82x |
| Tree First (Rbtree vs Atree) | 2.3 | 2.3 | 0.8 | 0.2 | 0.2 | 0.09x |
| Tree Iter (Rbtree vs Atree) | 3.8 | 3.8 | 2.7 | 2.7 | 2.7 | 0.71x |
| Thash InsertMaybe (chained) | 6.2 | 6.1 | 3.1 | 3.4 | 3.1 | 0.55x |
| Thash Find hit (chained) | 9.0 | 8.9 | 3.9 | 4.2 | 4.0 | 0.47x |
| Thash Find miss (chained) | 3.4 | 3.4 | 6.3 | 5.9 | 6.3 | 1.74x |
| Thash Remove (chained) | 9.2 | 9.0 | 4.7 | 4.3 | 4.5 | 0.47x |
| Ohash InsertMaybe (vs amc Thash) | 6.2 | 6.1 | 3.2 | 3.4 | 3.2 | 0.55x |
| Ohash Find hit (vs amc Thash) | 9.0 | 8.9 | 1.8 | 1.7 | 1.7 | 0.19x |
| Ohash Find miss (vs amc Thash) | 3.4 | 3.4 | 7.4 | 7.3 | 7.3 | 2.15x |
| Ohash Remove (vs amc Thash) | 9.2 | 9.0 | 4.2 | 4.0 | 4.1 | 0.43x |
| Thash InsertMaybe (rand) | 3.9 | 3.9 | 3.5 | 3.8 | 3.4 | 0.97x |
| Thash Find hit (rand) | 5.2 | 5.6 | 5.5 | 5.4 | 5.8 | 1.04x |
| Thash Find miss (rand) | 7.4 | 7.0 | 7.2 | 7.9 | 7.3 | 1.07x |
| Thash Remove (rand) | 6.0 | 6.0 | 6.5 | 6.0 | 6.0 | 1.00x |
| Ohash InsertMaybe (rand, vs amc Thash) | 3.9 | 3.9 | 4.2 | 4.4 | 4.2 | 1.13x |
| Ohash Find hit (rand, vs amc Thash) | 5.2 | 5.6 | 4.7 | 4.6 | 4.5 | 0.88x |
| Ohash Find miss (rand, vs amc Thash) | 7.4 | 7.0 | 8.7 | 8.5 | 9.0 | 1.15x |
| Ohash Remove (rand, vs amc Thash) | 6.0 | 6.0 | 13.3 | 13.1 | 13.2 | 2.18x |
| Bheap Insert | 11.4 | 11.8 | 10.4 | 10.2 | 9.2 | 0.89x |
| Bheap RemoveFirst | 28.4 | 26.1 | 28.6 | 27.3 | 28.6 | 0.96x |
| Bheap Remove (arbitrary) | 20.0 | 19.8 | 18.7 | 18.0 | 17.3 | 0.90x |
| Tary Reserve (grow, ns/elem) | 0.3 | 0.3 | 0.8 | 0.8 | 0.8 | 2.67x |
| Tary Alloc (append) | 1.1 | 1.1 | 1.1 | 0.6 | 0.6 | 0.55x |
| Tary RemoveLast | 0.9 | 0.9 | 1.0 | 0.5 | 0.4 | 0.56x |
| Tary qFind (unchecked read) | 0.1 | 0.1 | 0.8 | 0.2 | 0.2 | 2.00x |
| Tary Find (checked read) | 0.3 | 0.3 | 1.0 | 0.3 | 0.3 | 1.00x |
| XrefMaybe (5 indexes) | 68.0 | 68.7 | 70.7 | 68.8 | 70.7 | 1.01x |
| Unxref (5 indexes) | 65.7 | 65.8 | 47.1 | 46.8 | 47.1 | 0.71x |

### N = 10000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 32.9 | 29.4 | 38.8 | 39.3 | 39.6 | 1.19x |
| Tpool Alloc (free list) | 3.9 | 3.9 | 4.0 | 3.9 | 4.0 | 1.00x |
| Tpool Delete | 4.3 | 4.5 | 3.3 | 3.1 | 3.1 | 0.72x |
| Llist Insert | 1.7 | 1.7 | 1.7 | 1.5 | 1.5 | 0.88x |
| Llist Remove | 2.0 | 2.0 | 2.2 | 1.8 | 1.8 | 0.90x |
| Llist Iter (First/Next) | 3.9 | 3.9 | 3.9 | 4.0 | 4.0 | 1.03x |
| Tree Insert (Rbtree vs Atree) | 96.0 | 97.1 | 95.4 | 90.1 | 93.6 | 0.94x |
| Tree Remove (Rbtree vs Atree) | 69.7 | 69.4 | 31.9 | 30.8 | 30.5 | 0.44x |
| Tree Find (Rbtree vs Atree) | 37.1 | 36.6 | 31.1 | 28.4 | 28.6 | 0.77x |
| Tree First (Rbtree vs Atree) | 3.3 | 3.4 | 0.8 | 0.2 | 0.2 | 0.06x |
| Tree Iter (Rbtree vs Atree) | 7.5 | 7.6 | 4.1 | 4.0 | 4.0 | 0.53x |
| Thash InsertMaybe (chained) | 5.7 | 5.7 | 7.5 | 5.6 | 6.6 | 0.98x |
| Thash Find hit (chained) | 2.4 | 2.4 | 4.3 | 4.7 | 4.4 | 1.96x |
| Thash Find miss (chained) | 5.6 | 5.6 | 7.2 | 6.8 | 7.2 | 1.21x |
| Thash Remove (chained) | 4.3 | 4.2 | 6.2 | 5.5 | 5.6 | 1.28x |
| Ohash InsertMaybe (vs amc Thash) | 5.7 | 5.7 | 3.8 | 4.2 | 3.8 | 0.74x |
| Ohash Find hit (vs amc Thash) | 2.4 | 2.4 | 2.2 | 2.2 | 2.2 | 0.92x |
| Ohash Find miss (vs amc Thash) | 5.6 | 5.6 | 4.6 | 4.6 | 4.4 | 0.82x |
| Ohash Remove (vs amc Thash) | 4.3 | 4.2 | 4.8 | 4.1 | 4.2 | 0.95x |
| Thash InsertMaybe (rand) | 7.4 | 7.2 | 6.0 | 5.8 | 5.6 | 0.78x |
| Thash Find hit (rand) | 4.6 | 4.8 | 4.4 | 4.4 | 4.6 | 0.96x |
| Thash Find miss (rand) | 6.9 | 6.6 | 6.8 | 7.1 | 6.8 | 1.03x |
| Thash Remove (rand) | 6.7 | 6.6 | 6.2 | 5.5 | 5.4 | 0.82x |
| Ohash InsertMaybe (rand, vs amc Thash) | 7.4 | 7.2 | 6.6 | 6.6 | 6.5 | 0.89x |
| Ohash Find hit (rand, vs amc Thash) | 4.6 | 4.8 | 3.7 | 3.7 | 3.7 | 0.80x |
| Ohash Find miss (rand, vs amc Thash) | 6.9 | 6.6 | 5.6 | 5.6 | 5.7 | 0.81x |
| Ohash Remove (rand, vs amc Thash) | 6.7 | 6.6 | 13.1 | 12.7 | 12.5 | 1.90x |
| Bheap Insert | 11.8 | 12.2 | 11.4 | 11.3 | 10.0 | 0.96x |
| Bheap RemoveFirst | 53.7 | 50.3 | 50.1 | 49.0 | 52.4 | 0.91x |
| Bheap Remove (arbitrary) | 26.1 | 26.0 | 23.5 | 22.5 | 21.7 | 0.86x |
| Tary Reserve (grow, ns/elem) | 0.0 | 0.0 | 0.6 | 0.6 | 0.6 | - |
| Tary Alloc (append) | 1.0 | 1.0 | 1.0 | 0.5 | 0.5 | 0.50x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.4 | 0.2 | 0.50x |
| Tary qFind (unchecked read) | 0.3 | 0.3 | 0.8 | 0.3 | 0.3 | 1.00x |
| Tary Find (checked read) | 0.3 | 0.3 | 1.0 | 0.4 | 0.4 | 1.33x |
| XrefMaybe (5 indexes) | 119.3 | 120.9 | 123.6 | 117.6 | 122.5 | 0.99x |
| Unxref (5 indexes) | 102.3 | 102.9 | 65.7 | 64.0 | 65.3 | 0.63x |

### N = 100000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 34.8 | 25.1 | 24.8 | 25.9 | 25.6 | 0.74x |
| Tpool Alloc (free list) | 13.3 | 14.1 | 13.3 | 13.2 | 13.1 | 0.99x |
| Tpool Delete | 15.5 | 17.4 | 11.9 | 11.0 | 10.8 | 0.71x |
| Llist Insert | 2.6 | 2.6 | 2.6 | 2.0 | 2.0 | 0.77x |
| Llist Remove | 3.7 | 3.8 | 4.1 | 3.3 | 3.3 | 0.89x |
| Llist Iter (First/Next) | 11.4 | 11.4 | 11.4 | 11.4 | 11.3 | 1.00x |
| Tree Insert (Rbtree vs Atree) | 232.0 | 235.5 | 201.1 | 197.6 | 199.2 | 0.85x |
| Tree Remove (Rbtree vs Atree) | 171.8 | 176.0 | 55.8 | 53.2 | 53.9 | 0.31x |
| Tree Find (Rbtree vs Atree) | 69.2 | 69.3 | 58.4 | 54.5 | 55.2 | 0.79x |
| Tree First (Rbtree vs Atree) | 4.0 | 4.2 | 0.8 | 0.2 | 0.2 | 0.05x |
| Tree Iter (Rbtree vs Atree) | 19.0 | 18.7 | 16.7 | 16.8 | 17.5 | 0.88x |
| Thash InsertMaybe (chained) | 17.0 | 17.4 | 12.4 | 12.5 | 12.4 | 0.74x |
| Thash Find hit (chained) | 9.1 | 8.3 | 6.1 | 6.1 | 6.2 | 0.67x |
| Thash Find miss (chained) | 9.6 | 9.4 | 9.0 | 8.6 | 9.0 | 0.90x |
| Thash Remove (chained) | 13.2 | 13.3 | 8.9 | 6.9 | 7.0 | 0.52x |
| Ohash InsertMaybe (vs amc Thash) | 17.0 | 17.4 | 9.4 | 9.5 | 9.3 | 0.56x |
| Ohash Find hit (vs amc Thash) | 9.1 | 8.3 | 6.3 | 6.2 | 6.3 | 0.68x |
| Ohash Find miss (vs amc Thash) | 9.6 | 9.4 | 6.8 | 6.8 | 6.7 | 0.71x |
| Ohash Remove (vs amc Thash) | 13.2 | 13.3 | 15.0 | 13.6 | 13.8 | 1.03x |
| Thash InsertMaybe (rand) | 21.4 | 21.2 | 16.2 | 16.6 | 15.7 | 0.78x |
| Thash Find hit (rand) | 8.1 | 8.6 | 7.5 | 7.7 | 7.9 | 0.95x |
| Thash Find miss (rand) | 11.5 | 10.7 | 9.6 | 10.0 | 9.4 | 0.87x |
| Thash Remove (rand) | 13.6 | 13.7 | 11.9 | 9.9 | 9.9 | 0.73x |
| Ohash InsertMaybe (rand, vs amc Thash) | 21.4 | 21.2 | 17.3 | 17.5 | 17.1 | 0.82x |
| Ohash Find hit (rand, vs amc Thash) | 8.1 | 8.6 | 7.9 | 8.2 | 7.9 | 1.01x |
| Ohash Find miss (rand, vs amc Thash) | 11.5 | 10.7 | 8.5 | 8.4 | 8.7 | 0.73x |
| Ohash Remove (rand, vs amc Thash) | 13.6 | 13.7 | 28.4 | 27.5 | 27.0 | 2.02x |
| Bheap Insert | 13.6 | 14.2 | 13.9 | 13.6 | 11.6 | 1.00x |
| Bheap RemoveFirst | 97.2 | 93.6 | 88.5 | 86.9 | 89.0 | 0.89x |
| Bheap Remove (arbitrary) | 41.2 | 41.7 | 34.9 | 33.4 | 32.2 | 0.81x |
| Tary Reserve (grow, ns/elem) | 0.0 | 0.0 | 1.4 | 1.4 | 1.3 | - |
| Tary Alloc (append) | 1.0 | 1.0 | 1.0 | 0.5 | 0.5 | 0.50x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.4 | 0.2 | 0.50x |
| Tary qFind (unchecked read) | 0.4 | 0.4 | 0.8 | 0.4 | 0.4 | 1.00x |
| Tary Find (checked read) | 0.5 | 0.5 | 1.0 | 0.5 | 0.5 | 1.00x |
| XrefMaybe (5 indexes) | 351.8 | 352.6 | 296.3 | 281.0 | 287.3 | 0.80x |
| Unxref (5 indexes) | 326.0 | 324.0 | 145.8 | 138.2 | 143.1 | 0.42x |

### N = 1000000

| operation | amc (abt) | amc (match) | AMCC (i) sep | AMCC (ii) -flto | AMCC (iii) single | AMCC(ii)/amc |
|---|---:|---:|---:|---:|---:|---:|
| Tpool Alloc (new row) | 28.6 | 26.1 | 26.3 | 26.6 | 26.5 | 0.93x |
| Tpool Alloc (free list) | 86.5 | 88.1 | 89.0 | 85.9 | 87.3 | 0.99x |
| Tpool Delete | 45.6 | 46.2 | 34.8 | 32.5 | 32.4 | 0.71x |
| Llist Insert | 16.6 | 17.6 | 17.4 | 13.8 | 13.6 | 0.83x |
| Llist Remove | 27.7 | 28.0 | 28.5 | 21.2 | 21.2 | 0.77x |
| Llist Iter (First/Next) | 102.5 | 102.1 | 106.0 | 106.0 | 106.1 | 1.03x |
| Tree Insert (Rbtree vs Atree) | 1127.7 | 1123.2 | 870.7 | 860.9 | 868.0 | 0.76x |
| Tree Remove (Rbtree vs Atree) | 806.3 | 804.0 | 169.9 | 161.3 | 165.5 | 0.20x |
| Tree Find (Rbtree vs Atree) | 247.5 | 256.2 | 243.5 | 238.0 | 239.0 | 0.96x |
| Tree First (Rbtree vs Atree) | 5.0 | 5.2 | 0.8 | 0.2 | 0.2 | 0.04x |
| Tree Iter (Rbtree vs Atree) | 120.2 | 120.8 | 118.0 | 117.7 | 118.2 | 0.98x |
| Thash InsertMaybe (chained) | 51.1 | 51.0 | 47.6 | 49.1 | 47.8 | 0.96x |
| Thash Find hit (chained) | 22.0 | 22.3 | 23.4 | 23.2 | 23.5 | 1.05x |
| Thash Find miss (chained) | 19.0 | 19.0 | 22.3 | 21.5 | 22.4 | 1.13x |
| Thash Remove (chained) | 44.9 | 44.3 | 39.3 | 25.5 | 25.8 | 0.57x |
| Ohash InsertMaybe (vs amc Thash) | 51.1 | 51.0 | 51.5 | 53.4 | 52.0 | 1.05x |
| Ohash Find hit (vs amc Thash) | 22.0 | 22.3 | 27.6 | 27.7 | 27.7 | 1.26x |
| Ohash Find miss (vs amc Thash) | 19.0 | 19.0 | 20.2 | 20.0 | 20.1 | 1.05x |
| Ohash Remove (vs amc Thash) | 44.9 | 44.3 | 63.3 | 58.0 | 57.3 | 1.29x |
| Thash InsertMaybe (rand) | 71.8 | 71.5 | 70.2 | 71.9 | 70.2 | 1.00x |
| Thash Find hit (rand) | 31.9 | 32.1 | 33.1 | 32.8 | 33.0 | 1.03x |
| Thash Find miss (rand) | 28.2 | 24.6 | 30.3 | 30.1 | 30.3 | 1.07x |
| Thash Remove (rand) | 53.5 | 54.2 | 47.6 | 32.3 | 32.6 | 0.60x |
| Ohash InsertMaybe (rand, vs amc Thash) | 71.8 | 71.5 | 74.7 | 75.9 | 75.2 | 1.06x |
| Ohash Find hit (rand, vs amc Thash) | 31.9 | 32.1 | 30.3 | 30.2 | 30.3 | 0.95x |
| Ohash Find miss (rand, vs amc Thash) | 28.2 | 24.6 | 24.7 | 24.4 | 24.8 | 0.87x |
| Ohash Remove (rand, vs amc Thash) | 53.5 | 54.2 | 116.3 | 115.0 | 114.8 | 2.15x |
| Bheap Insert | 41.2 | 42.5 | 35.0 | 34.8 | 29.0 | 0.84x |
| Bheap RemoveFirst | 453.1 | 446.2 | 301.1 | 300.2 | 300.9 | 0.66x |
| Bheap Remove (arbitrary) | 138.5 | 138.8 | 112.4 | 106.4 | 98.3 | 0.77x |
| Tary Reserve (grow, ns/elem) | 1.0 | 1.0 | 7.9 | 7.8 | 7.8 | 7.80x |
| Tary Alloc (append) | 1.0 | 1.0 | 1.0 | 0.6 | 0.6 | 0.60x |
| Tary RemoveLast | 0.8 | 0.8 | 0.8 | 0.4 | 0.2 | 0.50x |
| Tary qFind (unchecked read) | 2.1 | 2.1 | 4.9 | 3.0 | 3.1 | 1.43x |
| Tary Find (checked read) | 2.9 | 2.9 | 4.6 | 2.9 | 2.8 | 1.00x |
| XrefMaybe (5 indexes) | 1228.0 | 1228.0 | 980.8 | 987.2 | 978.9 | 0.80x |
| Unxref (5 indexes) | 965.0 | 971.0 | 330.4 | 316.4 | 323.1 | 0.33x |

## Performance fixes applied

1. **Hash function (`e0f0ac7`).** Replaced `Thash.hashExpr` (shared by `Ohash`)
   with `bswap32(hi32((x ^ (x >> 33)) * 0xBF58476D1CE4E5B9))` in pure CSubset
   (Stafford Mix13 multiplier; GCC compiles the byte swap to a single `bswap`
   instruction). Eliminated the Fibonacci power-of-two resonance that caused
   2.98–3.90 average probes per lookup at 10⁵–10⁶; added 8 random-key hash rows
   to both drivers.
2. **Inline capacity guards (`ac3f991`).** Guarded `Reserve(1)` inline before
   calling it in `Thash` (`InsertMaybe` unique and non-unique), `Ohash`
   (`InsertMaybe`), `Tary` (`Alloc`), `Bheap` (`Insert`), and `Ptrary` /
   `PtraryHeap` (`Append`), and guarded `AbsReserve` inline inside `Reserve` for
   `Thash`, `Ohash`, and `Tary`. Reduced `AbsReserve` calls in the 10⁶ profile
   from 10M to 39; cut `Tary Alloc` from `1.38x–1.44x` to `0.50x–0.60x`.
3. **Branchless `Rbtree.LowerBound` (`8fdf31a`).** Rewrote `Rbtree.lowerBoundDef`
   as a single-pointer conditional descent (`side = (cur->key < k) ? cur->right :
   cur->left`) with an O(1) finish via the threaded `rb_next` link when `cur->key
   < k`. GCC 13.3 compiles the descent to a 5-instruction branchless `cmovnb`
   loop, cutting `Tree Find` from `1.45x–2.68x` to `0.77x–0.96x` across all
   sizes.
4. **Row layout packing and key/link co-location (`fa05385`).** Added
   `packRowStructs` in `Amcc/Gen/Schema.lean`:
   - **How wire/file-layout ctypes are distinguished (`pinnedCtypes`).** A ctype
     keeps its exact unaltered field layout if it is: (1) the root ctype
     (`full.root`), (2) an ssim record (`dmmeta.cfmt`), (3) a length-framed
     message (`dmmeta.lenfld`, has an `Opt` field, or is an `Opt` target), (4) a
     Kafka wire codec (`dmmeta.ckafka`, `dmmeta.fkafka`), (5) carries any
     byte-oriented field (`Varlen`, `Fbuf`, `Smallstr`, `Opt`), or (6)
     transitively embedded by value (`Val`, `Base`, `Inlary`, `Varlen`) inside
     any of (1)–(5). Additionally, structs that receive no generated
     `elemFields` (plain value structs like `Record`, cursor structs, `Ohash`
     slot structs) keep their exact field order.
   - **Non-pinned row structs.** Schema-declared fields keep their exact
     declared relative order. Keyed indexes (`Rbtree`, `Thash`, `Ohash`, `Bheap`)
     anchor their hot search/link fields directly after their key field;
     xref-driven `Llist`s anchor `next`/`prev` after their `via` up-pointer or
     single-field `inscond`. Generated `bool` membership/color flags are packed
     into natural alignment gaps closest to their companion index fields (same
     64-byte cache line first).
   - **Effect on `Item`.** `sizeof(Item)` shrank from `232 B` (4 CL) to `176 B`
     (3 CL, identical to `amc`'s `FItem`), putting each index's hot search fields
     and membership flag into one cache line.
5. **Runtime allocator lookup and row zeroing (`9987dd4`).** In
   `runtime/amcc_alloc.h`, added a direct-indexed `fast[size >> 3]` table
   (skipping the per-call heap readiness check and linear pool-table scan for
   8-byte-aligned row sizes below 4096 B) and replaced `memset(r, 0, size)` on
   row allocations (`size <= 1024`) with a 64-byte chunked `memset` loop
   (`amcc_zero_row`), causing GCC to emit 11 straight SSE `movups %xmm0` stores
   instead of `rep stosq` (~8 ns saved per fresh row). `Tpool Alloc (new row)`
   dropped to `0.74x` at 10⁵ and `0.93x` at 10⁶. Chunked free-list refill in
   `Tpool` was benchmarked directly (`malloc(16 KB)` + free-list link + clear on
   pop) and measured slower (`73.5 / 71.3 / 58.6 / 44.8 ns/row`) because it
   writes each fresh row twice (or three times with zeroed `amcc_alloc_n`), so
   only the runtime-only change was kept.

## Struct layout comparison (`Item` vs `FItem`, post-fix)

| field | AMCC before (232 B) | AMCC after (176 B) | `amc` `FItem` (176 B) |
|---|---:|---:|---:|
| `id` (hash key) | 0 (CL 0) | 0 (CL 0) | 96 (CL 1) |
| `ind_item_next` / `hashval` / `in` | 112 / 120 / 124 (CL 1) | 8 / 16 / 25 (CL 0) | 16 / 24 (CL 0) |
| `ind_oitem_hashval` / `in` | 128 / 132 (CL 2) | 20 / 26 (CL 0) | *(not in `amc`)* |
| `qty` (tree key) | 24 (CL 0) | 40 (CL 0) | 120 (CL 1) |
| `rb_item_left` / `right` / `is_red` / `in` | 168 / 176 / 192 / 216 (CL 2–3) | 48 / 56 / 27 / 28 (CL 0) | `left` 64 / `right` 72 / `depth` 80 (CL 1) |
| `deadline` (bheap key) | 32 (CL 0) | 64 (CL 1) | 128 (CL 2) |
| `bh_item_idx` / `in` | 156 / 160 (CL 2) | 72 / 79 (CL 1) | 48 (CL 0) |
| `parked` / `zd_parked_in` / `next` / `prev` | 40 (CL 0) / 152 / 136 / 144 (CL 2) | 76 / 78 / 80 / 88 (CL 1) | 32 / 40 (CL 0) |
| `p_bucket` / `bucket_zd_item_next` / `prev` / `in` | 48 (CL 0) / 64 / 72 / 80 (CL 1) | 96 / 104 / 112 / 77 (CL 1) | — |
| `rb_item_up` / `next` / `prev` | 184 / 200 / 208 (CL 2–3) | 144 / 152 / 160 (CL 2) | `up` 56 (CL 0) |
| `item_pool_next` | 224 (CL 3) | 168 (CL 2) | 88 (CL 1) |

## Post-fix `gprof` flat profiles at 10⁶ rows

Both profiles run the full workload in one process with `-O3 -msse4.2 -pg`
(AMCC's workload also runs the 8 `Ohash` benchmarks, totaling ~0.83–0.89 s;
`amc` does not).

- **AMCC (single TU, 7.06 s total including `Ohash`, ~6.23 s on the shared workload):**
  `Root_rb_item_InsertImpl` 21.4% (1.51 s), `tree` 16.4% (1.16 s),
  `amcc_free_n`\* 8.5% (0.60 s), `Root_rb_item_InsertFixup` 6.8% (0.48 s),
  `Root_rb_item_TreeRemove` 5.5% (0.39 s), `Root_ind_item_Find` 4.5% (0.32 s),
  `Root_rb_item_RemoveFixup` 4.3% (0.30 s), `Root_ind_item_InsertMaybe` 3.4%
  (0.24 s), `Root_item_pool_AllocMaybe` 3.0% (0.21 s), `Item_XrefMaybe` 2.8%
  (0.20 s). `Root_ind_item_AbsReserve` (19 calls) and `Root_ind_oitem_AbsReserve`
  (20 calls) account for 0.02 s combined.
- **AMCC (separate TUs, 7.62 s total including `Ohash`, ~6.73 s shared):**
  `Root_rb_item_Find` dropped from 0.70 s (baseline) to 0.33 s (matching `amc`'s
  `tr_item_FirstGe` at 0.34 s).
- **`amc` (9.04 s total, shared workload only):**
  `tr_item_Rebalance` 32.0% (2.89 s, 79.8M calls), `tr_item_Remove` 20.0%
  (1.81 s), `FItem_Uninit` 5.0% (0.46 s), `bh_item_RemoveFirst` 5.0% (0.45 s),
  `bh_item_Remove` 4.9% (0.44 s), `item_pool_XrefMaybe` 4.4% (0.40 s),
  `ind_item_InsertMaybe` 3.9% (0.35 s), `tr_item_FirstGe` 3.8% (0.34 s).

\* `gprof` local-symbol attribution artifact: `amcc_free_n` is called ~60 times,
but GCC places local `.part.0` clones immediately after `static inline
amcc_free_n` in `.text`, and `gprof` folds their samples into `amcc_free_n`.

## Remaining rows above 1.05x (excluding deferred items)

- **`Tpool Alloc (new row)` at 10³ (1.33x: 38.1 vs 28.7 ns) and 10⁴ (1.19x: 39.3 vs 32.9 ns); faster at 10⁵ (0.74x) and 10⁶ (0.93x).**
  `round1_bench.c` calls `tpool()` cold at process start, so the first batch
  pays one-time `tlsf_init`, first `malloc(1 MiB)` (`mmap`), minor page faults,
  and CPU turbo ramp-up (~9 µs at 10³, ~64 µs at 10⁴). On the `amc` side,
  `algo_lib::Init()` runs before `bench_tpool()`, pre-warming the core and
  `MAP_POPULATE`ing a 2 MB region before `t0`. Note AMCC matches or beats
  `amc (match)` at 10³ (`38.1` vs `37.5 ns`), 10⁵ (`25.9` vs `25.1 ns`), and
  10⁶ (`26.6` vs `26.1 ns`).
- **`Tpool Alloc (free list)` at 10³ (1.18x: 2.6 vs 2.2 ns, +0.4 ns); `1.00x / 0.99x / 0.99x` at 10⁴–10⁶.**
  CSubset's row semantics require clearing all 176 B of a recycled row (11
  `movups` + 4 `movq` stores in `zeroAt`), whereas `amc` leaves payload fields
  unzeroed on recycle.
- **Sequential-key `Thash` / `Ohash` quirks (`Thash Find hit` 1.96x and `Thash Remove` 1.28x at 10⁴; `Thash Find miss` 1.74x / 1.21x / 1.13x at 10³ / 10⁴ / 10⁶; `Ohash Find miss` 2.15x at 10³; `Ohash Find hit` 1.26x and `Ohash Remove` 1.29x at 10⁶).**
  `amc` hashes with hardware `_mm_crc32_u64(0, key)` (1-cycle SSE4.2
  instruction). On sequential keys `1..N`, CRC32C exhibits strong algebraic
  artifacts: at 10³ (`buckets = 1024`) all 1000 keys land in only 256 buckets
  (75% empty buckets → artificially fast 3.4 ns miss and slow 9.0 ns hit),
  whereas at 10⁴ (`buckets = 16384`) CRC32C happens to be nearly collision-free
  on `1..10000` (2.4 ns hit vs 4.6 ns on random keys). AMCC's pure-CSubset
  Stafford Mix13 + `bswap32` hash spreads sequential and random keys uniformly.
- **`Thash Find miss (rand)` at 10⁶ (1.07x: 30.1 vs 28.2 ns, +1.9 ns; `0.99x` single-TU at 10³, `1.03x` at 10⁴, `0.87x` at 10⁵).**
  Reflects the ~3-cycle latency difference between pure-CSubset Mix13+`bswap32`
  and hardware `crc32q`, plus dTLB pressure on the 16 MB bucket array (see
  Deferred: huge-page alignment).
- **`Ohash` (rand) vs `amc` chained `Thash`: `Ohash Remove (rand)` (2.18x / 1.90x / 2.02x / 2.15x), `Ohash InsertMaybe (rand)` at 10³ (1.13x; `1.05x` single-TU at 10⁶), `Ohash Find miss (rand)` at 10³ (1.15x; `0.81x / 0.73x / 0.87x` at 10⁴–10⁶).**
  `Ohash` has no `amc` counterpart. Open-addressing backward-shift deletion
  inherently scans and shifts a probe cluster (reading `row->hashval` on shifted
  entries) versus O(1) singly-linked-list unlink in chained `Thash`, trading
  slower deletion for faster `Ohash Find hit (rand)` (`0.88x / 0.80x / 1.01x /
  0.95x`) and `Ohash Find miss (rand)` (`0.81x / 0.73x / 0.87x` at 10⁴–10⁶).
  For deletion-heavy workloads, AMCC's chained `Thash Remove (rand)` beats
  `amc` across all sizes (`1.00x / 0.82x / 0.73x / 0.60x`).
- **`Tary Find (checked read)` at 10⁴ (1.33x: 0.4 vs 0.3 ns, +0.1 ns; `1.00x` at 10³, 10⁵, 10⁶).**
  0.1 ns measurement granularity at 300 ps/op.

## Deferred

The following items are intentionally deferred from this freeze:

1. **`realloc` primitive for `Tary Reserve`.**
   - *Measured cost:* `0.8 vs 0.3 ns/elem` (`2.67x`) at 10³, `0.6 vs 0.0 ns/elem`
     at 10⁴, `1.4 vs 0.0 ns/elem` at 10⁵, and `7.8 vs 1.0 ns/elem` (`7.80x`) at
     10⁶.
   - *Reason:* Requires a language-wide `realloc` primitive across `CSubset`,
     `CSem`, `CCompileProof`, `runtime/amcc_alloc.h`, and `valloc` (`tlsf_realloc`
     + `mremap`), while `Tary Reserve` is paid once at setup rather than per
     steady-state operation (`Tary Alloc` is `0.50x–0.60x` of `amc`).
2. **Huge-page alignment and `cold`/`noinline` compiler hints.**
   - *Measured cost:* `Tary qFind` at 10⁶ is `3.0 vs 2.1 ns` (`1.43x`, +0.9 ns;
     `1.00x` at 10⁴–10⁵; `0.2 vs 0.1 ns` clock-granularity noise at 10³) due to
     dTLB pressure across 4,096 4 KB pages on the 16 MB `Record` array compared
     with `amc`'s 2 MB `MAP_POPULATE` regions; also contributes ~1–2 ns to
     10⁶ `Thash Find miss (rand)` (`30.1 vs 28.2 ns`, `1.07x`). `Bheap Insert`
     in `-flto` (`13.6 ns` at 10⁵, `34.8 ns` at 10⁶) is 2–6 ns slower than
     single-TU (`11.6 ns`, `29.0 ns`) because GCC does not inline the fast path
     across `-flto` without `cold`/`noinline` hints on `Reserve` (though `-flto`
     already beats or matches `amc` at every size: `0.89x / 0.96x / 1.00x / 0.84x`).
   - *Reason:* Platform-specific `mmap`/`madvise` huge-page allocation belongs
     in a client-supplied `amcc_region`, not the portable ISO C17 generator;
     compiler-specific `__attribute__((cold/noinline))` hints are outside ISO C17
     and the CSubset printer/parser round-trip.
3. **`-flto`-only `XrefMaybe` inlining difference.**
   - *Measured cost:* In the pre-fix baseline, `-flto` over-inlined
     `Root_rb_item_InsertImpl` into `Item_XrefMaybe` at 10⁶ (`1482.5 ns`,
     `1.22x` vs `1154.0 ns` single-TU). After Fixes 1–4, `XrefMaybe` in `-flto`
     is **`987.2 ns` (`0.80x` faster than `amc`'s `1228.0 ns`)**, leaving only
     an `8.3 ns` (0.8%) residual difference against single-TU (`978.9 ns`).
   - *Reason:* Already 20% faster than `amc` at 10⁵–10⁶; eliminating the tiny
     residual `-flto` vs single-TU difference would require `noinline` hints
     (deferred above).

## Baseline (pre-fix `7541432`) reference numbers (`AMCC(ii) -flto` vs `amc (abt)`)

Preserved from the pre-fix 5-rep idle run (`sizeof(Item) = 232 B`; random-key
hash rows were added afterward in `e0f0ac7`):

| operation | 10³ (amc / AMCC) | 10⁴ (amc / AMCC) | 10⁵ (amc / AMCC) | 10⁶ (amc / AMCC) |
|---|---:|---:|---:|---:|
| Tpool Alloc (new row) | 28.9 / 57.0 | 33.8 / 60.8 | 34.1 / 41.5 | 28.5 / 42.2 |
| Tpool Alloc (free list) | 2.3 / 3.9 | 4.0 / 5.6 | 14.1 / 18.9 | 86.6 / 93.2 |
| Tpool Delete | 3.3 / 2.2 | 4.4 / 3.1 | 15.7 / 12.8 | 46.4 / 33.5 |
| Llist Insert | 1.5 / 1.5 | 1.7 / 1.5 | 2.6 / 2.1 | 17.6 / 13.9 |
| Llist Remove | 1.9 / 1.8 | 2.0 / 1.8 | 3.6 / 3.6 | 28.2 / 21.4 |
| Llist Iter (First/Next) | 2.7 / 2.7 | 3.9 / 4.1 | 11.3 / 13.1 | 102.5 / 106.5 |
| Tree Insert (Rbtree vs Atree) | 54.5 / 52.9 | 97.2 / 97.2 | 231.5 / 221.3 | 1127.6 / 913.4 |
| Tree Remove (Rbtree vs Atree) | 43.0 / 22.5 | 70.0 / 29.4 | 169.8 / 52.0 | 807.6 / 150.6 |
| Tree Find (Rbtree vs Atree) | 22.2 / 32.1 | 37.0 / 71.1 | 71.2 / 166.6 | 269.7 / 722.2 |
| Tree First (Rbtree vs Atree) | 2.3 / 0.2 | 3.3 / 0.2 | 4.0 / 0.2 | 5.0 / 0.2 |
| Tree Iter (Rbtree vs Atree) | 3.8 / 2.7 | 6.3 / 4.3 | 18.6 / 16.1 | 121.8 / 117.6 |
| Thash InsertMaybe (chained) | 6.2 / 3.5 | 5.7 / 6.8 | 17.5 / 50.0 | 51.4 / 164.0 |
| Thash Find hit (chained) | 8.8 / 2.0 | 2.3 / 3.6 | 8.3 / 25.7 | 22.0 / 63.6 |
| Thash Find miss (chained) | 3.3 / 3.5 | 5.5 / 6.0 | 9.3 / 9.3 | 19.4 / 33.9 |
| Thash Remove (chained) | 9.4 / 3.1 | 4.2 / 5.9 | 13.4 / 25.0 | 44.5 / 65.9 |
| Ohash InsertMaybe (vs amc Thash) | 6.2 / 3.0 | 5.7 / 8.9 | 17.5 / 29.5 | 51.4 / 83.6 |
| Ohash Find hit (vs amc Thash) | 8.8 / 0.9 | 2.3 / 3.6 | 8.3 / 10.4 | 22.0 / 28.4 |
| Ohash Find miss (vs amc Thash) | 3.3 / 4.4 | 5.5 / 3.7 | 9.3 / 6.4 | 19.4 / 17.6 |
| Ohash Remove (vs amc Thash) | 9.4 / 2.7 | 4.2 / 10.6 | 13.4 / 34.9 | 44.5 / 107.8 |
| Bheap Insert | 11.3 / 11.3 | 11.6 / 12.0 | 13.5 / 14.8 | 41.0 / 40.7 |
| Bheap RemoveFirst | 27.3 / 28.9 | 52.4 / 53.4 | 94.5 / 98.6 | 446.5 / 334.5 |
| Bheap Remove (arbitrary) | 19.5 / 18.6 | 25.8 / 24.6 | 40.9 / 39.2 | 138.6 / 112.2 |
| Tary Reserve (grow, ns/elem) | 0.3 / 0.8 | 0.0 / 0.6 | 0.0 / 1.5 | 1.0 / 8.0 |
| Tary Alloc (append) | 0.9 / 1.3 | 0.8 / 1.1 | 0.8 / 1.1 | 0.8 / 1.1 |
| Tary RemoveLast | 0.9 / 0.4 | 0.8 / 0.3 | 0.8 / 0.2 | 0.8 / 0.2 |
| Tary qFind (unchecked read) | 0.2 / 0.2 | 0.4 / 0.3 | 0.4 / 0.6 | 2.1 / 3.5 |
| Tary Find (checked read) | 0.3 / 0.3 | 0.3 / 0.3 | 0.5 / 0.5 | 2.9 / 2.9 |
| XrefMaybe (5 indexes) | 70.1 / 66.0 | 121.8 / 126.4 | 352.1 / 483.0 | 1213.9 / 1482.5 |
| Unxref (5 indexes) | 67.4 / 45.0 | 103.0 / 65.1 | 324.0 / 208.7 | 962.7 / 354.1 |
