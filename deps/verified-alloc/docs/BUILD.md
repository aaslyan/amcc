# Building and testing

```
cmake -S . -B build -DCMAKE_BUILD_TYPE=RelWithDebInfo     # -O2; Debug is -O0
cmake --build build -j8
ctest --test-dir build -LE bench                          # tests only
ctest --test-dir build -L bench                           # benchmarks (build/run check)
```

Options: `-DVA_SANITIZE=ON` (ASan + UBSan, `-fno-sanitize-recover=all`),
`-DVA_SANITIZERS=undefined` (choose the list), `-DVA_WERROR=OFF`.

Targets:

- `smoke` (tests/smoke.c) and `compat_headers` (tests/compat_headers.cpp):
  our code, built with `-Wall -Wextra -Werror`.
- `<name>_orig`: the reference tests and benchmarks, unchanged, against
  `reference/tlsf-allocator/include`.
- `<name>_compat`: the same sources against `compat/` (alloc.h underneath).
  Reference sources get `-Wall -Wextra` without `-Werror` (they have
  warnings: ctor-init order in pool.hpp, an enum/int conditional in
  tlsf.hpp, unused variables in benchmark_pool.cpp).

Notes:

- Apple clang's ASan hangs on some Macs even for an empty program; use
  Homebrew LLVM (`-DCMAKE_CXX_COMPILER=/opt/homebrew/opt/llvm/bin/clang++`
  with `-DCMAKE_EXE_LINKER_FLAGS="-L/opt/homebrew/opt/llvm/lib/c++
  -Wl,-rpath,/opt/homebrew/opt/llvm/lib/c++"`) or UBSan only.
- Under sanitizers `test_stl_extensive_orig` fails: the basis allocates
  with 4-byte alignment and then stores 8-byte-aligned block headers there
  (DESIGN section 9.1). The `_compat` build passes.

## Stress and fault injection (phase 4)

Two C tests, built with `-Wall -Wextra -Werror` and labelled `stress`:

- `stress` (tests/stress.c): long random streams over a growing heap with
  six pools (five on the heap, one on `aligned_alloc`), then over one fixed
  4 MiB region with no source, where allocation runs out. Covers alloc, free,
  realloc-style moves, pool alloc/free/reserve/destroy, sizes 1 B to 1 MiB and
  alignments 1 to 4096. Checks:
  - fill patterns, no overlap between live blocks and rows, alignment, and the
    documented API results;
  - a full walk of the heap every 5000 operations (headers, flags,
    coalescing, free lists, bitmaps);
  - at the end, every region is a single free block again.
  Usage: `stress [OPS [SEED]]`.
- `fault` (tests/fault.c): failures injected through the existing hooks
  only, the heap's region source and the pool's chunk source. Modes: fail the
  N-th call (N = 1..40), fail from the N-th call on, fail every k-th, fail at
  random (10/50/90%), always fail, fail past a byte budget, and a source whose
  regions are off 16-byte alignment. It checks:
  - allocation fails only when the source failed;
  - the heap and live contents survive every failure;
  - the same request succeeds once the source works again;
  - `pool_reserve` keeps the chunks it got;
  - nothing leaks.
  Usage: `fault [SEEDS]`.

`tests/check.h` holds the shared checker (heap walk, interval set, fault
sources).

```
ctest --test-dir build -L stress                    # stress (2 seeds) + fault
build/stress 2000000 7                              # a longer run, another seed
build/fault 16                                      # more random seeds
```

Under sanitizers, on `server` (gcc and clang):

```
cmake -S . -B build-san-gcc -DCMAKE_BUILD_TYPE=RelWithDebInfo -DVA_SANITIZE=ON \
      -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++
cmake -S . -B build-san-clang -DCMAKE_BUILD_TYPE=RelWithDebInfo -DVA_SANITIZE=ON \
      -DCMAKE_C_COMPILER=clang-19 -DCMAKE_CXX_COMPILER=clang++-19
cmake --build build-san-gcc -j16 --target stress fault && ctest --test-dir build-san-gcc -L stress
cmake --build build-san-clang -j16 --target stress fault && ctest --test-dir build-san-clang -L stress
```

On `mini`, use Homebrew LLVM (Apple clang's ASan hangs):

```
L=/opt/homebrew/opt/llvm
cmake -S . -B build-san -DCMAKE_BUILD_TYPE=RelWithDebInfo -DVA_SANITIZE=ON \
      -DCMAKE_C_COMPILER=$L/bin/clang -DCMAKE_CXX_COMPILER=$L/bin/clang++ \
      -DCMAKE_EXE_LINKER_FLAGS="-L$L/lib/c++ -Wl,-rpath,$L/lib/c++"
cmake --build build-san -j12 --target stress fault && ctest --test-dir build-san -L stress
```

Leak checking (LeakSanitizer) is on by default with ASan on Linux. Don't run
the sanitizer builds on the laptop: its ASan hangs.

## Benchmarks (phase 6)

`bench_alloc_orig` and `bench_alloc_compat` (bench/bench_alloc.cpp) compare
alloc.h, the original C++ library and malloc. Results and method are in
`docs/BENCH.md`.

```
cmake -S . -B build-rel -DCMAKE_BUILD_TYPE=Release && cmake --build build-rel -j12
build-rel/bench_alloc_compat 31 && build-rel/bench_alloc_orig 31
build-rel/bench_alloc_compat 31 "pool"              # only workloads matching "pool"
```
