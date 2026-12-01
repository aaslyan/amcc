# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Overview

A header-only C++17 implementation of a **TLSF (Two-Level Segregated Fit)** memory allocator — O(1) allocation and deallocation for real-time use. Everything ships as headers under `include/tlsf/`; CMake exposes it as an INTERFACE target `tlsf::tlsf`. Consumers include the umbrella header `<tlsf/allocator.hpp>`.

## Build, Test, Run

```bash
# Configure + build (no default build type is set in CMake; request one explicitly)
cmake -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build

# Tests are registered with CTest (enable_testing in the root CMakeLists)
cd build && ctest --output-on-failure
ctest -R test_tlsf_extensive          # run one test by name (regex)

# Test/benchmark/example binaries land under build/tests/ and build/examples/.
# Each is a standalone executable with its own main() — run directly too:
./build/tests/test_tlsf_extensive
./build/tests/benchmark_comprehensive
```

Build toggles (root `CMakeLists.txt`): `TLSF_BUILD_TESTS` (ON), `TLSF_BUILD_EXAMPLES` (ON), `TLSF_DEBUG` (OFF — defines `TLSF_DEBUG`, enabling `TLSF_ASSERT` heap checks). `CMAKE_EXPORT_COMPILE_COMMANDS` is ON, so `build/compile_commands.json` exists for tooling.

### Test framework

Tests do **not** use GoogleTest. They use the tiny macro harness in `tests/test_common.hpp` (`TEST`, `PASS`, `FAIL`, `ASSERT`, `print_test_banner`, `print_test_results`) and each file defines its own `main()`. To add a test, write a `*.cpp` under `tests/`, include `test_common.hpp`, and register it as an `add_executable` + `add_test` in `tests/CMakeLists.txt` — there is no glob discovery. Benchmarks (`benchmark*.cpp`) are plain programs that print results to stdout, not assertion tests.

## Architecture

Four layered headers, each building on the one below:

1. **`tlsf.hpp` — `tlsf::Allocator`** (the engine). A raw byte allocator over a caller-supplied pool: `Allocator(void* pool, size_t pool_size)`. It does **not** own the memory. `allocate(size, alignment = sizeof(void*))` returns a pointer or throws `std::bad_alloc`; `deallocate(ptr)` frees and coalesces. Also `get_stats()`, `reset_stats()`, `get_utilization()`, `pool_size()`. Move-only (copy deleted); `alignas(64)` to keep hot bitmaps on their own cache line.
   - **Two-level segregated free lists.** First level buckets free blocks by power-of-two size class; second level (`SL_INDEX_COUNT = 32`) linearly subdivides each class. A free block's class is found by `mapping_insert`/`mapping_search` using `__builtin_ffs`/`__builtin_clz` (`tlsf_ffs`/`tlsf_fls`). `fl_bitmap` + per-class `sl_bitmap[]` make `search_suitable_block` O(1). Key constants: `ALIGN_SIZE = 4`, `FL_INDEX_MAX = 30`, `SMALL_BLOCK_SIZE = 128`, `block_size_min = 16`.
   - **Block layout.** Each block is prefixed by `block_header_t {prev_phys_block, size, next_free, prev_free}`. The low 2 bits of `size` pack the *free* and *prev-free* flags (alignment frees those bits). `prev_phys_block` lets `deallocate` coalesce with physical neighbors (`block_merge_prev`/`block_merge_next`); `block_split`/`block_trim_free` carve oversized blocks on allocate. The pool is bookended by a zero-size sentinel "last" block.
   - **Stats** are compiled in by default; define `TLSF_NO_STATS` before including to drop the `AllocatorStats` bookkeeping for max speed (`TLSF_STATS_ENABLED`).

2. **`pool.hpp` — `tlsf::Pool<T, PoolSize = 64, BackingAllocator = SystemAllocator>`**. A typed free-list object pool, independent of `Allocator`. `allocate()`/`deallocate(T*)` hand out raw slots; `construct(args...)`/`destroy(T*)` add placement-new/dtor. It grows by requesting blocks of `PoolSize` slots from `BackingAllocator` (default `SystemAllocator` = `std::aligned_alloc`); freed slots are recycled via an intrusive free list. `PoolAllocator` is the STL-allocator wrapper (single-object only — `allocate(n>1)` throws).

3. **`stl.hpp` — global allocator + STL glue.** `GlobalAllocator<PoolSize>` is a **thread-local** singleton that owns a heap buffer and an `Allocator` over it (`TLSF_DEFAULT_POOL_SIZE`, default 64 MB; override the macro before including). `StdAllocator<T, PoolSize>` and `SharedAllocator` route to it; `Deleter`/`ArrayDeleter` + `make_unique`/`make_unique_array` give TLSF-backed smart pointers; `Vector`/`Deque`/`Queue`/`UnorderedMap` are container aliases.

4. **`allocator.hpp`** — umbrella header that pulls the others together; **`debug.hpp`** — defines `TLSF_ASSERT` (active only under `TLSF_DEBUG`).

### Thread safety

`Allocator` and `Pool` are **not** thread-safe — use one per thread or add external locking. `GlobalAllocator` sidesteps this by giving each thread its own instance via thread-local storage.

## Conventions

- Code is written in a **single-entry/single-exit (SESE)** style (one `result` variable, one `return`) and uses explicit C++ casts (`static_cast`/`reinterpret_cast`) — match this when editing.
- Commits in this repo must not add co-author trailers or any reference to Claude.
