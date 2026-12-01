# Kickoff

## Goal

A TLSF heap and a fixed-size pool, each with:

1. **A formal statement of what it does:** the laws in `Valloc.Contract`.
2. **A proof that the C meets the laws**, relative only to the system
   allocator.
3. **Tests:** unit, differential, stress and fault injection, plus a TLA+
   model and benchmarks.

The point is separation. The allocator is proved once, all the way down to
its C, and then closed. Code above it cites the laws as facts, the way a
program calls a library or a proof cites a lemma. It never re-checks memory
when its own logic changes.

## Basis: existing implementations, not from scratch

`reference/` is read-only.

- **`reference/tlsf-allocator/`: the user's header-only C++17 library. This
  is the primary basis.**
  - `include/tlsf/tlsf.hpp` (454 lines): TLSF after Conte.
    - Constants: `SL_INDEX_COUNT = 32`, `FL_INDEX_MAX = 30`,
      `ALIGN_SIZE = 4`, `SMALL_BLOCK_SIZE = 128`, minimum block 16 bytes.
    - Block header `{prev_phys_block, size, next_free, prev_free}`; the
      free and prev-free flags sit in the low two bits of `size`.
    - Split, trim, merge with both physical neighbours, and a zero-size
      sentinel at the end of each region.
  - `include/tlsf/pool.hpp` (214 lines): a typed free-list pool that grows
    in blocks of `PoolSize` slots from a backing allocator.
  - `include/tlsf/stl.hpp`: STL glue.
  - Tests and benchmarks: about 2,100 lines of tests (`tests/test_*`) and
    about 1,800 lines of benchmarks (`tests/benchmark*`).
  - `CLAUDE.md` describes the library. Its conventions apply here:
    single-entry/single-exit style, explicit casts, no co-author trailers.
- **`reference/TLSF-2.4.6/`:** the original C implementation by Masmano et
  al.
- **`reference/ecrts04_tlsf.pdf`:** the TLSF paper.
- **`reference/TLSF_OPENACR_SPECIFICATION.md`:** the user's plan for TLSF as
  the base allocator under OpenACR containers, including multi-pool growth.
  It shows where this library is headed.

How the basis is used:

- `alloc.h` is a C port of `tlsf.hpp` and `pool.hpp`: same algorithm, same
  constants, same block layout. Conte's `add_pool` (several regions) is kept,
  because the laws need `addRegion`.
- **The existing tests become the regression suite.** A small C++ wrapper with
  the same API as `tlsf::Allocator` and `tlsf::Pool` calls `alloc.h`. The
  extensive tests and benchmarks then run unchanged against it and against
  the original headers.

## Design points to settle first (`docs/DESIGN.md`, reviewed with the user)

1. **The C semantics in Lean.** This project defines its own: a small deep
   embedding of exactly the C that `alloc.h` uses.
   - Types: unsigned integers and offsets into regions.
   - Memory: a flat byte memory per region.
   - Statements: assignment, `if`, bounded loops, calls and return.
   - Every function is proved to refine the model.

   Keep the C in that subset, with no undefined behaviour expressible:
   unsigned arithmetic only, shifts with checked counts, no pointer
   arithmetic beyond region base plus offset, and no unbounded loops. Bit
   scans are a bounded loop or a table, unless the semantics gets a primitive
   for them.
2. **The boundary to the system allocator.** Regions come from
   `malloc`/`mmap` through one function the user supplies. In the semantics
   it is an oracle: it either fails or returns new memory disjoint from
   everything else. Failure is a value, never undefined behaviour.
3. **The typed layer** (`POOL_DEFINE(T)`, `tlsf_new(T)`) turns an offset into
   a `T*`. It is thin, sits outside the proof, and is covered by tests and
   sanitizers. List it in `docs/TRUSTED.md` with anything else that isn't
   proved.

## Phases and gates

| # | Work | Gate |
| --- | --- | --- |
| 0 | Lake package `Valloc`; `docs/DESIGN.md`: the C semantics, memory representation, header layout, parameters, oracle boundary, typed layer, C++ wrapper | Design reviewed by the user; `lake build` green |
| 1 | `Valloc/Contract.lean` (laws, from `docs/Contract-from-MAE.lean`); executable model of TLSF and the pool; the model satisfies all laws | Proved, no `sorry`, standard axioms only |
| 2 | `alloc.h` (C port of the basis) and the C++ wrapper; the reference tests and benchmarks pass against it | gcc and clang, `-Wall -Wextra -Werror`, ASan/UBSan clean |
| 3 | The C semantics in Lean and `alloc.h`'s functions written in it, then refinement to the model. Keep the Lean text and `alloc.h` in sync by printing one from the other or by a parse-back check | Proved |
| 4 | Differential test (C vs the model, millions of random operations), stress, fault injection on the region source | All pass |
| 5 | TLA+ model of the allocator and the region protocol; invariants mirror the laws | TLC clean on small configurations |
| 6 | Benchmarks: `alloc.h` vs the original C++ vs `malloc`, ns/op and worst case; gprof only for profiling | `docs/BENCH.md` |
| 7 | Release: a tagged version that other projects can require | `docs/REUSE.md` up to date |

Phases 1 and 2 can run in parallel.

## Out of scope

Threads (one allocator per thread), `realloc`, and returning regions to the
OS.
