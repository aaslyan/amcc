# verified-alloc

A proved TLSF heap and a proved fixed-size pool. A standalone project with
its own Lean formalization; it depends on nothing else.

- **C:** one header, `alloc.h`, plain C11 with no dependencies. It holds the
  TLSF heap (two-level segregated fit, O(1) allocate and free), a fixed-size
  pool that takes its chunks from the heap, and a thin typed layer on top
  (`POOL_DEFINE(T)`, `tlsf_new(T)`).
- **Lean:** three pieces.
  - The laws (`Valloc.Contract`): what a heap and a pool promise.
  - A pure model of TLSF and the pool, executable, proved to satisfy the laws.
  - A small semantics of exactly the C that `alloc.h` uses, with a proof
    that `alloc.h`'s functions refine the model.
- **The one assumption:** what the system allocator (`malloc`/`mmap`)
  returns when asked for a region. Everything else is proved relative to it.
- **Checks:**
  - unit tests;
  - a differential test, with random operation streams run against the C
    and the Lean model;
  - a stress test with sanitizers;
  - fault injection on the system allocator;
  - a TLA+ model checked with TLC;
  - benchmarks against `malloc` and the original C++ library.
- **Basis:** the user's C++ library in `reference/tlsf-allocator/`, plus the
  original C TLSF and the paper. Not written from scratch.
- **Reuse:** other projects (the multi-asset exchange first) cite the laws as
  facts and include `alloc.h`. They never re-prove the allocator. See
  [docs/REUSE.md](docs/REUSE.md).

Start with [KICKOFF.md](KICKOFF.md); the rest of the knowledge base is in
`docs/`.
