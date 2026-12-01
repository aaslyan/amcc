You're starting work in ~/verified-alloc, a standalone project. Its goal: a
TLSF heap and a fixed-size pool, written as one plain C11 header (`alloc.h`)
and proved correct in this project's own Lean formalization. Nothing is
shared with any other project. There is no AMCC and no vendored code.

Read first, in this order: README.md, KICKOFF.md, docs/METHODOLOGY.md,
docs/CONTRACT.md, docs/Contract-from-MAE.lean, docs/REUSE.md, docs/RULES.md.
Then read the basis in reference/, which is read-only:
- reference/tlsf-allocator/ is my C++ library and the primary basis. Read
  include/tlsf/tlsf.hpp, pool.hpp, the tests and the benchmarks.
- reference/TLSF-2.4.6/src/tlsf.c is the original C.
- reference/ecrts04_tlsf.pdf is the paper.

What I want:
1. **A formal statement of what TLSF and the pool do.** These are the laws
   in Valloc/Contract.lean. Start from docs/Contract-from-MAE.lean and
   settle the open points in docs/CONTRACT.md.
2. **An executable Lean model** that follows tlsf.hpp and pool.hpp, proved
   to satisfy every law.
3. **alloc.h**, a C port of the basis written in a restricted,
   undefined-behaviour-free style. Also a C++ wrapper with my library's API,
   so my existing tests and benchmarks run against alloc.h unchanged.
4. **A small C semantics in Lean**, covering exactly what alloc.h uses, and
   a proof that alloc.h's functions refine the model. The only assumption is
   the region source (malloc/mmap), modelled as an oracle that either fails
   or returns new, disjoint memory.
5. **Tests and benchmarks:**
   - a differential test, C against the Lean model on random operation
     streams;
   - a stress test under ASan/UBSan;
   - fault injection on the region source;
   - a TLA+ model checked with TLC;
   - benchmarks against my C++ library and malloc. Use gprof only for
     profiling.

Work in KICKOFF.md's phase order. Phase 0 ends with docs/DESIGN.md, which
covers:
- the C semantics;
- the memory representation;
- the block layout;
- the parameters;
- the oracle boundary;
- the typed layer (POOL_DEFINE(T), tlsf_new(T));
- the C++ wrapper.

Show me DESIGN.md before you build phases 1 to 3 on it.

Rules: docs/RULES.md. Plain commit messages with no co-author trailers and no
mention of Claude or AI. Never edit reference/. No sorry, admit or
native_decide in committed proofs. Use the same Lean toolchain as my other
project, leanprover/lean4:v4.26.0. Heavy builds can go to `ssh server` (Linux;
export PATH=$HOME/.elan/bin:$PATH) and benchmarks to `ssh mini` (Mac;
export PATH=$HOME/.elan/bin:/opt/homebrew/bin:$PATH). Keep updates short and
plain. Decide minor things yourself and record them; ask me only when a
decision changes a law, the behaviour, or the performance.
