You're working in ~/amcc, the standalone AMCC repository: a verified
reimplementation of OpenACR's amc in Lean (CSubset, its semantics, codegen
and container templates). It was cloned from upstream at 5e0dbf8, and then
the local changes made in the multi-asset exchange's vendored copy were added
as one commit.

Read first: CLAUDE.md, docs/GOALS.md, docs/EXCHANGE-ROUND.md (this round's
brief, decisions and container list), docs/EXCHANGE-NEEDS.md (the exact
operations, laws, orderings and auxiliary containers the matcher requires;
build and prove against it), docs/ALLOCATOR_REQUIREMENT.md, and
README-VENDORED.md (the local changes). Then read, without editing, the
sources you'll move:
- the exchange's container proofs, ~/universal/multi-asset-exchange/spec/Store/C/*;
- its templates, gen/DataLayer.lean;
- its measurement and plan, docs/PLAN-amcc-foundation.md §1-§4.

The verified allocator you build on is ~/verified-alloc (Valloc/Contract.lean,
docs/REUSE.md).

What I want in this round:
1. **Every container the exchange uses lives here, with its facts:** the
   simple facts a client needs. Insert under a key and find returns it;
   never inserted or removed, find returns nothing; a walk returns the
   elements in the container's order; an operation on one container leaves
   other containers' fields alone.
2. **Order of work:**
   - CSubset program logic, from the exchange's Store/C/Logic and Frame.
   - Stmt.alloc / Stmt.free, with an allocator oracle instantiated from
     Valloc's laws (cited, not re-proved).
   - The book's containers: IList, OrdList, HashIdx with growth, and
     composition (frame_disjoint plus instance declarations).
   - Then Vec, a run-time-sized array, for the matcher's per-call scratch.
   - Each container comes with a model and laws, a CSubset template, a
     lens-based proof, its footprint, and an entry in docs/EXCHANGE-API.md.
3. **Only what the exchange needs.** Full amc coverage comes later. A
   container that isn't proved yet carries its laws as named hypotheses,
   never axioms, listed in docs/EXCHANGE-API.md.
4. **Printed C:** a moved template's printed C stays byte-identical to what
   the exchange prints today, unless a change is deliberate and listed.

Don't edit the exchange repository. I'll switch it to depend on this repo
once the book's containers are here. Nothing here imports the exchange.

Rules: plain commit messages, with no co-author trailers and no mention of
Claude or AI. No sorry, admit or native_decide in committed proofs; standard
axioms only. Toolchain leanprover/lean4:v4.26.0. Heavy builds can go to
`ssh server` (export PATH=$HOME/.elan/bin:$PATH); the server's ~/amcc is the
upstream clone, so don't push to it. Use gprof only for profiling. Keep
updates short and plain. Decide minor things yourself and record them; ask
me only when a decision changes a stated fact, the printed C, or the
performance.
