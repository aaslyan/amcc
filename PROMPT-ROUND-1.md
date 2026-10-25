You're working in ~/amcc (AMCC: a verified reimplementation of OpenACR's
amc, in Lean). This round's scope is docs/ROUND-1.md. Read it first, then docs/METHODOLOGY.md (how we go from Lean to C and how every property is proved; follow it), then
CLAUDE.md and docs/GOALS.md, which stays canonical. The test schema is
scripts/ssim/round1.ssim.

The goal: a schema in, and out of it the generated C plus Lean statements of
what every generated function does. The statements are instances of theorems
proved once per reftype, for every schema the checker accepts. This round
covers only the reftypes and records listed in ROUND-1.md. Anything else
comes later.

Work in three phases. **Stop at the end of each phase**, commit, and report
what's done, what isn't, and what you'd change. I verify each phase before
you start the next.

Phase 1 — input and generation (no new proofs required):
- Read, check and round-trip the records in scope: sortfld, thash, llist,
  xref (inscond, via), and inlary with min and comments.
- Write one generator for the whole spec:
  `amcc --ssim <spec> --out <dir>` emits a single .c/.h pair plus the Lean
  statements file, dispatching on each field's reftype. It covers Llist (zd),
  Atree, Thash with growth, Tpool on Stmt.alloc/free, Inlary of a ctype,
  Bheap, Tary, Upptr, and Xref's XrefMaybe/Unxref/Delete.
- Run it on round1.ssim and compile with gcc and clang at -Wall -Wextra
  -Werror.
- Add a differential smoke test on random operation sequences: generated C
  against the Lean semantics, the way scripts/smoke.sh does today.
- Retire the old docs as ROUND-1.md says.

Phase 2 — the proofs the first users need, in this order:
1. Llist (zd with tail and count);
2. Atree with sortfld;
3. Tpool over the allocator oracle;
4. Xref, all or nothing, with the frame law across indexes;
5. Thash with growth.

Each proof is per reftype, for every accepted schema, and covers facts 1–8
of ROUND-1.md. Fold the IList, OrdList and HashIdx work into these and
delete the copies. Publish docs/API.md.

Phase 3:
- Bheap, Tary and Inlary of a ctype, with their facts.
- docs/BENCH.md: ns/op for the hot operations on round1.ssim at 10³ to 10⁶
  rows. Profile with gprof only.

Rules:
- Plain commit messages, with no co-author trailers and no mention of Claude
  or AI.
- No sorry, admit or native_decide in committed proofs; standard axioms only.
- Toolchain leanprover/lean4:v4.26.0.
- Heavy builds go to `ssh server` (export PATH=$HOME/.elan/bin:$PATH). Its
  ~/amcc is the upstream clone, so don't push to it.
- Keep updates short and plain. Decide minor things yourself and record them
  in the commit or in docs/DIVERGENCE.md if you depart from amc.
- If something in scope can't be done without an out-of-scope reftype or a
  change to a stated fact, stop and ask.
