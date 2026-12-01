# Methodology

What an earlier, larger verified-C project learned, condensed.

## 1. Proofs as the checker of the design

Treat proving like programming. Each layer has a specification, its laws,
and the layer above uses only those laws, never the code underneath:

```
Valloc.Contract    laws: Heap, Pool                ← what users cite
      ▲ proved by
Valloc.Model       pure Lean TLSF and pool         ← executable
      ▲ refined by
Valloc.C           alloc.h's functions in the project's own C semantics
      ▲ assumes
region source      oracle: fails, or returns new disjoint memory
```

- **Laws are the interface.** Change the code below a law and only that
  layer's proof is re-checked. A law changes only by an explicit decision,
  recorded in `docs/CONTRACT.md`.
- **The model is a program.** It runs, so it doubles as the oracle for the
  differential test.
- **Refinement is per function.** Each C function has one lemma for its
  result and memory effect under the representation invariant, and one
  frame lemma for what it leaves alone.

## 2. Write each proof once

- Before writing a second proof that looks like the first, write the lemma
  both are instances of.
- Use one induction principle per loop shape and one per statement
  execution; every loop and every frame or monotonicity fact is then an
  instance.
- State a property once, for any memory, and derive each concrete case from
  it.
- Mirrored code (merge with the previous block vs the next block) gets one
  generic lemma.
- For finite checks, use kernel `decide` on small pieces. A big decision
  keeps its whole evaluation in memory, so split it.

## 3. Fast iteration

- `scripts/check.sh` runs only what a change can affect, based on
  `git diff`:
  - proofs: the `sorry` check, build, the axioms check (`propext`,
    `Classical.choice`, `Quot.sound` only) and statement fingerprints;
  - C: compile, unit and differential tests;
  - models: TLC.

  Sanitizers, stress tests and benchmarks are opt-in; `--full` runs
  everything.
- Keep modules small: split any module over about 10 s or 2 GB. Record
  per-module time and memory budgets, and fail when a module grows past its
  budget.
- **Fingerprints:** `docs/fingerprints.txt` holds a hash of the statement
  text of each law and headline theorem. A statement change has to be
  explained; bodies may change freely.
- No `sorry`, `admit` or `native_decide` in committed proofs.

## 4. Tests still matter

Proofs cover the model and the semantics. Tests cover:
- the typed layer;
- the compiler (build with gcc and clang, at `-O0` and `-O2`);
- the match between `alloc.h` and its Lean text;
- performance.

The differential test catches representation bugs long before the
refinement proof is done.
