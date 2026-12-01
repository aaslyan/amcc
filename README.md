# AMCC

AMCC is a verified reimplementation of OpenACR's `amc` schema-to-C data-structure
generator in Lean 4 (pinned in `lean-toolchain`: `leanprover/lean4:v4.26.0`).
Given a `.ssim` schema, `amcc` emits C17 headers/sources (`<stem>_gen.h`,
`<stem>_gen.c`) together with machine-checked Lean 4 call specifications,
database views (`<Stem>View.lean`), generic-store bundles (`<Stem>Store.lean`),
and kernel-checked ISO C17 refinement and print/parse readback guarantees.

See `docs/RELEASE-1.1.md` for release 1.1.0 guarantees, porting notes from
1.0.0, trusted computing base, known limits, performance summary, and pinning
notes. See `docs/GOALS.md`, `docs/DIVERGENCE.md`, `docs/API.md`,
`docs/GENERIC-STORE.md`, and `docs/BENCH.md` for architecture, API, store
design, and benchmark details.

## Prerequisites

- Lean 4 toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.26.0`).
- No sibling checkouts are required: `valloc` (`verified-alloc` tag `v0.1.0`,
  commit `e7b29d6`) is vendored unchanged in `deps/verified-alloc/` (recorded
  in `deps/verified-alloc.txt` and verified by `./scripts/check-vendored.sh`).
- C linking: link `runtime/amcc_region.c` (which supplies both the default
  `malloc`-backed `amcc_region` and the single program-wide `AMCC_STATE_IMPL`
  definition of `amcc_g`), or define `AMCC_STATE_IMPL` before
  `#include "amcc_alloc.h"` in the single translation unit that provides your
  own `amcc_region`.

## Build and Verification Gates

```bash
# Build the Lean library, proofs, and `amcc` executable
lake build

# Verify the vendored verified-alloc copy and runtime/valloc.h
./scripts/check-vendored.sh

# Run the acceptance gate across all schemas in scripts/ssim/
./scripts/schema-proofs.sh

# Check specific external schemas (proofs, C17/readback, axioms, and store coverage)
./scripts/schema-proofs.sh /path/to/schema.ssim

# Check generic-store coverage alone
./scripts/store-coverage.sh /path/to/schema.ssim

# Generate C and Lean proof modules from a schema (optional --module-prefix P)
lake exe amcc --ssim scripts/ssim/round1.ssim --out /tmp/out

# Run the C differential smoke test
bash scripts/smoke.sh
```

## Checked-in Generated Schemas (`Amcc/Generated/`)

`Amcc/Generated/` tracks generated Lean modules for five reference schemas
(`Many`, `Round1`, `Shop`, `Wide`, and `Library`). `Amcc.lean` imports the
buildable modules for `Many`, `Round1`, `Shop`, and `Wide`. `Library.lean`,
`LibrarySpecs.lean`, `LibraryView.lean`, and `LibraryStore.lean` are tracked
and build cleanly from a fresh checkout; `LibraryModel.lean` is kept as a
generated reference copy and is not imported by `Amcc.lean` because
`scripts/ssim/library.ssim` defines a field named `open` (a Lean 4 keyword in
generated record syntax).
