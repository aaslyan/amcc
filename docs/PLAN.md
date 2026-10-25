# AMCC — where we are and what is next

*Roadmap. Not canonical — `docs/GOALS.md` is. If this file and the goal
disagree, the goal wins and this file is wrong.*

**Keep this short and current.** Update it in the same commit that changes
the route, or delete the part that went stale. Design rationale lives where
it can be checked: `docs/METHODOLOGY.md` (how Lean becomes C and how it is
proved), `docs/ROUND-1.md` (this round's scope), `docs/DIVERGENCE.md` (every
departure from `amc`), `docs/API.md` (what a client may cite).

## The route

A schema in (`dmmeta` ssim), and out of it the generated C plus Lean
statements of what every generated function does, instances of theorems
proved once per reftype for every accepted schema. Round 1 covers `Pkey`,
`Val`, `Upptr`, `Llist` (`zd`), `Atree`, `Thash` with growth, `Tpool`,
`Inlary` of a ctype, `Bheap`, `Tary` and `xref`; `scripts/ssim/round1.ssim`
is the test schema.

## Round 1

**Phase 1 — input and generation (done).**
- The reader reads, checks and round-trips `sortfld`, `thash`, `llist`,
  `tary`, `xref` (`inscond`, `via`), `inlary` with `min`, and comments
  (`Amcc/Ssim/Schema.lean`, `Dmmeta.checkRecords`, the `inscond` language
  `Dmmeta.Cond`); ctypes are put in layout order (`Db.layoutSorted`).
- `amcc --ssim <spec> --out <dir>` writes `<stem>_gen.h`, `<stem>_gen.c` and
  `<stem>_gen.lean` from one generator over the whole schema
  (`Amcc/Gen/`: `Llist`, `Atree`, `Thash`, `Seq` for `Tary`/`Bheap`/`Inlary`/
  `Tpool`, `Schema` for the dispatch and `xref`). The C is the printed term;
  `amcc --parse-back` checks the files against it.
- The generated C allocates through the verified allocator
  (`runtime/amcc_alloc.h` on `~/verified-alloc`'s `alloc.h`, tag `v0.1.0`,
  routed as `Amcc.Alloc.routeBySize` states); the client supplies the region
  source (`runtime/amcc_region.c`).
- Tests: `scripts/smoke.sh` (compile, header alone, parse back, the Lean file
  is the checked-in one); `scripts/fuzz.sh` (the semantics against the C on
  random operations, live with region-source faults, `SAN=1` under ASan and
  UBSan on the Linux host).
- `Amcc/Generated/Round1.lean` is round 1's Lean file, checked by
  `lake build`; until phase 2 it pins the schema and the program and names the
  call specification each function will take.

**Phase 2 — the proofs (next).** Per reftype, for every accepted schema,
facts 1–8 of `docs/ROUND-1.md`, each a call specification (view, invariant,
frame) proved as `docs/METHODOLOGY.md` §3–§4 says, in this order: `Llist`,
`Atree`, `Tpool` over the allocator oracle, `xref` (all or nothing, the frame
across indexes), `Thash` with growth. Fold the `IList`, `OrdList` and
`HashIdx` work (`Amcc/Containers/`) into these and delete the copies. The
statement fingerprint file and the axiom-check script come with the first
proof. Publish the theorems in `docs/API.md`.

**Phase 3.** `Bheap`, `Tary` and `Inlary` of a ctype, with their facts;
`docs/BENCH.md` (ns/op for the hot operations on `round1.ssim` at 10³ to 10⁶
rows; gprof only).

## Earlier work that stays

The array-table, pool, up-pointer, fixed-bucket `Thash` and `zdl` `Llist`
templates (`Amcc/Templates/`) and their every-schema theorems
(`genWellFormed`, `findCorrect`, `insertLinks`, `removeUnlinks`, …) are
still built and still checked. The round-1 reftypes supersede the fixed-bucket
`Thash` and the `zdl` `Llist`; they go when phase 2 replaces their proofs.

## Deferred

Everything `docs/ROUND-1.md` lists as out of scope: `Lpool`, `Blkpool`,
`Lary`, `Ptrary`, `Delptr`, `Count`, `Hook`, cursors, field hooks, `basepool`
chains, every other `amc` record.
