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
  (`runtime/amcc_alloc.h` on `deps/verified-alloc/alloc.h`, `verified-alloc` tag `v0.1.0`,
  routed as `Amcc.Alloc.routeBySize` states); the client supplies the region
  source (`runtime/amcc_region.c`).
- Tests: `scripts/smoke.sh` (compile, header alone, parse back, the Lean file
  is the checked-in one); `scripts/fuzz.sh` (the semantics against the C on
  random operations, live with region-source faults, `SAN=1` under ASan and
  UBSan on the Linux host).
- `Amcc/Generated/Round1.lean` is round 1's Lean file, checked by
  `lake build`; until phase 2 it pins the schema and the program and names the
  call specification each function will take.

**Phase 2 — the proofs (next; `PHASE-2.md`).** Per reftype, for every
accepted schema, facts 1–8 of `docs/ROUND-1.md`, each a call specification
(view, invariant, frame) proved as `docs/METHODOLOGY.md` §3–§4 says, ported
from the proofs already in this repository and the exchange's. Order:
`Llist`, `Rbtree` (the generated form of `Containers/OrdList`'s proved
red-black tree; `Atree` stays generated but unproved) — then a check — then
`Tpool` over the allocator oracle, `xref` (all or nothing, the frame across
indexes), `Thash` with growth. Phase 1's fixes came first: `Inlary` `N` and
empty-`via` xrefs compile cleanly on every schema, `Ptr` is generated, and
`scripts/ssim/wide.ssim` is the second test schema. Fold the `OrdList` and
`HashIdx` work (`Amcc/Containers/`) into these and delete the copies (done).
Publish the theorems in `docs/API.md`.

Done: `Llist` (`Amcc/Gen/LlistProof.lean`) and `Rbtree` (`RbtreeModel`,
`RbtreeSide`, `RbtreeC`, `RbtreeProof`), every API operation for every field,
on `Amcc/Logic/Path.lean`, `Ex.lean`, `Loop.lean` and `Amcc/Gen/Calls.lean`;
instantiated in both schemas' Lean files with no per-schema proof beyond
`rfl` and `decide`; `IList`, `OrdList` and `Book` deleted.
`scripts/statements.sh` checks the axioms and the call specifications' text
(`docs/STATEMENTS.txt`). `Tpool` (`Amcc/Gen/TpoolProof.lean`, on
`ZeroProof.lean`) for every field and any allocator. Many instances on one
thread: `scripts/ssim/many.ssim` (two thousand Book rows in the fuzzer).
`xref` (`Amcc/Gen/XrefProof.lean`, `XrefIx.lean`): `XrefMaybe` and `Unxref`
for any element whose indexes all have an `IxSpec` (`Llist`, `Rbtree`),
instantiated per element (`many.ssim`'s `Ord`; three of the exchange's).
`Thash` (`Amcc/Gen/ThashC.lean`, `ThashFind`, `ThashRemove`, `ThashGrow`,
`ThashInsert`): every operation, growth inside the insert, a refused
allocation as a trap; instantiated in `round1.ssim` and `wide.ssim`. The
`HashIdx` copy is deleted. `xref` over unique hashes too: an `IxSpec` may
own blocks (`aux`), may trap on insert, and may be unique (`Find`, `Fit`);
`XrefMaybe` checks unique keys before inserting. Covered: `many`'s `Ord`,
`round1`'s `Owner`, `wide`'s `Account` and `Fill`, nine of the exchange's
elements; the rest have an `Atree` or a `Bheap` index. The acceptance
check `scripts/schema-proofs.sh` builds every accepted schema's Lean files
(standard axioms only) and random ones (`scripts/randschema.py`, `--random`
seeds); `scripts/ssim/library.ssim` was written from its domain, not from
the templates.

**Phase 3 (`PHASE-3.md`).** Done: `Bheap` (`BheapModel` … `BheapProof`,
`XrefBheap`: heap order, growth inside `Insert`, an `IxSpec`, so xref covers
Bheap-indexed elements); `Tary` (`TaryC`, `TaryGrow`: rows by their leaves,
growth by leaf copy, `Alloc` traps only when full); `Inlary` of a ctype
(`InlaryProof`: the elements and the frame law between them over any
`IxSpec`); `Ptr` (`PtrProof`); `Delete` = `Unxref` then the free list
(`DeleteProof`, one theorem; it needed every index's remove to leave the row
ready to go in again, now in `IxSpec`); `docs/BENCH.md`. The fuzzer skips
struct-valued fields and keys its C handles by address and struct.
`schema-proofs.sh` passes every test schema and random seeds 1–30; what stays
"not covered" is the `Atree` and the xref of an element with an `Atree`
index (round1's `Bucket`, wide's `Order`), marked so in the generated list.

## Round 2 (`ROUND-2.md`)

Done: Thash and Bheap inserts after a reservation cannot trap and keep the
bucket count (`insertMaybe_reserved`, `insert_reserved`); Thash `Remove` keeps
`buckets_n`; zero is empty for every index reftype, and a new pool row holds
every index it owns empty, inside its `Inlary` elements too
(`EmptyProof`); a `Tary` row written through `Find`'s pointer (`TaryWrite`);
`--module-prefix`; and `Thash open:Y`, an open-addressing table
(`Ohash`, `OhashModel` … `OhashProof`, `XrefOhash`), ported from the
exchange's proofs. An index's block may now hold small records
(`IxSpec.auxF`), which the open table's slot array needed.

## Earlier work that stays

The array-table, static pool, up-pointer, `Lary` and `Smallstr` templates
(`Amcc/Templates/`) and their every-schema theorems are still built and
checked. The `zdl` `Llist` and fixed-bucket `Thash` templates (with
`MiniDb`) and the unproved `Atree`, `Bheap`, `Tpool` and `Rbtree` example
templates were deleted: the round-1 generator emits those kinds
(`docs/DIVERGENCE.md` §4.10).

## Deferred

Everything `docs/ROUND-1.md` lists as out of scope: `Lpool`, `Blkpool`,
`Lary`, `Ptrary`, `Delptr`, `Count`, `Hook`, cursors, field hooks, `basepool`
chains, every other `amc` record.
