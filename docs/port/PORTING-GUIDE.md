# Porting amc to AMCC — the guide

Status: draft for review, 2026-10-31.

AMCC generates a growing part of what OpenACR's `amc` generates, and proves
it. This guide turns the rest into a queue of separate, mechanical jobs that
agents can take one after another without supervision. One job is one
**card** (`docs/port/cards/`, from `CARD-TEMPLATE.md`); the queue is the
**catalog** (`docs/port/catalog.tsv`, from `scripts/port/catalog.py`). An
agent working a card reads this guide, the card, and the reference template
named below — nothing else is required.

## 1. What "done" means

For one construct (a reftype, or a group of a reftype's functions):

1. `amcc` accepts schemas that use it (no "not generated this round", no
   "only … is supported").
2. It emits the functions as CSubset (`FunDef`s), printed by AMCC's printer.
3. Every public function has a **call specification** — a theorem about
   `callAt` on memory that represents the structure — registered in
   `Amcc/Gen/Statements.lean`, so every schema's `<Stem>Spec*.lean` states it
   by instantiation.
4. If it is an index: an `IxSpec` (`Gen/Xref*.lean`), a `VIx`
   (`View/Ix.lean`) and its read rules (`View/Read.lean`), so client code is
   proved on the database view.
5. Its laws on the abstract model (find after insert, order after insert, …)
   are proved once (`View/Laws.lean`) and re-exported per schema
   (`<Stem>Model.lean`).
6. The differential test passes (`scripts/fuzz.sh` on a schema using it), and
   the acceptance check passes for the checked-in schemas and random ones
   (`scripts/schema-proofs.sh --random`).
7. No `sorry`, `admit`, `native_decide` or new `axiom`; headline theorems use
   only `propext`, `Classical.choice`, `Quot.sound`.

For the whole program: every row of the catalog is `proved`, or `excluded`
with a reason recorded in its card.

## 2. Sources of truth

| what | where |
|---|---|
| What a function must do | `amc`: `~/openacr/cpp/amc/<reftype>.cpp` (`tfunc_<Reftype>_<Func>`), the comment in `~/openacr/data/amcdb/tfunc.ssim` |
| Which functions exist | `~/openacr/data/amcdb/tfunc.ssim` (433 rows), `tclass.ssim` |
| How much it is used | `~/openacr/data/dmmeta/field.ssim` (reftype counts; in the catalog) |
| What AMCC already proves | `docs/API.md` (what a client may cite), `Amcc/Gen/Statements.lean` (the `<kind>Ops` / `<kind>Specs` tables) |
| What a client proves with | `docs/ROUND-3.md`, `docs/CLIENT-TACTIC.md`, `Amcc/View/Tactic.lean` (`vsteps`, `vcall_*`, `vexr_cursor_while`), `Amcc/View/` |

AMCC follows `amc`'s behavior unless a card records a divergence
(`docs/DIVERGENCE.md` gets a line for every one). A divergence needs a
reason: a behavior `amc` leaves unspecified (iteration order after a rehash),
or one the proofs cannot state (C++ exceptions, unchecked casts).

## 3. Anatomy of a template

Every construct has the same layers. `Llist` is the reference template:
copy its shape. The chained `Thash` is the reference for hashes, `BheapC`
for structures that grow an array.

| layer | what | Llist's files |
|---|---|---|
| L1 schema | read the reftype and its attributes, check them | `Amcc/Dmmeta.lean` (records, `check`), `Amcc/Gen/Schema.lean` (`generated`, the per-field emission) |
| L2 emitter | the CSubset functions | `Amcc/Gen/Llist.lean` (`insertDef`, `removeDef`, …; `emit`) |
| L3 model | the pure Lean structure the functions mean | `Amcc/Gen/LlistModel.lean` |
| L4 call specs | `Rep m o v` and one theorem per public function | `Amcc/Gen/LlistProof.lean`; registered in `Statements.lean` (`llistOps`, `llistSpecs`) |
| L5 xref | the index as an `IxSpec`, for `XrefMaybe`/`Unxref` | `Amcc/Gen/XrefIx.lean` (`llistIx`) |
| L6 view | `VIx` and the client rules | `Amcc/View/Ix.lean` (`llistV`), `Amcc/View/Read.lean` (`llist_first`, `llist_next`), `Amcc/View/Tactic.lean` (`vsteps`, `vcall_*`, `vexr_cursor_while`); `Statements.lean` (`hasIxSpec`, `ixSpecTerm`) |
| L7 laws, typed model | laws on the view's lists; typed per-schema re-export | `Amcc/View/Laws.lean`, the `<Stem>Model.lean` generator (`d8c5b1d`, `b1c6f7e`); a client proof on it: `Amcc/View/ShopCheckout.lean` |
| L8 tests | differential, acceptance, statements | `scripts/fuzz.sh`, `scripts/schema-proofs.sh`, `scripts/statements.sh`, a schema in `scripts/ssim/` |

Not every construct has every layer: a value-like construct (`Smallstr`,
`Bitfld`) has no L5/L6 index layers but has field rules on the view instead;
a pool (`Lpool`) follows `Tpool`. The card says which layers apply.

## 4. The stages of a card, and their gates

Cheap checks run first; Lean runs last and narrowly.

| stage | work | gate (all must pass) |
|---|---|---|
| S0 card | fill the card from the template: behavior per function from `amc`, the model, the theorem list | a reviewer agent finds every template section filled, every public `amc` function either in scope or excluded with a reason |
| S1 accept + emit | L1, L2; a test schema in `scripts/ssim/<card>.ssim` | `lake build Amcc.Gen.<X>`; `amcc --ssim` on the test schema prints C that compiles with `-std=c17 -Wall -Wextra -Werror` |
| S2 differential | L2 against the semantics | `scripts/fuzz.sh scripts/ssim/<card>.ssim 4000 1 2 3` (and `FAULT=7` when it allocates): no difference |
| S3 statements | L3 model, every L4–L7 theorem **stated**, proofs `sorry` in a scratch branch only | `lake build` of the touched modules; a reviewer agent checks the statements against the card |
| S4 proofs | the proofs, in large chunks | `lake build` of the touched modules only; no `sorry` left |
| S5 integrate | registration in `Statements.lean`, view generator, schemas regenerated | on the build server: `lake build`; `scripts/schema-proofs.sh --random 1 2 3 4 5`; `scripts/fuzz.sh` on every schema using the construct; `scripts/statements.sh` |
| S6 land | catalog row(s) set to `proved`; `docs/API.md` section; report | commit (staged by name) to the integration branch |

Rules for S3/S4: state everything before proving anything; prove in batches
and build only the modules you touched (`lake build Amcc.Gen.<X>Proof`); a
full build happens once, in S5. If a statement turns out to be unprovable,
change it in the card first (S3 again), then prove. For view-level and
composite operation proofs (L6/L7, multi-step helpers like `RemoveAll` or
`Cascdel`, and client functions), use `Amcc.View.Tactic` (`vsteps`,
`vcall_read`, `vcall_some`, `vcall_none`, `vexr_cursor_while`,
`vexr_cursor_all`) rather than manual statement-by-statement `vex_*` /
`Env.get?_set_ne` stepping; see `Amcc/View/ShopCheckout.lean` and
`docs/CLIENT-TACTIC.md`.

## 5. Rules

- **Never weaken an existing theorem.** Strengthening is fine and recorded in
  the report (as `docs/ROUND-3.md` records its strengthenings).
- **Generated files are never edited by hand** (`Amcc/Generated/`); change
  the generator and regenerate.
- **Shared files** — `Statements.lean`, `Schema.lean`, `Dmmeta.lean`,
  `View/Ix.lean`, `View/Read.lean`, `docs/API.md` — get small appends in a
  section of their own; never reformat or reorder what is there. These are
  where two cards in flight collide.
- Names follow the existing ones: `<op>Def` for an emitted function,
  `<op>_spec` for its call specification, `rep_<op>` where the template's
  `Rep` family uses that form, `<kind>V`, `<kind>Ix`, `<kind>_<op>` for read
  rules.
- Comments and docstrings match the surrounding density and voice: short,
  plain, saying what the theorem states.
- Lean `v4.26.0`, no Mathlib. Commits staged by name; the message names the
  card.

## 6. Build discipline

- Local: `lake build Amcc.<Module>` for what you touched, nothing more.
- Server (`ssh server`, 16 cores): the S5 gate. One S5 at a time; the runner
  serializes it.
- Budgets per card (the card may set others): S1–S2 one hour; S3 one hour;
  S4 six hours of agent time; S5 one hour. A card over budget stops, writes
  what blocked it, and is split into smaller cards.

## 7. Automation

**The runner** (`scripts/port/run.sh`, to be written after the pilot):

1. Reads the catalog; picks the next card whose dependencies are `proved` and
   whose shared-file footprint does not overlap a card in flight; at most two
   in flight.
2. Creates a git worktree on a branch `port/<card>` from the integration
   branch `port/main`.
3. Starts a fresh agent with only: this guide, the card, the reference
   template's file list, and the stage to run. No conversation history.
4. After each stage, runs the gate itself (the agent's claim is not the
   gate). Pass: next stage, new agent. Fail: one retry with the gate's
   output; a second failure marks the card `blocked` with the reason.
5. S6 merges `port/<card>` into `port/main` (fast-forward or a clean merge;
   a conflict sends the card back to S5 on the new base).
6. Writes `docs/port/reports/<card>.md`: stages, gates, time, tokens,
   strengthenings, divergences, what was excluded.

**Token economy.** Each stage is a separate agent with a small context: the
card says which files to read; agents grep rather than read whole modules;
proofs are written in batches between builds; build output is filtered to
errors. A stage never inherits another's transcript — only the card, the
committed files, and the previous gate's output when retrying.

**The owner's involvement.** None per card. A daily summary (cards done,
blocked and why, cost) and a weekly review of `port/main` before it merges
into `main` and the exchange re-vendors.

**Agent-neutral.** The cards and gates are the interface; Claude (`claude
-p`), Codex or Antigravity can run a stage. The runner records which ran.

## 8. Order of work

The catalog's `tier` column, by need first, then by how many corpus fields
use the reftype:

| tier | reftypes | why |
|---|---|---|
| 1 | `Smallstr`, `Varlen`, `Fbuf` | strings and byte buffers: every business schema, the FIX parser |
| 2 | `Lary` (388 fields), `Ptrary` (135), the rest of `Llist` (cursors, `RemoveAll`, `Cascdel`), the rest of `Thash` (`FindRemove`, `GetOrCreate`, `curs`, non-unique) | most used, and what applications reach for next |
| 3 | `Base`, `Bitfld`, the rest of `Bheap`/`Tary`/`Tpool`/`Inlary` | completeness of what exists |
| 4 | `Atree`, `Lpool`, `Cppstack`, `Charset`, `Count` | rare in the corpus (AMCC's `Rbtree` covers `Atree`'s role) |
| 5 | the rest | case by case; many are C++-specific and will be `excluded` |

Composite keys (a key that is a struct, compared field by field) are a card
of their own in tier 2, before non-unique `Thash`.

## 9. Before the first card

1. The typed-model work is upstream (`d8c5b1d`, `b1c6f7e`). The exchange's
   `vendor/amcc` still holds an uncommitted copy of it; re-vendor from this
   repository rather than committing that copy.
2. Pilot three cards by hand through S0–S6: the rest of `Llist`, non-unique
   `Thash` (`cards/thash-nonunique.md`), `Smallstr`. Fix this guide and the
   template from what goes wrong; then write the runner.
