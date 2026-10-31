# Report: llist-rest (pilot 1)

Card: `docs/port/cards/llist-rest.md`. Branch `port/llist-rest`. 2026-10-31.

## Outcome

| catalog row | status |
|---|---|
| `Llist.RemoveAll`, `Llist.qLast` | proved |
| `Llist.RotateFirst`, `Llist.DestructiveFirst`, `Llist.Init` | excluded (reasons in the card) |

New theorems: `rep_removeAll`, `rep_qLast`, `qLast_spec`, `EncE.of_pw`
(a row outside the written rows keeps its links), `args_own`,
`removeAllDef_body`. Strengthened: `rep_removeFirst` (the old head reads
unlinked). Recorded with it: `Tpool.allocMaybe_pop` (states `next` is kept;
strengthened by `f009c91`, whose commit did not update `docs/STATEMENTS.txt`).

## Gates

| stage | gate | result | wall time |
|---|---|---|---|
| S1 | `lake build Amcc.Gen.Llist`; C prints | pass | < 1 min |
| S2 | `fuzz.sh many 4000 1 2 3` | pass, 28/28 functions called (11 `RemoveAll`, 18 `qLast`) | 32 s |
| S3–S4 | `lake build Amcc.Gen.LlistProof`, no `sorry` | pass after 6 builds | ~25 min |
| S5 | full build | pass (215 jobs) | 40 s |
| S5 | `schema-proofs.sh --random 1 2 3 4 5` | pass: 6 checked-in schemas and 5 random | 1 min 46 s |
| S5 | `fuzz.sh` on round1, wide, library, shop; `FAULT=7` on many | pass | ~4 min |
| S5 | `statements.sh` | 4 facts changed, all recorded; 5013 theorems, standard axioms | ~5 min |

Tokens: not measured in this pilot (the runner should record them).

## What the pilot teaches the process

1. **Statements first worked.** Stating `rep_removeAll` exposed two
   preconditions before any proof: the count is a `u32`, so the list must be
   shorter than 2^32; and the frame of an earlier removal had to cover a row
   that may be its own list's owner (a schema can make a row own a list of its
   own type), which the proof handles by field names, not by `o ≠ q`.
2. **Reusing a proved call kept the hard part small.** `RemoveAll` as a loop
   of `RemoveFirst` made the proof a loop invariant over one proved call; the
   only new memory reasoning is `EncE.of_pw`, which other list operations can
   reuse. The guide should say: prefer composing proved functions in a new
   function over a fresh low-level body, unless performance requires otherwise.
3. **Small shared helpers get duplicated.** `args_own` here is
   `Bheap.args_nil` again; it belongs in `Gen/Calls.lean`. Add to the guide:
   search `Calls.lean`, `Logic/Ex.lean` and the other templates for a helper
   before writing one; when one is found in a template file, move it to
   `Calls.lean` (a shared-file append).
4. **The card's "files to read" was short by three:** `Gen/Calls.lean`
   (`frame_fnPV` for locals that start at a constant, `frame_get`),
   `Logic/Ex.lean` (`callAt_none`, `ex_forN_inv`, `ex_cons`), and the
   `Rep`/`Chain` definitions in `LlistModel.lean`. The template should list a
   standard set for every card.
5. **`statements.sh` is the slowest gate** (about five minutes) and found an
   unrecorded change from an earlier commit. Run it in S5 only, and make every
   commit that changes a statement run `--update` (a pre-commit check).
6. **Generated files changed for every schema with a list** (two more
   functions per list). Expected; the exchange's `store_gen.c` will gain them
   at its next re-vendor, which changes its generated-file hashes (witnesses,
   `gen-store --check`).

## Deferred

- `vex_removeAll` (a client rule on the database view) — card
  `llist-view-removeall`.
- `Cascdel`, cursors, the other list flavours — their own cards.
