# Card: <id> — <one-line title>

Copy this file to `docs/port/cards/<id>.md` and fill every section. A
section that does not apply says `n/a` and why. The guide is
`docs/port/PORTING-GUIDE.md`; an agent working this card reads the guide,
this card, and the files listed in §8 — nothing else is needed.

## 0. Header

| | |
|---|---|
| id | `<id>` (kebab case; the branch is `port/<id>`) |
| reftype | `<Reftype>` (and `dmmeta` attribute records it reads) |
| catalog rows | `<Reftype>.<Func>`, … — every row this card moves to `proved` or `excluded` |
| tier | 1–5 (catalog) |
| depends on | cards that must be `proved` first, or `none` |
| reference template | the existing AMCC template to copy (`Llist`, `Thash`, `BheapC`, `Tpool`, …) |
| shared files touched | from: `Statements.lean`, `Schema.lean`, `Dmmeta.lean`, `View/Ix.lean`, `View/Read.lean`, `View/Laws.lean`, `View/Tactic.lean`, `docs/API.md` |
| budget | S1–S2 _h, S3 _h, S4 _h, S5 _h (defaults in the guide §6) |
| status | `todo` / `S0` … `S6` / `proved` / `blocked: <reason>` |

## 1. Scope

- In: the functions this card generates and proves.
- Excluded, each with a reason (C++-only, out of CSubset, replaced by an
  existing AMCC function, …).
- Schema attributes accepted, and the ones still rejected (with the exact
  rejection message).

## 2. `amc`'s behavior (the reference)

One row per public function, read from `~/openacr/cpp/amc/<file>.cpp`
(`tfunc_<Reftype>_<Func>`):

| function | arguments | precondition | effect on the structure | returns | `amc` source |
|---|---|---|---|---|---|

Then: what `amc` leaves unspecified (iteration order, which duplicate a find
returns, behavior on misuse), and every place AMCC will diverge, with the
reason. Each divergence also goes into `docs/DIVERGENCE.md`.

## 3. The abstract model (L3)

- The pure Lean type the structure means (a list in insertion order, a
  sorted list by key, a multiset, a byte string of bounded length, …).
- Each function as a function or relation on that model. Where `amc` leaves
  a choice open, the model states a relation ("returns some row whose key is
  `k`"), never an arbitrary deterministic choice.
- The representation invariant `Rep m o v`, in words: which fields and blocks
  hold what, what is separate from what.

## 4. The CSubset shape (L2)

- The functions emitted, their parameters and locals, the `amc` function each
  corresponds to; internal helpers marked internal.
- Loops and their bounds (`forN` / `forW`), allocation (`Stmt.alloc`) and
  what a refusal does, traps and their codes.
- Anything CSubset lacks that this needs (then a separate CSubset card comes
  first, in `depends on`).

## 5. Theorems

Every theorem with its name and its statement in one or two lines. The S3
gate checks the Lean statements against this list.

### 5.1 Call specifications (L4), one per public function
### 5.2 Index / xref (L5): `IxSpec` fields, `XrefMaybe`/`Unxref` interplay (or n/a)
### 5.3 View (L6): `VIx` fields, read rules, write rules, cursor/tactic rules in `Amcc/View/Tactic.lean` (or n/a)
### 5.4 Laws (L7): on the model, re-exported per schema (prove view-level and client operations with `Amcc.View.Tactic`: `vsteps`, `vcall_*`, `vexr_cursor_while`)
### 5.5 Requirement properties: stated from `amc`'s documented behavior (§2) or the client's requirement, not from the emitted code; arithmetic in `Nat` (`.toNat`), never the machine width (`docs/CLIENT-TACTIC.md` §5.1)
### 5.6 Strengthenings of existing theorems (if any)

## 6. Tests

- Test schema `scripts/ssim/<id>.ssim`: what it contains and why (owners: the
  root, a row, an inline array element; several indexes on one table).
- Differential: `scripts/fuzz.sh scripts/ssim/<id>.ssim <ops> <seeds>`; with
  `FAULT=k` when the construct allocates.
- Acceptance: `scripts/schema-proofs.sh --random <seeds>`, after
  `scripts/randschema.py` can draw the construct (extend it in this card).
- Checker tests: the `Dmmeta.lean` examples that accept or reject the
  attributes (update any test that expected the old rejection).
- `#eval` checks of the model against the emitted C on small cases, where
  they make a failing proof easier to locate.
- Requirement oracle: the gate's reference computes in a wider type
  (`__uint128_t`) and includes inputs at each overflow boundary; the card's
  previous (or a planted) buggy variant must fail the gate.

## 7. Acceptance checklist

- [ ] every catalog row in §0 is `proved` or `excluded` with a reason
- [ ] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [ ] S5 gate passed on the build server (full build, `schema-proofs.sh --random 1 2 3 4 5`, `fuzz.sh`, `statements.sh`)
- [ ] `docs/API.md` section added; `docs/DIVERGENCE.md` lines added
- [ ] report written (`docs/port/reports/<id>.md`)

## 8. Files to read

The minimum an agent needs, by stage: the reference template's files (guide
§3), the `amc` source functions, `Amcc/View/Tactic.lean` +
`Amcc/View/ShopCheckout.lean` (for S4 view/client proofs), and the shared
files' relevant sections.

## 9. Open questions

Questions for the owner, each with the default the agent takes if there is
no answer. A card never waits for an answer.
