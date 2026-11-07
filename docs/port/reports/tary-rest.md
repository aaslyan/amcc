# Report: tary-rest (the rest of `Tary`)

Card: `docs/port/cards/tary-rest.md`. Branch `port/tary-rest`. 2026-11-07.
Every `Tary` function that was still `todo` is now `proved`, `excluded`
with a reason, or assigned to a named later card. Each new function has a
call specification. It is proved once for every field, root- or row-owned,
and instantiated for every schema.

## Outcome

| catalog rows | status |
|---|---|
| `EmptyQ`, `Max`, `Last`, `qLast`, `RemoveLast`, `Remove`, `AllocN`, `AllocNVal`, `AllocNAt`, `AllocAt`, `Setary` | proved |
| `Init`, `Uninit`, `RowidFind`, `AssignAryptr`, `CtorAryptr`, `rowid_Get` | excluded (card §1) |
| `Getary`, `Addary`, `Insary`, `Setary2` | todo, card `elem-span` (an `aryptr` of structs) |
| `Eq`, `Cmp` | todo, card `ccmp` |
| `Print`, `ReadStrptrMaybe` | todo, card `tary-ssim` |
| `curs` | todo, card `cursors` |

Theorems (`Amcc.Gen.Tary`): `emptyQ_spec`, `max_spec`, `last_spec`,
`qLast_spec`, `removeLast_spec`, `remove_spec`, `allocN_spec`,
`allocNVal_spec`, `allocNAt_spec`, `allocAt_spec`, `setary_spec`,
`setary_self`. They rest on these steps: `RepB.wrN`, `RepB.leafW`,
`copy_row`, `zero_row`, `opW_next`, `sepT_keep`, `rep_keep`, and the lists
`shD`, `shU`, `clr` with their closed forms.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `tary-rest (S0): card` | the card |
| S1, S2 | `tary-rest (S1, S2): …` | eleven functions in `Gen/Seq.lean` (`restFuns`); `scripts/ssim/tary_rest.ssim`; the fuzzer does not draw a trap-6 position |
| S4 | `… EmptyQ, Max, Last, qLast, RemoveLast, Remove proved; …` | `TaryRest.lean` |
| S4 | `… AllocN, AllocNVal proved` | `TaryAllocN.lean` |
| S4 | `… AllocNAt, AllocAt proved` | `TaryShift.lean` |
| S4 | `… Setary proved …` | `TaryCopy.lean` |
| S5, S6 | last | statements generator, `scripts/Statements.lean`, `randschema.py`, regenerated `Round1*`/`Wide*`, `Core.lean`, API, DIVERGENCE §4.16, catalog, this report |

S3 was folded into S4. The statements were written in the card first and
proved as written. Two were sharpened while proving: `allocAt_spec` gives
its trap alternatives directly, and `setary_spec` names its separation
`SepT`.

## Decisions

1. **Composition over new loops.** `AllocN` is `Reserve` followed by `k`
   calls of `Alloc` (`alloc_room`). `AllocNAt` calls `AllocN` and `AllocAt`
   calls `AllocNAt`. `Setary` calls `RemoveAll`, `Reserve` and `Alloc`. Each
   theorem cites its callee's, so growth is proved only in the core.
2. **Two row steps.** `copy_row` and `zero_row` turn a run of leaf
   assignments into `L.set d _` on the representation. The loops of
   `Remove`, `AllocNAt`, `AllocNVal` and `Setary` are all invariants over
   those steps plus pure list lemmas.
3. **Pointers for `aryptr`.** A function returns the first inserted element,
   or `NULL` when nothing is inserted at the end.
4. **`Setary(x, x)` empties the array**, as `amc`'s does, because
   `RemoveAll` runs first. This is stated as `setary_self`.

## Divergences

`docs/DIVERGENCE.md` §4.16 covers:
- pointers instead of `aryptr` and references;
- composition of the proved calls;
- the position check before `Reserve` (trap 6);
- shifts done as loops of element copies;
- no destructors;
- `AllocNVal` with `val` inside the array left unspecified.

## Shared files touched (each a small, tagged append)

- `Amcc/Gen/Seq.lean`, `Tary` namespace: the new defs, and `emit` appends
  `restFuns`.
- `Amcc/Gen/Fuzz.lean`: `run` rejects a trap-6 `AllocNAt`/`AllocAt`.
- `Amcc/Gen/Statements.lean`:
  - new `taryRestOps` and `taryRestSpecs` sections;
  - the `.Tary` ops row appends `taryRestOps`;
  - `tarySection` also iterates `taryRestSpecs` and accepts `!G` (`rfl`);
  - `opFun` gains `SetarySelf`;
  - a `Tary` spec module imports `TaryShift` and `TaryCopy`.
- `Amcc/Core.lean`: two imports.
- `scripts/Statements.lean`: `taryRestSpecs` and one `isSpec` arm.
- `scripts/randschema.py`: a row-owned `Tary` (`trec`) half the time, from
  its own random stream.
- `docs/API.md`: a subsection after `Tary`. `docs/DIVERGENCE.md`: §4.16.
- `docs/STATEMENTS.txt`: additions only.
- `docs/port/catalog.tsv`: the 25 `Tary` rows.

## Gates (local, 2026-11-07)

| gate | result |
|---|---|
| `lake build` | pass |
| `scripts/statements.sh` | 5954 theorems, standard axioms, 0 bad; 13 new entries (344 lines added, 0 removed or changed), recorded |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK, standard axioms; `tary_rest`: 93 theorems, 39 functions covered, 0 not covered; `round1`/`wide`'s not-covered are `Atree` only, as before; random seeds 1, 4, 5 draw a `Tary` (seed 5 a row-owned one) |
| `scripts/smoke.sh` | pass (checked-in `Round1*`, `Wide*` regenerated and equal) |
| `scripts/fuzz.sh scripts/ssim/tary_rest.ssim 4000 1 2 3` | OK, about 4700 operations per seed, 39/39 functions called |
| same with `FAULT=7` | OK (each seed ends in an allowed trap) |
| `fuzz.sh` on `round1`, `wide`, `library` (2000, seeds 1 2) | OK |

## Not done

- `elem-span` (a CSubset span of elements), `ccmp`, `tary-ssim`, `cursors`.
- No view-level (`VSch`) rules for the new functions; clients call them
  directly.
