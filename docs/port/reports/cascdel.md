# Report: cascdel (`Cascdel` of `Llist`, `Thash`, `Ptrary`; `Thash.GetOrCreate`)

Card: `docs/port/cards/cascdel.md`. Branch `port/cascdel`. 2026-11-07.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `cascdel (S0): card` | the card |
| S1, S2 | `cascdel (S1, S2): …` | `dmmeta.cascdel` read, printed, checked (`Dmmeta.lean`, `Ssim/Schema.lean`); `Amcc/Gen/Cascdel.lean` (`llistDef`, `ptraryDef`, `thashDef`); emitted after the pools (`Schema.cascdels`); `scripts/ssim/cascdel.ssim`; the fuzzer counts a `Cascdel`'s element rows as freed |
| S4 | `cascdel (S4): …` | `Amcc/Gen/CascdelProof.lean`: `llist_after`, `ptrary_after`, `thash_after` (with `rep_stable`) |
| S5 | `cascdel (S5): …` | a spec module per `Cascdel` (`Statements.cascdelSection`), statements list |
| S1–S5 | `cascdel (S1-S5): Thash.GetOrCreate …` | `getOrCreateDef`, emitted for every chained root scalar-key hash with an xref and a root `Tpool`; `getOrCreate_found`, `_created`, `_refused`, `_noMem`; a spec module each |
| S5, S6 | last | checked-in schemas regenerated, `randschema.py` draws `dmmeta.cascdel`, `docs/API.md`, `docs/DIVERGENCE.md` §4.18, catalog, card, this report |

## Rows

- `proved`: `Llist.Cascdel`, `Thash.Cascdel`, `Thash.GetOrCreate`.
- `excluded`: `Thash.Uninit` (AMCC runs no destructors).
- `todo` (card `cascdel`): `Ptrary.Cascdel`. `ptrary_after` is proved and the
  generator handles it, but AMCC rejects an xref over a `Ptrary` until card
  `ptrary-rest` lands, and without one `Delete` would not take the row out,
  so the checker refuses `dmmeta.cascdel` on a `Ptrary` for now.

## Decisions

1. **`Cascdel` only with `dmmeta.cascdel`**, as `amc`: the record is read and
   kept; the checked-in schemas have none, so their files changed only for
   `GetOrCreate`.
2. **`Delete`'s effect as a hypothesis on a client invariant `I`** (the
   `Lary.removeAll_after` form). A generic discharge would need every index
   of the element for every row in turn — a view-level `Delete` of an indexed
   row, which does not exist yet. The client discharges each step with
   `delete_spec` (the row leaves every index: `Ix.dl`).
3. **`Thash`'s walk** deletes bucket `b`'s head while it has one; the
   invariant is that every remaining row's stored hash places it at or past
   `b`, which needs `I` to keep the bucket count, pointer and stored hashes
   (`Remove` writes none of them).
4. **`GetOrCreate`** is emitted whenever `amc` would (no record) for a root
   hash with a scalar key; each of its four cases is stated from its
   callees' answers — the full composition with `xrefMaybe_spec` needs every
   index's `Ix` data for the new row, which only a schema's xref section has.
   A refusal traps with code 7; the fuzzer drops such draws, as `FindX`'s.

## Gates

- `lake build`: OK.
- `scripts/statements.sh`: 5,959 theorems, standard axioms, 0 bad; 8 new
  call specifications added to `docs/STATEMENTS.txt` (144 lines added, none
  removed or changed).
- `scripts/schema-proofs.sh --random 1 2 3 4 5`: every schema OK; `cascdel`
  286 theorems, 109 functions covered, 0 not covered; `round1` 148 covered
  (+2 `GetOrCreate`), `wide` 203 (+2), `library` 247 (+3); random seeds 1, 3, 5
  draw `dmmeta.cascdel` records.
- `scripts/smoke.sh`: OK.
- `scripts/fuzz.sh scripts/ssim/cascdel.ssim 4000 1 2 3`: OK (101/105
  functions called; every `Cascdel` and `GetOrCreate` drawn); `FAULT=7`: OK.
  Also `round1`, `wide` 1 seed, `library` with `FAULT=7`: OK.

## Divergences

`docs/DIVERGENCE.md` §4.18.

## Shared files touched (each in a section tagged `card cascdel`)

`Amcc/Dmmeta.lean` (`AttrTag.cascdel`, `AttrData.cascdel`, `cascdelQ`,
`cascdelPool?`, `xrefReaches`, the `fits` row, the `checkRecord` arm),
`Amcc/Ssim/Schema.lean` (reader entry), `Amcc/Gen/Schema.lean` (`cascdels`,
`cascdelDef`, `getOrCreateOf`, `getOrCreates`, the `funs` line),
`Amcc/Gen/Statements.lean` (`cascdelIxs`, `cascdelSection`, `getOrCreate*`,
the late modules in `emit`), `Amcc/Gen/Fuzz.lean` (`cascFreed`, the
`GetOrCreate` trap), `Amcc/Core.lean` (an import), `scripts/Statements.lean`,
`scripts/randschema.py`, `docs/API.md`, `docs/DIVERGENCE.md`,
`docs/port/catalog.tsv`; regenerated `Amcc/Generated/{Round1,Wide,Library}*`.
