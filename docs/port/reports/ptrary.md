# Report: ptrary (the array of row pointers)

Card: `docs/port/cards/ptrary.md`. Branch `port/ptrary`. 2026-11-07. Every
generated `Ptrary` function has a call specification, for `unique:Y` and
`unique:N`; `heaplike:Y`, xref over a `Ptrary`, and the C++-only or
cross-reftype functions go to other cards.

## Outcome

| catalog row | status |
|---|---|
| `Reserve`, `Insert`, `InsertMaybe`, `ScanInsertMaybe`, `InAryQ`, `Remove`, `RemoveAll`, `Find`, `qFind`, `qLast`, `N`, `EmptyQ` | proved |
| `Init` | excluded (zero is the empty array, `rep_zero`) |
| `First`, `Last`, `RemoveFirst`, `RemoveLast` | todo, card `ptrary-heaplike` |
| `Cascdel`, `Getary`, `Uninit`, `curs`, `oncecurs` | todo (other cards, as for `Llist`/`Thash`) |

Theorems (`Amcc.Gen.PtraryC.Pa`): `reserve_spec`, `insert_spec`,
`insert_reserved`, `insert_in`, `insertMaybe_spec`, `insertMaybe_in`,
`scanInsertMaybe_spec`, `scanInsertMaybe_in`, `remove_spec`, `remove_erase`,
`remove_out`, `removeAll_spec`, `find_spec`, `qFind_spec`, `qLast_spec`,
`n_spec`, `emptyQ_spec`, `inAryQ_spec`, `rep_zero`, `rep_frame`. Every one is
instantiated for each field in the schema's `<Stem>SpecN.lean`.

## Stages and commits

| stage | what |
|---|---|
| S0 | card |
| S1, S2 | the `dmmeta.ptrary` record (read, written, checked: required; `heaplike:Y` rejected), `Gen/Ptrary.lean`, `scripts/ssim/ptrary.ssim`, fuzz |
| S3, S4 | `PtraryC` (Rep, readers), `PtraryGrow` (`Reserve`, Bheap's proof on `Pa.Rep`), `PtraryIns`, `PtraryRem` (the compaction loop, `RemoveAll`), `PtraryProof` (`ScanInsertMaybe`) |
| S5, S6 | the statement generator's `Ptrary` section, `rep_zero`/`rep_frame`, `scripts/Statements.lean` list, `docs/API.md`, `docs/DIVERGENCE.md` §4.14, catalog, this report |

## Decisions

1. **One `Pa` with `uniq : Bool`** (as `ThashC.G.uniq`): `Rep`'s
   `unique:Y` conjunct (no duplicates, flags set, `SepOn`) sits under
   `uniq = true → …`; a `unique:N` array reads nothing of its rows.
2. **`Remove` compacts for both uniquenesses** (divergence §4.14): one loop
   proof (`compact`) gives `A.filter (· != q)`; for `unique:Y` that is
   `A.erase q` (`remove_erase`).
3. **`ScanInsertMaybe` calls `Insert`**, and `InsertMaybe` too, so their
   proofs reuse `insert_spec`. The scan's loop body is a block (the S4
   commit wraps it; the C gains a pair of braces only).
4. **`Pa` lives in the emitter file** (`Gen/Ptrary.lean`), so a schema's
   main generated module needs no new import; only a Ptrary's own spec
   module and a pool's spec module of a schema with a Ptrary import
   `PtraryProof`. The other checked-in schemas' generated files are
   byte-identical.

## Divergences

`docs/DIVERGENCE.md` §4.14: compaction instead of backward scan and
`memmove`; scan without `break`; allocate-copy-free growth; pointers for
references and `u32` for `N`; no `Init`; xref and `heaplike` rejected.

## Shared files touched (each a small append)

- `Amcc/Dmmeta.lean`: `AttrTag.ptrary`, `AttrData.ptrary`, their `name`/`tag`
  arms, `needsAttr .Ptrary`, `fits`, `checkAttrData` arm, `checkRecord` arm,
  `ptraryUnique`, four checker `#guard`s after the `tary` ones.
- `Amcc/Ssim/Schema.lean`: a `dmmeta.ptrary` head. `Amcc/Ssim/Checks.lean`:
  the tag in the total-registry example.
- `Amcc/Gen/Schema.lean`: import, `generated`, `emitField` arm.
- `Amcc/Gen/Statements.lean`: `ptraryOps` (before `Proved`), a `proved` arm,
  `ptrarySpecs`/`ptraryFun`/`ptrarySection` (before `ixDepth`), `sectionOf`,
  `emptyRep`, `emitTerm`, the `pa_` declaration, the spec module's `extra`
  import. No Thash part touched.
- `scripts/Statements.lean`: `ptrarySpecs` and one `isSpec` arm.
- `Amcc.lean`: `import Amcc.Gen.PtraryProof`.
- `docs/API.md` (a section before `Tary`), `docs/DIVERGENCE.md` (§4.14).

## Not done

- `ptrary-xref`: an `IxSpec` for `Ptrary` (needs `Gen/XrefIx.lean`, in
  flight elsewhere), then a `VIx` and view rules.
- `ptrary-heaplike`; `Cascdel`; cursors; `randschema.py` does not draw
  `Ptrary` fields yet.

## Gates (local, 2026-11-07)

| gate | result |
|---|---|
| `lake build` | pass (247 jobs) |
| `scripts/statements.sh` | 20 new entries recorded (additions only, 0 removed or changed); 5654 theorems, standard axioms |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK; `ptrary`: 109 theorems, 40 functions covered, 0 not covered |
| `scripts/smoke.sh` | pass |
| `scripts/fuzz.sh scripts/ssim/ptrary.ssim 4000 1 2 3` | OK, about 5750 operations per seed |
| same with `FAULT=7` | OK (seed 2 ends in an allowed trap) |
