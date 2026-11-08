# Report: tier3-last (the last tier-3 rows)

Card: `docs/port/cards/tier3-last.md`. Branch `port/tier3-last` (from
`main` `dc12862`). 2026-11-07. With this card no tier-3 row of the catalog is
`todo`.

## Outcome

| catalog rows | status |
|---|---|
| `Tary.Getary`, `Addary`, `Insary`, `Setary2` (card `elem-span`) | proved: an element span is an array pointer plus a count; no CSubset change |
| `Bheap.Cascdel` | proved (`dmmeta.cascdel` now fits a `Bheap`) |
| `Tary.Eq`, `Tary.Cmp` (card `ccmp`) | excluded: they need `dmmeta.ccmp` (a ctype-level record), the element's `Ctype.Eq`/`Cmp` (tier 5), a signed `int` result, and typed rows in `RepB`; four of the five corpus fields are a `Tary` of a scalar, which AMCC does not generate |
| `Bheap.Compact` | excluded: needs `dmmeta.fcompact` (no corpus field has one) and `ReallocMem` |
| `Val.Init`, `Bitfld.Init` (card `dflt`) | excluded: a new row is cleared to zero and every allocation theorem says so; a non-zero `dflt` is now **rejected** by the reader instead of silently ignored |

Theorems: `Tary.getary_spec`, `addary_spec`, `addary_alias`, `insary_spec`,
`insary_alias`, `setary2_spec`, `setary2_alias` (with the steps
`fill_loop`, `fill_step`, `Src.keep`, `Src.blk`, `Src.opW`, `RepB.srcV`,
`x_alias`, `tp_alias`); `Cascdel.bheap_after`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S1–S4 `Bheap.Cascdel` | `tier3-last (S1-S4 bheap-cascdel): …` | `Cascdel.bheapDef`, `Gen/CascdelBheap.lean`, `fits`, `cascdelDef`/`cascdelTerm`/`cascdelSection`; test schema; `schema-proofs.sh <file>` |
| S1–S5 `elem-span` | `tier3-last (S1-S5 elem-span): …` | `Gen/Seq.lean` (`spanFuns`), `Gen/TarySpan.lean`, statement generator, `scripts/Statements.lean`, fuzzer |
| S5 | `tier3-last (S5): …regenerated` | checked-in `Round1*`, `Wide*`, `Library*` regenerated (new `Tary` functions and their statements) |
| S6 | `tier3-last (S6): …` | `dflt` check in `Ssim/Schema.lean`, API, DIVERGENCE §4.25, catalog, card, this report |

S0 (the card) was written at the end, from the decisions taken; S3 was folded
into S4 as in the earlier cards.

## Decisions

1. **The span as two values.** `E (*)[N]` is already the type of
   `<f>_elems`, so `Getary` returns that field and the copy functions take it
   with a `u32` count. No new CSubset type, value or rule. The cost: only a
   span from the start of a block can be passed (no `aryptr(elems + i, k)`).
2. **Composition.** `Addary` = `AllocN` + copy loop, `Insary` = `AllocNAt` +
   the same loop (`fill_loop`, proved once), `Setary2` = `RemoveAll` +
   `Addary`. Growth, positions and traps come from the cited theorems.
3. **The alias check** compares the source with the block (trap 8), since
   that is the only overlap a pointer to the start of a block can have; it
   runs only for a non-empty source, as `amc`'s.
4. **`Bheap.Cascdel` takes the top** (`First`) each round; the hypothesis on
   `Delete` is stated for any row of the set, so the client's discharge does
   not depend on the order.
5. **`ccmp`: no minimal version here.** The element comparison is the
   tier-5 `Ctype.Eq`/`Cmp`, and stating it needs a typed-row invariant
   `RepB` does not have; doing it once there serves `Tary`, `Inlary` and the
   tier-5 rows.
6. **`dflt` rejected, not ignored.** Before this card a schema with
   `dflt:true` was accepted and generated code that starts the field at
   zero. The reader now rejects any `dflt` other than `""`, `0`, `false`. No
   checked-in or random schema uses one.

## Divergences

`docs/DIVERGENCE.md` §4.25.

## Gates (local, 2026-11-07)

| gate | result |
|---|---|
| `lake build` | pass |
| `scripts/schema-proofs.sh scripts/ssim/tier3_last.ssim` | OK: 275 theorems, standard axioms; 108 functions covered, 0 not covered |
| `scripts/fuzz.sh scripts/ssim/tier3_last.ssim 2000 1` | OK: 2675 operations, 89/90 functions called (`Db_tick2_Addary` not drawn on that seed) |

Not run (left to the batch): `--random`, the other schemas, `statements.sh`,
`FAULT` fuzz. The checked-in `Round1*`, `Wide*`, `Library*` were regenerated
with the generator (their `Tary` fields gain the four functions).

## Shared files touched (each a small, tagged append, `tier3-last`)

- `Amcc/Dmmeta.lean`: `fits .cascdel` accepts `.Bheap`.
- `Amcc/Ssim/Schema.lean`: the `dflt` check in the `dmmeta.field` reader.
- `Amcc/Gen/Schema.lean`: `cascdelDef .Bheap`.
- `Amcc/Gen/Seq.lean` (`Tary`): `trapAlias`, `spanT`, `getaryDef`,
  `aliasChk`, `fillBody`, `spanLs`, `insaryLs`, `addaryDef`, `insaryDef`,
  `setary2Def`, `spanFuns`; `emit` appends `spanFuns`.
- `Amcc/Gen/Cascdel.lean`: `bheapDef`.
- `Amcc/Gen/Statements.lean`: `opFun` arms, `tarySpanOps` (appended to the
  `.Tary` ops row), `tarySpanSpecs` (iterated by `tarySection`), the `Tary`
  spec module's import, `cascdelTerm`/`cascdelSection` `Bheap` arms, the
  cascade module's import.
- `Amcc/Gen/Fuzz.lean`: `Getary`'s result is a `[]E` handle, drawn for an
  `E (*)[N]` argument; `spanCount`/`spanOk` (a count within the source's
  `n`); trap 6/8 of the span calls not kept; weights; the C driver's
  `arg_ptr`/`put_ptr` for array pointers.
- `Amcc/Core.lean` (two imports), `scripts/Statements.lean`
  (`tier3LastSpecs`), `scripts/schema-proofs.sh` (schema files as
  arguments), `docs/API.md` (two subsections), `docs/DIVERGENCE.md` (§4.25),
  `docs/port/catalog.tsv` (10 rows).
- New: `Amcc/Gen/TarySpan.lean`, `Amcc/Gen/CascdelBheap.lean`,
  `scripts/ssim/tier3_last.ssim`.

`scripts/randschema.py` is unchanged: a random schema gets the span
functions on any `Tary` it draws, but no `Bheap` cascade.

## Not done

- `ccmp` (`Tary`/`Inlary` `Eq`, `Cmp`): after tier 5's `Ctype.Eq`/`Cmp`.
- A span into the middle of an array.
- View-level rules for the span functions (called directly, as the rest of
  `Tary`).
