# Report: lary (the level array)

Card: `docs/port/cards/lary.md`. Branch `port/lary`. 2026-11-07. Every
emitted `Lary` function has a call specification, proved once for every
field (root- or row-owned, element with or without xrefs) and instantiated
for every schema.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `lary (S0): card` | the card: model, divergences, theorem list |
| S1, S2 | `lary (S1, S2): …` | `Amcc/Gen/Lary.lean` (ten functions); `Schema.lean` accepts `Lary` and emits it after the xrefs, like a pool; `Dmmeta.lean` orders a `Lary`'s element first; `scripts/ssim/lary.ssim`; fuzz |
| S4 | `lary (S4): RepL; …` | `LaryC.lean` (`RepL`, the level loop, `N`, `EmptyQ`, `qFind`, `Find`, `Last`, `rep_reads`), `LaryRemove.lean` |
| S4 | `lary (S4): AllocMem, AllocMaybe, Alloc proved` | `LaryAlloc.lean` |
| S5, S6 | last | `Statements.lean` section, `scripts/Statements.lean`, `randschema.py` draws `Lary`, `docs/API.md`, `docs/DIVERGENCE.md` §4.15, catalog, this report |

S3 was folded into S4: the statements were written in the card first and
proved without changing them, except that the call specifications are over
`RepL` with the levels `Ls` explicit (so a client can see the earlier rows'
addresses survive an `AllocMem`).

## Gates

- `lake build`: OK.
- `scripts/statements.sh`: 5657 theorems, standard axioms, 0 bad; 15 new
  call specifications recorded with `--update` (225 lines added to
  `docs/STATEMENTS.txt`, none removed or changed).
- `scripts/schema-proofs.sh --random 1 2 3 4 5`: every schema OK; `lary`: 129
  theorems, 56 functions covered, 0 not covered; seeds 1, 4 and 5 draw a
  `Lary` (one root-owned, two row-owned).
- `scripts/smoke.sh`: OK (the old `Templates/Lary.lean` goldens unchanged).
- `scripts/fuzz.sh scripts/ssim/lary.ssim 4000 1 2 3`: OK, 56/56 functions
  called; with `FAULT=7`: OK (`Alloc` not drawn under faults, as for every pool).

## Decisions

1. **One block per level, allocated on demand**; no `Init`. CSubset has no
   pointer arithmetic for `amc`'s carving of levels 0–3 out of one block, and
   zero is empty everywhere else in AMCC.
2. **The level by a loop** (`levSS`), proved once (`ex_levSS`) and used by
   `qFind` and `AllocMem`; `Find` calls `qFind`, `Last` calls `Find`,
   `AllocMaybe` calls `AllocMem`, `Alloc` is `Tpool.allocDef`, `RemoveAll`
   (with xrefs) calls `RemoveLast`: each theorem cites its callee's.
3. **The row is its leaves** (`Tary.Row`), so `AllocMem`'s slot holds
   whatever it held (zero on a new level, a removed row's leaves otherwise)
   and `AllocMaybe` states `zrow`.
4. **`Unxref` as the destructor**: with xrefs, the removals' theorems start
   from what the `Unxref` call leaves, as `Tpool.delete_after` does.

## Divergences

`docs/DIVERGENCE.md` §4.15: no preallocation, one block per level; the loop
in place of `bsr`; at most `2^31 - 1` rows; `E *` and `u32` types; `Unxref`
as the destructor.

## Not done

- `curs` (card `cursors`); a `VSch` view of a `Lary` pool (card `lary-view`:
  the view knows `Tpool` pools only); `Lary`'s emptiness inside a new `Tpool`
  row is not stated (`emptyRep` has no `Lary` case).
- The `Pool` catalog rows (`Alloc`, `AllocMaybe`) are left as they are: they
  are shared by every pool reftype; `Lary`'s are proved here.

## Shared files touched

`Amcc/Dmmeta.lean` (one condition in `Ctype.layoutDeps`), `Amcc/Gen/Schema.lean`
(`generated`, `emitField`, the pool filter), `Amcc/Gen/Statements.lean`
(`laryOps`, `larySpecs`, `larySection`, and one line each in `proved`,
`sectionOf`, `emitTerm`, the pool filter of `emit`, a `Lary` spec module's import),
`Amcc/Core.lean` (an import; the `Lary` spec modules import
`Amcc.Gen.LaryAlloc` themselves, so the checked-in schemas' files do not
change), `scripts/Statements.lean`, `scripts/randschema.py`,
`docs/API.md`, `docs/DIVERGENCE.md`, `docs/port/catalog.tsv`.
