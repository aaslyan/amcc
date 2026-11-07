# Report: bheap-rest (the rest of the binary heap)

Card: `docs/port/cards/bheap-rest.md`. Branch `port/bheap-rest`. 2026-11-07.
Every `Bheap` function AMCC now emits has a call specification, proved once
for every field (root- or row-owned, any `inscond`) and instantiated for
every schema.

## Outcome

| catalog row | status |
|---|---|
| `EmptyQ`, `ElemLt`, `ElemLtval`, `RemoveAll`, `Reheap`, `ReheapFirst`, `Set`, `SetIfBetter`, `Dealloc`, `Upheap`, `Downheap` | proved |
| `Init`, `Uninit` | excluded (zero is empty, `Bh.rep_zero`; no destructors, `Dealloc` is the release) |
| `Cascdel`, `Compact` | todo, cards `bheap-cascdel`, `bheap-compact` (`dmmeta.cascdel` / `fcompact` not read) |
| `curs`, `unordcurs` | todo, card `cursors` |

Theorems (`Amcc.Gen.BheapC.Bh`): `upheap_spec`, `downheap_spec`,
`emptyQ_spec`, `elemLt_spec`, `elemLtval_spec`, `removeAll_spec`,
`reheap_in`, `reheap_new`, `first_top`, `reheapFirst_spec`,
`reheapFirst_empty`, `set_in`, `set_new`, `setIfBetter_in`,
`setIfBetter_new`, `dealloc_spec`; the list law `BheapModel.reheap_heap`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `bheap-rest (S0): card` | the card |
| S1, S2 | `bheap-rest (S1, S2): …` | `Gen/BheapRest.lean` (nine functions, `emitAll`), `Schema.lean` (`bheapCond`, the `Bheap` arm), `Fuzz.lean` (guards), `scripts/ssim/sched.ssim` |
| S4 | `bheap-rest (S4): Reheap, …` | `BheapReheapModel.lean`, `BheapReheap.lean`, `BheapClear.lean` |
| S4 | `bheap-rest (S4): Dealloc, Set, SetIfBetter …` | `BheapSet.lean`; `Bh.cond`; `Set`'s key restore |
| S5, S6 | `bheap-rest (S5, S6): …` | `Statements.lean`, `scripts/Statements.lean`, `Amcc.lean`, regenerated `Round1*`/`Wide*`, `docs/API.md`, `docs/DIVERGENCE.md` §4.19, catalog, this report |

S3 was folded into S4: statements written in the card, proved as stated,
except two changes recorded in the card's divergences: `Set` gained the key
restore (below), and the depths are `d + 3`/`d + 4` for `Set`/`SetIfBetter`.

## Decisions

1. **A key change as a frame.** `Reheap` runs on a memory where `Rep` no
   longer holds (the key moved). Its precondition is `Rep m₀ o rs` and
   `PWrites (keyW q) m₀ m`; the list law `reheap_heap` takes a heap under
   the old keys with one position's key changed. `reheap_in` adapts
   `remove_spec`'s walk proof with the hole at `q`'s own slot.
2. **Composition.** `Reheap` calls `Insert` for a new row, `ReheapFirst`
   calls `Reheap`, `Set` calls `Reheap`/`Remove`, `SetIfBetter` calls
   `ElemLtval` and `Set`, `Dealloc` calls `RemoveAll`: each theorem cites its
   callee's.
3. **`Set` reads the `inscond`** (`Bh.cond`, `Xref.condV`), as `amc` does. When
   it fails, the old key is put back around `Remove` (which never reads it),
   so `remove_spec` applies unchanged; the result is `amc`'s.
4. **`Upheap`/`Downheap` registered**: `upheap_spec`/`downheap_spec` are the
   walks' theorems with `Valid` first; their `internal` flag in `bheapOps` is
   now `false`, so the schema files say "call specification".
5. **`first_top`** returns the row in slot 0 (`Top`), which `ReheapFirst`
   needs; `first_spec` is unchanged.

## Divergences

`docs/DIVERGENCE.md` §4.19: `Reheap` via `Insert`; `ReheapFirst` via `Reheap`
and `0` on empty; `Set`/`SetIfBetter` for every `Bheap`, named after the
field, the key restore; `ElemLt`/`ElemLtval` without parent; `RemoveAll`
first to last; `Dealloc` frees only an allocated block.

## Gates

- `lake build`: OK.
- `scripts/statements.sh`: 5979 theorems, standard axioms, 0 bad; 16 new call specifications recorded with `--update` (451 lines added to `docs/STATEMENTS.txt`, none removed or changed).
- `scripts/schema-proofs.sh --random 1 2 3 4 5`: every schema OK; `sched`: 197 theorems, 76 functions covered, 0 not covered; `round1` and `wide` regenerated (their "not covered" are the `Atree` ones, as before); `rnd5` draws a `Bheap`.
- `scripts/smoke.sh`: OK.
- `scripts/fuzz.sh scripts/ssim/sched.ssim 4000 1 2 3`: OK, 70/70 functions called; with `FAULT=7`: OK (seed 1 ends in a trap, as a refused growth may); `round1.ssim 4000 1`: OK, 127/127.

## Shared files touched (each a small append, tagged `card bheap-rest`)

- `Amcc/Gen/Schema.lean`: an import, `bheapCond`, the `Bheap` arm of `emitField`.
- `Amcc/Gen/Statements.lean`: entries appended to `bheapOps` and `bheapSpecs`
  (and `Upheap`/`Downheap`'s internal flag), `opFun` arms, `emitTerm`'s
  `Bheap` arm, the `bh_` definition's `cond`, the spec module's import.
- `Amcc/Gen/Fuzz.lean`: `Reheap`, `Set`, `SetIfBetter` guarded for a `via` index.
- `Amcc/Gen/BheapC.lean` (Bheap's own): `Bh.cond` with default `true`.
- `scripts/Statements.lean`, `Amcc.lean`, `docs/API.md`, `docs/DIVERGENCE.md`,
  `docs/port/catalog.tsv`.

## Not done

- `Cascdel`, `Compact` (attributes not read), cursors.
- A view rule for `Reheap`/`Set` (`bheapV` covers `Insert`/`Remove` only);
  `XrefBheap` is untouched.
