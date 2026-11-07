# Report: inlary-rest (the rest of `Inlary`)

Card: `docs/port/cards/inlary-rest.md`. Branch `port/inlary-rest`. 2026-11-07.
Before this card AMCC's `Inlary` was `amc`'s fixed form only (`min = max`),
and a `min < max` field was read as fixed. The card adds `Max` to the fixed
form and `amc`'s counted form (`min = 0 < max`: a pool with a count), with
every function proved once for every field and instantiated for every schema.

## Outcome

| catalog row | status |
|---|---|
| `AllocMem`, `EmptyQ`, `Find`, `Max`, `N`, `RemoveAll`, `RemoveLast`, `rowid_Get` (and `qFind`, already proved) | proved |
| `Cmp`, `Eq` | excluded (need `ccmp` and element comparison, which AMCC does not generate) |
| `Fill` | excluded (struct assignment is not in CSubset; copying would duplicate inner index heads) |
| `Getary`, `Setary` | excluded (an `aryptr` of elements; CSubset's span is of bytes; a scalar `Inlary` has no functions: card `inlary-scalar`) |
| `Init`, `Uninit`, `RowidFind` | excluded (zero is empty; no destructors; C++ reflection) |
| `Print`, `ReadStrptrMaybe` | todo, card `ssim-inlary` |
| `curs` | todo, card `cursors` |

`N` was marked `emitted` though the fixed form's `n_spec` already existed
and was registered. The catalog row had not been updated. It is now `proved`
for both forms.

Theorems (`Amcc.Gen.Inlary`, `Amcc/Gen/InlaryVarProof.lean`): `max_spec`,
`nV_spec`, `emptyQ_spec`, `findV_spec`, `rowidGet_spec`, `allocMem_spec`,
`allocMaybe_spec`, `alloc_spec`, `removeLast_spec`, `removeLast_empty`,
`removeLast_after`, `removeAll_spec`, `removeAll_after`, `repN_reads`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `inlary-rest (S0): card` | the card |
| S1, S2 | `inlary-rest (S1, S2): …` | `Amcc/Gen/InlaryVar.lean` (`maxDef`, the counted form `emitV`); `Schema.lean` emits it, as a pool, after the xrefs, and rejects `0 < min < max`; `scripts/ssim/inlary.ssim`; `Fuzz.lean` leaves a counted `Inlary`'s `Alloc` undrawn |
| S3, S4 | `inlary-rest (S3, S4): …` | `InlaryVarProof.lean`, all 25 theorems in one pass |
| S5, S6 | last | `Statements.lean` section, `scripts/Statements.lean`, `randschema.py`, `Core.lean` import, round1/wide regenerated (gain `Max`), docs, catalog |

S3 was folded into S4: the statements in the card were proved as written,
except that `AllocMaybe`/`Alloc` take one more hypothesis, that element `n`'s
leaves can be read when there is room.

## Decisions

1. **The model is the count.** The live elements are `elemP o f i`, `i < n`,
   each an ordinary object, so an operation on an index inside an element
   leaves `RepN` (one field) unchanged. The elements' readability is `ArrOk`,
   which is separate from `RepN`.
2. **`Lary`'s functions are reused** for `N`, `EmptyQ`, `AllocMaybe`,
   `RemoveLast` and `RemoveAll`. They read only `<f>_n` and call
   `qFind`/`AllocMem` by name. `Alloc` is `Tpool.allocDef`. The proofs are this
   card's own, over `RepN`.
3. **`rowid_Get` by a loop** over the room that compares addresses (CSubset has
   no pointer subtraction).
4. **The fixed form gains `Max`** (as `amc` does). The checked-in `round1` and
   `wide` schemas each get one function and one theorem.

## Divergences

`docs/DIVERGENCE.md` §4.16: storage is `E f[max]` plus `u32 f_n`, and
`pool.ssim`'s `min:0 max:4` is now counted; `0 < min < max` is rejected;
`rowid_Get` is a loop that returns `0` for a non-element; `u32` counts, `E *`
returns, and `Max` takes no parent; `Unxref` is the destructor.

## Gates (local, 2026-11-07)

| gate | result |
|---|---|
| `lake build` | pass (257 jobs) |
| `scripts/statements.sh` | 5890 theorems, standard axioms, 0 bad; 218 lines added to `docs/STATEMENTS.txt` with `--update`, none removed or changed |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK; `inlary`: 147 theorems, 63 functions covered, 0 not covered; `pool` (now counted): 25 theorems, 11 covered; `round1`, `wide` regenerated (each gains `Max`); all five random seeds draw a counted `Inlary` (`randschema.py` puts it before the `Varlen` tail) |
| `scripts/smoke.sh` | pass |
| `scripts/fuzz.sh scripts/ssim/inlary.ssim 4000 1 2 3` | OK, 60/60 functions called |
| same with `FAULT=7` | OK, 59/60 (`Db_book_pool_Alloc` not drawn under faults, as for every pool) |
| also `pool.ssim` (`4000 1 2 3`), `round1.ssim` (`4000 1`) | OK |

## Not done

- `Print`/`ReadStrptrMaybe` (card `ssim-inlary`), `curs` (card `cursors`), an
  `Inlary` of a scalar (card `inlary-scalar`), the counted form in the view
  (card `inlary-view`). A counted `Inlary`'s emptiness inside a new `Tpool`
  row is not stated (`emptyRep` has no case for it, as for `Lary`).
- The fuzz does not draw a counted `Inlary`'s `Alloc`. The array fills within
  a few operations, and the trap would end the run. `AllocMaybe` (its `NULL`
  path) and `AllocMem` are drawn. `Alloc` is `Tpool.allocDef`, which is fuzzed
  for every pool.

## Shared files touched (each a small, tagged append)

- `Amcc/Gen/Schema.lean`: import; the `Inlary` arm (`emitF`/`emitV`, the
  rejection); `isPool` includes a counted `Inlary`.
- `Amcc/Gen/Statements.lean`: `inlaryVarOps`, `inlaryCounted`,
  `inlaryVarSpecs` (before `Proved`); the `Inlary` arm of `proved`;
  `inlaryVarSection` and a branch at the head of `inlarySection`; `emitTerm`;
  the pool filter of `emit`; the spec module's `InlaryVarProof` import.
- `Amcc/Gen/Fuzz.lean`: `fullTraps` in `info`.
- `Amcc/Core.lean` (an import), `scripts/Statements.lean` (`inlaryRestSpecs`),
  `scripts/randschema.py` (a fifth stream: a counted `Inlary` of `Slot`),
  `docs/API.md` (a subsection after `Inlary`), `docs/DIVERGENCE.md` (§4.16),
  `docs/port/catalog.tsv`.
