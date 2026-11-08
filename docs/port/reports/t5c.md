# Report: t5c (a ctype's comparison and hash; sorting a `Ptrary`)

Card: `docs/port/cards/t5c.md`. Branch `port/t5c` (from `main` `702db40`).
2026-11-07.

## Outcome

| catalog rows | status |
|---|---|
| `Ctype.Cmp`, `Eq`, `Lt`, `Hash`, `Min`, `Max`, `Update`, `UpdateMin`, `UpdateMax` | proved (card `t5c`): `dmmeta.ccmp` / `dmmeta.chash` on a ctype of scalar `Val` fields |
| `Sort.Swap`, `Rotleft`, `Lt`, `SortedQ`, `IntInsertionSort`, `InsertionSort`, `HeapSort`, `QuickSort` | proved (card `t5c`): `dmmeta.fsort` on a `Ptrary` |
| `Sort.IntHeapSort`, `IntQuickSort` | excluded: `HeapSort` and `QuickSort` run the proved insertion sort (§4.30) |
| `Cmp.Cmp`, `Cmp.Lt`, `Cmp.Nextchar` | left `todo`, card `fcmp`: `dmmeta.fcmp` compares a string field (case, version order); no string field is accepted in a `ccmp` ctype yet |
| `Tary.Eq`, `Tary.Cmp` | stay excluded (`tier3-last`): the element comparison exists now, but a `Tary` row is a list of leaves, not of typed scalars, so stating the element's `At` needs a typed-row invariant on `RepB`; not cheap |

Theorems — `Gen/CcmpProof.lean`: `cmp_spec`, `eq_spec`, `lt_spec`,
`min_spec`, `max_spec`, `update_spec`, `updateMin_spec`, `updateMax_spec`,
`hash_spec`; laws `cmpL_one`, `cmpL_zero`, `cmpL_two`, `cmpL_le`,
`ltL_irrefl`, `ltL_trans`, `ltL_total`, `ltL_asymm`, `at_wrAll`,
`at_wrAll_sep`, `wrAll_frame`. `Gen/SortModel.lean`: `sortL_perm`,
`sortL_sorted` (with `sift_mid`, `isortN_prefix`). `Gen/SortProof.lean`:
`lt_spec`, `swap_spec`, `rotleft_spec`, `sortedQ_spec`,
`intInsertionSort_spec`, `sort_spec` (one theorem for the three public
sorts), with the loop steps `ex_siftBody`, `ex_outerBody`, `ex_sort` and
`rep_mk` (the array after the block alone was written).

## Stages and commits

| stage | commit | what |
|---|---|---|
| S1–S2 | `t5c (S1-S2): …` | readers (`ccmp`, `chash`, `fsort`), `Gen/Ccmp.lean`, `Gen/Sort.lean`, wiring in `Gen/Schema.lean`, `scripts/ssim/t5c.ssim`; C compiles with `-Werror`; fuzz seed 1 |
| S3–S4 ctype-cmp | `t5c (S3-S4 ctype-cmp): …` | `Gen/CcmpProof.lean` |
| S3–S4 sort | `t5c (S3-S4 sort, part)`, `(S4 sort)` ×3 | `Gen/SortModel.lean`, `Gen/SortProof.lean` |
| S5 | `t5c (S5): …` | per-schema statements (`Gen/Statements.lean`), `scripts/Statements.lean` (`t5cSpecs`) |
| S6 | `t5c (S6): …` | API, DIVERGENCE §4.30, catalog, card, this report |

S0 (the card) was written at the end; S3 was folded into S4.

## Decisions

1. **`Cmp` returns `u8` `0`/`1`/`2`** (`amc`'s `-1`/`0`/`1` plus one).
   `cmpL_zero`/`cmpL_two` tie it to `ltL`, so a client reads it as the order.
2. **Comparisons as one pure expression** (`cmpE`, `eqE`, `ltE`): each
   function is a `return`, proved by induction over the fields; `Lt` and
   `Update` do not call `Cmp`/`Eq` (`amc` does), so no call composition.
3. **Fields compared through `(u64)`**: one evaluation lemma for every
   scalar type, `bool` included (CSubset has no `<` on `bool`).
4. **Rows by pointer**; `Min`/`Max` return the pointer `ltL` chooses. The
   writers state `Sep lhs rhs` (the same row, or apart) and end in
   `wrAll m lhs fs ys`.
5. **Sort on a `Ptrary` only**: swapping row pointers leaves the rows, so
   the keys are stable and the result is `Rep m' o (sortL κ A)` with only
   the block written. A `Tary` sort moves rows leaf by leaf: a follow-up.
6. **Insertion sort by adjacent exchanges**, `forW` guarded by `_go` (a
   guard is pure, so the key comparison is in the body); the model `sift`
   follows the loop exactly and is proved sorted and a permutation once.
7. **One body for `InsertionSort`, `HeapSort`, `QuickSort`** (`sortDef s
   op`), so one theorem covers the three.
8. **`Swap`/`Rotleft` take indices**; `Rotleft` is stated for distinct
   indices (`rot_perm`: two exchanges), so a `unique:Y` array stays one.
9. The rows' separation from the block is derived, not assumed: a readable
   key is not inside a block of pointers (`fld_not_ptrarr`).

## Divergences

`docs/DIVERGENCE.md` §4.30.

## Gates (local, 2026-11-07)

| gate | result |
|---|---|
| `lake build` | pass |
| `scripts/schema-proofs.sh scripts/ssim/t5c.ssim` | OK: 224 theorems, standard axioms; 86 functions covered, 0 not covered |
| `scripts/fuzz.sh scripts/ssim/t5c.ssim 2000 1` | OK: 2737 operations, 66/74 functions called (`Swap`/`Rotleft` mostly drawn out of range, some `qFind`/`qLast` not drawn) |

Not run (left to the batch): `--random`, the other schemas,
`statements.sh`, `FAULT`. No checked-in schema uses `ccmp` or `fsort`, so
no generated file changes.

## Shared files touched (each a small, tagged append, `t5c`)

- `Amcc/Dmmeta.lean`: `AttrTag.fsort`, `AttrData.fsort`, their `name`/`tag`/
  `fits`/`checkAttrData`/`checkRecord` arms; `Ccmp` and `Db.ccmps`,
  `Db.chashes`.
- `Amcc/Ssim/Schema.lean`: `Raw.ccmps`, `chashes`; the `dmmeta.ccmp`,
  `dmmeta.chash` readers and writers; the `dmmeta.fsort` head.
- `Amcc/Gen/Schema.lean`: `sortOf`, `ccmpOf`, `ccmps`; the `Ptrary` arm of
  `emitField` appends `Sort.funs`; `genSchema` appends `Ccmp.funs`.
- `Amcc/Gen/Statements.lean`: `sortOps`, `sortOfIx`, `ccmpCs`, `ccmpOps`,
  `ccmpSection`; the `Ptrary` arms of `proved`, `emitTerm`, `decls`
  (`so_`), `ptrarySection` (the sort specs); `emit`: `kcs`, `kdecls`,
  `kcov`/`kspecs` (one module per `ccmp` ctype), `specOf`, the
  `SortProof` import.
- `Amcc/Core.lean` (two imports), `scripts/Statements.lean` (`t5cSpecs`),
  `docs/API.md`, `docs/DIVERGENCE.md` (§4.30), `docs/port/catalog.tsv`
  (22 rows).
- New: `Amcc/Gen/Ccmp.lean`, `CcmpProof.lean`, `Sort.lean`, `SortModel.lean`,
  `SortProof.lean`, `scripts/ssim/t5c.ssim`, the card, this report.

`Gen/Fuzz.lean` and `scripts/randschema.py` are unchanged: the fuzzer draws
the new functions as it draws any (rows of the ctype as handles; the
`IntInsertionSort` array argument as `NULL`, kept when `n = 0`).

## Not done

- `Cmp.*` (`dmmeta.fcmp`), string and nested fields in a `ccmp` ctype.
- `Tary.Eq`/`Cmp`; sort on a `Tary`, `Inlary`, `Varlen`.
- `amc`'s heap and quick sort as such; a random schema drawing `ccmp`/`fsort`.
