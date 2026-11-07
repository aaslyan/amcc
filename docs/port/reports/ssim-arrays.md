# Report: ssim-arrays (`Varlen`, `Inlary`, `Tary` fields in the ssim line)

Card: `docs/port/cards/ssim-arrays.md`. Branch `port/ssim-arrays` (from
`main` `99912ff`). 2026-11-07. Closes tier 1 (`Varlen.Print` was its last
row).

## Outcome

| catalog row | status |
|---|---|
| `Varlen.Print` | proved: a byte tail is one string attribute of `C_Print`; read back by `C_f_ReadSsimMaybe` |
| `Inlary.Print`, `Inlary.ReadStrptrMaybe` | proved for a fixed byte array (`min = max`): one string attribute, all `N` bytes; read zero-padded by `C_a_ReadStrptrMaybe`. Other elements are rejected in a `cfmt` ctype, as `amc` does without `cfmt.sep` (`amc.inlary_not_printed`) |
| `Tary.Print`, `Tary.ReadStrptrMaybe` | excluded: AMCC's `Tary` elements are records, and `amc` prints them `t.0:"<tuple>"  t.1:…` with each tuple quoted. AMCC's line is the unquoted subset (card `ssim-read`, divergence 2). A `Tary` whose element has a `cfmt` is rejected in a `cfmt` ctype; one without stays unprinted, as in `amc` |

## `amc`'s text form

`tfunc_Inlary_Print`, which `Varlen_Print` and `Tary_Print` call, prints a
`char` array with `rhs << Getary` and a `u8` array with
`memptr_ToStrptr(Getary)`. Both are a plain string, which
`PrintAttrSpaceReset` quotes like any other value. Other elements print
joined by the ctype's `cfmt.sep`. With no `sep`, `GenPrintField` prints one
attribute per element, `f.0:v0  f.1:v1`, and `ReadFieldMaybe` strips `.N`
(`Pathcomp(field, ".LL")`) and appends one element per attribute. `CheckSep`
rejects an `Inlary` of anything but bytes in a string-read `cfmt` ctype that
has no `sep`. AMCC's `dmmeta.cfmt` has no `sep`, so bytes are the only
array elements with a text form here.

## What is proved

- **Model** (`Gen/SsimModel.lean`): `Kind.tail n` and `Kind.fixed n`, both
  valued `.str w`. A tail reads like a `str n` field. A fixed array reads at
  most `n` safe bytes, then `w ++ replicate (n - |w|) 0`; it is valid when
  `|w| = n` and every byte is safe. `#guard`s for both.
- **Requirement** (`Gen/SsimReq.lean`): `read_print` (the round trip),
  `printVal_read`, `read_reject`, `read_perm`, `read_missing` and
  `print_none_iff` are unchanged statements and now hold for the new kinds.
  New: `readVal_tail`, `readVal_fixed`.
- **C, on memory**: `readField_spec`, `readFieldMaybe_spec`,
  `readStrptr_spec`, `print_spec`, `print_spec'` and `printLine_len` are
  unchanged statements, proved for every format including tails and fixed
  arrays. `FldRep` gains a tail arm (`Varlen.Rep`) and a fixed arm (`N`
  bytes, `N < 2^32`). Internal lemmas:
  - `tail_ex`, `fixed_ex`: the readers' bodies. Each is a forward copy loop
    by `ex_forN_inv` over `cpy`, and the source may be the row's own array.
    `tail_ex` uses `Varlen.src_spanAt`; `fixed_ex` uses `fsrc_cases` /
    `fsrc_spanAt`, the count-free form.
  - The reset arms of `reset_one`: `row->n_f = 0`, and the fixed array's own
    reader on an empty span of itself.
  - `SsimPrint.me_tailSpan` and `SsimProof.me_spanOfFld`: the printer's spans.
- **Per schema** (`Gen/Statements.lean`): the `cfmt` section was already
  generic over kinds. One change: the per-field theorem is now named for the
  reader (`Templates.Ssim.fieldReadName`), so a tail's `Msg_text_ReadSsimMaybe`
  does not collide with `Varlen`'s `Msg_text_ReadStrptrMaybe`. Names of
  existing fields are unchanged.

## Design decisions

1. **Self-contained readers.** The tail reader does not call `Varlen`'s
   setter; it inlines the copy. `readField_spec`'s statement has no
   hypothesis for a per-field callee other than `rpascal`'s `SetStrptr`.
   Inlining keeps that statement unchanged.
2. **`tailLim n = min n (2^32 - 1)`** is the length literal. This keeps
   `readField_spec` true for every `n`: a length is a `u32`.
3. **The tail's ssim reader is `C_f_ReadSsimMaybe`.** The name
   `C_f_ReadStrptrMaybe` already belongs to `Varlen`'s setter (card
   `varlen`), which accepts any bytes.
4. **A fixed array's reset calls its own reader** on
   `amcc_span_of(row->a, 0, 0)`. A call with no result leaves the locals
   alone, so the reset stays a straight-line statement.
5. **A counted byte `Inlary` (`min < max`) is rejected.** AMCC lowers an
   `Inlary` of a scalar to a plain array with no count.

## Divergences (`docs/DIVERGENCE.md` §4.23)

- Byte arrays are string fields in the unquoted subset: anything over the
  capacity, or with a byte `amc` would quote, is refused, where `amc`
  truncates and succeeds.
- A fixed array prints all its bytes, so a zero byte makes the printer
  refuse the row.
- A fixed array reads zero-padded.
- The tail's reader is named `C_f_ReadSsimMaybe`.
- Rejected in a `cfmt` ctype: an `Inlary` of other elements, a counted byte
  `Inlary`, and a `Tary` of a `cfmt` element.

## Tests and gates

All local, in the worktree's warm `.lake`.

| gate | result |
|---|---|
| `lake build` (full) | pass, 277 jobs |
| `ssim-read-fuzz.sh 2000 1 2 3` (harness `Sym` gains a tail `note` of 24 and a fixed `code` of 4) | pass: 8471 / 8491 / 8502 answers agree, C (with and without `-DAMCC_SPAN_CHECK`) against the semantics; 4000 answers per seed agree with the model; planted `u32` reader 6 / 12 / 11 disagreements |
| `fuzz.sh ssim_arrays.ssim 4000 1 2 3` | OK: 6838 / 6907 / 6883 operations; 43/46 functions called (the `ssim_put_*` only through `C_Print`, as in `ssim_read`) |
| `FAULT=7 fuzz.sh ssim_arrays.ssim 4000 1 2 3` | OK: 6855 / 6671 / 6816 operations agree |
| `schema-proofs.sh --random 1 2 3 4 5` | pass: **ssim_arrays 104 theorems, 35/35 covered**; ssim_read 230, varlen 99, library 590, many 97, round1 377 (23 not covered, as before), shop 212, wide 537 (44, as before), rnd1–5 292/147/351/401/470; standard axioms. No checked-in generated file changed (none of them has a `cfmt`) |
| `smoke.sh` | pass |
| `statements.sh --update` | pass: 6240 theorems checked, 0 non-standard axioms; `docs/STATEMENTS.txt` gains 14 lines (`readVal_tail`, `readVal_fixed`), none removed or changed |

Planted bugs:
- The fixed reader's pad byte set to `'A'` instead of 0 fails
  `lake build Amcc.Gen.SsimProof` (`fixed_ex`). Reverted.
- Before that, the harness ran with the tail and fixed fields and no bug,
  and agreed with the model on every answer.

## Commits

`1c829c5` S0 card; `6dabe0f` the tail (S1–S4); `2678fd6` the fixed byte array (S1–S4,
with the harness field); S6 docs (card, report, catalog, API, DIVERGENCE
§4.23, STATEMENTS). `git log 99912ff..port/ssim-arrays` lists them.

## What remains

- `cfmt.sep` and quoting with escapes: these would give arrays of numbers
  (`"1 2 3"`) and `Tary`/`Inlary` of records (`t.N:"<tuple>"`) a text form.
  A follow-up card, if a reference file needs it.
- A counted byte `Inlary` needs an `Inlary`-of-scalar count first (card
  `inlary-scalar`).
