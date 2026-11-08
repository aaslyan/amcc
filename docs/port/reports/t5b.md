# Report: t5b (`fdec`, `numstr`, `substr`)

Card: `docs/port/cards/t5b.md`. Branch `port/t5b` (from `main` `702db40`).
2026-11-07.

## Outcome

| catalog row | status |
|---|---|
| `Dec.GetScale`, `Dec.GetInt`, `Dec.Print`, `Dec.ReadStrptrMaybe` | proved |
| `Numstr.Getnum` (with `GetnumOk`), `Numstr.Geti64`, `Numstr.GetnumDflt` | proved |
| `Numstr.SetnumMaybe` | todo: emitted and fuzzed, call specification open |
| `Numstr.ForAllStrings` | excluded: fills `algo::StringDesc` with function pointers |
| `Substr.Get`, `Substr.Get2` | proved |
| `Field.Concat` | excluded: builds a C++ heap string (`tempstr`) from the parts |

No `sorry`, no new axiom; no existing theorem changed.

## What is proved (`Amcc/Gen/T5bProof.lean`)

Call specifications on memory, as `Smallstr`'s and `ssim-read`'s:
`getScale_spec`, `getInt_spec` (toward zero for `i64`), `print_spec` (the
line holds `wr bs pos (decText q s)`, the new position returned, only the
line written), `readOk_spec`, `readVal_spec`, `readStrptr_spec` (the field
written with `readVal` exactly when `readOk`), `getnum_spec`,
`getnumOk_spec`, `geti64_spec`, `getnumDflt_spec`, `get2_spec`, `get_spec`.
Models and their facts: `decText`/`fracText` (`u64_FmtBufDec`, fixed and
trimmed), `decStr_pow_add`, `stripZ_inv`; `rscan`/`readOk`/`readVal`,
`foldl_rbyte_inv`; `numV`/`numOk` (span-lib's `parseU64`/`parseI64`);
`scan`/`step1`/`pcomp` (`Pathcomp` on indices), `pcomp_le`. `#guard`s pin
the models to `amc`'s documented examples (`u64_FmtBufDec`'s comment,
`Pathcomp`'s).

Bottom up: `Print` calls `ssim_put_u64` twice (`SsimPrint.putU64_spec`; the
fraction is `10^k + f` with its leading `1` overwritten by the `.`, so no
new digit loop); `Getnum*` call `span_parse_*` (`SpanLibMem.*_mspec`)
through `SsimPrint.me_strSpan`; `Get` calls `Get2`; the reader's scan is
proved once (`scan_mr`, `byte_mr`, `addDigit_mr`, the `MR` stepping of
`Gen/MemStep.lean`) for both read-only helpers.

## Decisions

1. **Functions take the row** (`row`), the root included, as a
   `Smallstr`'s: frames are fixed, and the proofs need no `OwnerAt`.
2. **A substr field has no storage**: `Ssim.assemble` drops the field line
   of a field that has a `dmmeta.substr` record, so no pass (layout,
   statements, view, fuzzer) sees it; `checkSubstr` checks the record
   alone. `Get`/`Get2` return the window as a span.
3. **The reader is two read-only helpers** (`ReadOk`, `ReadVal`) and a
   three-statement `ReadStrptrMaybe`: the `MR` framework covers read-only
   blocks, and a write after a loop would have needed `Ex`-level stepping
   of the whole scan.
4. **`numstr` reuses span-lib**: base 10 only; `Getnum`/`GetnumOk` as
   span-lib's value/ok pair.
5. **`nplace ≤ 18`**, so `10^k + f` fits a `u64`.

## Divergences (`docs/DIVERGENCE.md` §4.29)

Row parameter everywhere, `GetScale` per field; `fdec` on `u32`/`u64`/`i64`,
`nplace` 1..18, not in a `cfmt` ctype; `Print` into the caller's line;
the reader's overflow test exact (no `u32` truncation); `numstr` base 10,
`min_len ≤ 1`, `Getnum`'s `ok` as `GetnumOk`, `-` alone not valid;
`substr` has no storage, returns a span, `Get2` for every ctype, not in a
`cfmt` ctype; `ForAllStrings`, `Concat` not generated.

## Shared files touched (appends, tagged `card t5b`)

`Amcc/Dmmeta.lean` (tags, payloads, `fits`, `checkFdec`/`checkNumstr`/
`checkSubstr`, one line at the head of `checkRecord`), `Amcc/Ssim/Schema.lean`
(three heads; the substr field line dropped in `assemble`),
`Amcc/Gen/Schema.lean` (import, `T5b.funs` after the ssim functions, the
ssim library when an `fdec` prints), `Amcc/Gen/Statements.lean` (`t5bItems`,
one spec module per field, `tcov` in the coverage), `Amcc/Core.lean`
(import), `scripts/Statements.lean` (`t5bSpecs`), `docs/API.md`,
`docs/DIVERGENCE.md` §4.29, `docs/port/catalog.tsv` (12 rows). Not touched:
`View/*`, `Gen/Fuzz.lean`, `scripts/randschema.py`, `docs/STATEMENTS.txt`.

## Gates

| gate | result |
|---|---|
| `lake build` (full) | pass (run by `schema-proofs.sh` first) |
| `schema-proofs.sh scripts/ssim/t5b.ssim` | pass: 246 theorems, standard axioms; 76 functions covered, 3 not covered (the three `SetnumMaybe`) |
| `fuzz.sh scripts/ssim/t5b.ssim 2000 1` | pass: 3858 operations kept, 82/90 functions called (never: the three `ssim_put_*`, the four `Print`, one more) |

Not run, as asked: `--random`, other schemas, `statements.sh`, `FAULT`.
Besides the gates, a hand-written C driver checked the compiled functions
against `amc`'s behavior (prints `123.45`, `123`, `-0.05`, `1.230`, `0.000`;
reads `12.3456` as `1234`, rejects `1.2.3` and an overflow by one;
`Pathcomp` `.RL`, `.RR`, `/LL`, `/LR.LL` on `a.b.c/d/e`, `abc`, `a/b`, ``).

The fuzzer never calls `Print` (it has no `uint8_t (*)[1024]` argument to
give, as for `C_Print`), and spans it draws are a row's bytes, rarely a
decimal: the reader and `Get2` are fuzzed on arbitrary bytes, `Print` only
by the proof and the driver above.

## What remains

- `Numstr.SetnumMaybe`'s call specification (the digits right to left into
  the row's array, then the count); with it, `Getnum ∘ SetnumMaybe` as a law.
- A requirement form of `readOk` in `Nat` (the language, the value as
  digits) and the round trip `readVal (decText v) = v`.
- `numstr` bases other than 10, `min_len > 1`; `fdec` in `cfmt` ctypes;
  `Field.Concat` if AMCC gets an owned string or the line form.
- `scripts/randschema.py` does not draw these records; the fuzzer could
  give `Print` a line.
