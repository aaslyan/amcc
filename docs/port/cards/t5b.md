# Card: t5b — `fdec`, `numstr`, `substr`

## 0. Header

| | |
|---|---|
| id | `t5b` (branch `port/t5b`) |
| reftype | `Val` with `dmmeta.fdec`; `Smallstr` with `dmmeta.numstr`; a field with `dmmeta.substr` |
| catalog rows | `Dec.GetInt`, `Dec.GetScale`, `Dec.Print`, `Dec.ReadStrptrMaybe`; `Numstr.Geti64`, `Getnum`, `GetnumDflt`, `SetnumMaybe`, `ForAllStrings`; `Substr.Get`, `Substr.Get2`, `Field.Concat` |
| tier | 5 |
| depends on | `smallstr-strptr`, `span-lib`, `ssim-read` (all proved) |
| reference template | `Bitfld` (a function over another field of the row), `SsimPrint.putU64_spec` (writing a line), `SpanLibMem` (memory-level span reads) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Statements.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.29) |
| budget | about 6 hours in all |
| status | S6 (`SetnumMaybe`'s call specification open) |

## 1. Scope

In:

- **`fdec`** on a `u32`, `u64` or `i64` `Val` field, `1 ≤ nplace`,
  `10^nplace` within the type: `GetScale`, `GetInt`, `Print`,
  `ReadStrptrMaybe`. Integer arithmetic only.
- **`numstr`** on an `rpascal` `Smallstr`, `base:10`, `numtype` `u32`,
  `u64`, `i64`, `min_len ≤ 1`: `Getnum` (with `GetnumOk` for `amc`'s
  `bool &ok`), `Geti64`, `GetnumDflt`, `SetnumMaybe`.
- **`substr`** with an `rpascal` `Smallstr` source of the same ctype:
  `Get2` (`Pathcomp` over a span), `Get` (over the source field).

Excluded:

- `Numstr.ForAllStrings`: a test harness filling `algo::StringDesc` with
  function pointers (`Geti64Fcn`, …) and calling a function pointer; CSubset
  has none.
- `Field.Concat`: builds a C++ `tempstr` (a heap string) from the parts of a
  set of `substr` fields covering their source; AMCC has no owned string
  value, and the source itself is rebuilt with `SetStrptr`/`AddStrptr` from
  the parts.
- `Dec.GetDouble`, `SetDoubleMaybe`, `qSetDouble`: floating point (already
  excluded by `tier5-triage`).

Rejected (exact messages in `Dmmeta.checkFdec`, `checkNumstr`,
`checkSubstr`): an `fdec` not on `u32`/`u64`/`i64`, `nplace` out of range,
an `fdec` on a bit set or in a `cfmt` ctype; a `numstr` not on an `rpascal`
string, a base other than 10, `numtype` other than `u32`/`u64`/`i64`,
`min_len > 1`; a `substr` whose field is stored, whose source is not an
`rpascal` `Smallstr` of the same ctype, whose `expr` is not a list of
`<char><L|R><L|R>` steps, or in a `cfmt` ctype.

## 2. `amc`'s behavior

| function | `amc` | AMCC |
|---|---|---|
| `Dec.GetScale` | `$Ctype_GetScale()`: `10^nplace` | `O_f_GetScale()` (per field) |
| `Dec.GetInt` | `f / scale` (C++ truncation) | the same; `i64` truncates toward zero |
| `Dec.Print` | `-`, then `u64_FmtBufDec(value, nplace, buf, fixed)` appended to a `cstring` | written at `pos` into `uint8_t (*out)[1024]`, the new position returned |
| `Dec.ReadStrptrMaybe` | sign, digits, one `.`, at most `nplace` fraction digits kept, missing ones `0`; `newval >= val` as the overflow test; unsigned: no `-`; `i64`: magnitude `≤ 2^63-1` | the same language; overflow exact against the type's limit (`u32`: `2^32-1`, `amc` truncates) |
| `Numstr.Getnum` | `aParseNum*` or a digit loop; `and_ok` cleared on a bad digit or overflow; empty is `0` | `Getnum` and `GetnumOk` through `span_parse_u64`/`i64` (one or more digits; `-` alone is not valid) |
| `Numstr.Geti64` | `Getnum` as `i64`, `out_ok` set | `Getnum` widened (its validity: `GetnumOk`) |
| `Numstr.GetnumDflt` | `ok ? Getnum : dflt` | the same |
| `Numstr.SetnumMaybe` | the digits (and `-`) into a buffer, set when the length fits | the digits written in place when the length fits |
| `Substr.Get`/`Get2` | `algo::Pathcomp(src, expr)` read into the field's type | the `Pathcomp` window as a span |

Divergences: `docs/DIVERGENCE.md` §4.29.

## 3. Model

- `fdec`: the field's value `v` (`u32`/`u64`, or `i64` as its two's
  complement); `T5bProof.decText` the printed bytes (`decStr (v / S)`, then
  `fracText`), `T5bProof.readDec` the reader as a fold over the bytes.
- `numstr`: `Smallstr.Rep fld N m o w` (the string `w`); `parseU64 w`,
  `parseI64 w` (span-lib).
- `substr`: `T5bProof.pcomp steps w` — the window `(st, en)` after the steps,
  `amc`'s `Pathcomp` on indices.

## 4. CSubset shape

`Gen/T5b.lean`. Every function takes `row` (as a `Smallstr`'s). Loops are
`forN` over the span length, `nplace`, or the digit count; `Print` calls
`ssim_put_u64`; `Getnum*` call `span_parse_*`; `Get` calls `Get2`.

## 5. Theorems

`Gen/T5bProof.lean`, on memory (`callAt`), per field by instantiation:

- `getScale_spec`: `GetScale()` returns `ofN t (10^nplace)`.
- `getInt_spec`: `GetInt(row)` returns `ofN t (intPart q s)` for the field's `s`.
- `print_spec`: `Print(row, out, pos)` leaves `wr bs pos (decText q s)` in
  the line, returns `pos + |decText q s|`, writes only the line.
- `readOk_spec`, `readVal_spec` (internal helpers), `readStrptr_spec`:
  `ReadStrptrMaybe(row, in)` returns `readOk q w` and, when true, the
  field holds `ofN t (readVal q w)`; memory unchanged otherwise.
- `getnum_spec`, `getnumOk_spec`, `geti64_spec`, `getnumDflt_spec`: the
  parse of the string (`numV`), its validity (`numOk`), widened, or the
  default.
- `get2_spec`, `get_spec`: the span `(o + st, en - st)` with
  `(st, en) = pcomp w steps`.
- Models: `decStr_pow_add`, `stripZ_inv`, `pcomp_le`, `scanTo_mem`,
  `foldl_rbyte_inv`; `#guard`s against `amc`'s documented outputs.

Not proved: `Numstr.SetnumMaybe` (emitted, fuzzed; open).

## 6. Tests

`scripts/ssim/t5b.ssim`: an `fdec` under the root (`i64`, 8 places,
trimmed) and on a row (`i64`/2 trimmed, `u32`/3 fixed, `u64`/4 fixed);
three `numstr` (`u64`, `u32`, `i64`); four `substr` over one path
(`.RL`, `.RR`, `/LL`, `/LR.LL`). `scripts/fuzz.sh scripts/ssim/t5b.ssim 2000 1`;
`scripts/schema-proofs.sh scripts/ssim/t5b.ssim`.
