# Report: span-lib (library functions over read-only byte spans)

Card: `docs/port/cards/span-lib.md`. Branch `port/span-lib`. 2026-10-31.
All six functions of the card, `span_parse_i64*` included, proved; no
tactic extension was needed.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 card | `f7e8965` | the card |
| S1–S4 functions, models, proofs | `9879941` | `Amcc/Gen/SpanLib.lean` (the `FunDef`s, `withLib`, the models, the requirement properties), `Amcc/View/SpanLib.lean` (the call specifications) |
| S2 differential test | `4333264` | `Amcc/Gen/SpanLibFuzz.lean`, `amcc --span-lib-fuzz`, `scripts/span-lib-fuzz.sh`; `withLib` now puts the library first (a callee is declared before its caller) |
| S5, S6 | last commit | `scripts/Statements.lean` (`spanLibSpecs`), `docs/STATEMENTS.txt`, `docs/API.md`, `docs/CSUBSET-CAPABILITIES.md`, catalog rows, this report |

## Decisions

1. **The parse result is two functions**, `span_parse_u64_ok(s)` and
   `span_parse_u64(s)` (value, `0` when not ok), and likewise for `i64`.
   CSubset returns one scalar; there is no address of a local; every `u64` is
   a valid parse (`"18446744073709551615"`), so no sentinel exists. An
   out-parameter to a heap or global field would make the library write
   memory (and need view-level write reasoning); a struct return would be a
   language change. The cost is a second scan of the span. Both functions run
   the same statements (`digitsLoop`), so one loop lemma serves all four.
2. **One loop for all four parsers**, over a span local `t` and a limit
   local `lim`: the overflow test is `(lim - d) / 10 < acc`, exact in `Nat`
   for `lim ≥ 9`. `u64` uses `lim = 2^64 - 1`; `i64` uses `2^63 - 1`, or
   `2^63` after a leading `-` (then `t` is the span past it). The value
   function negates when `lim == 2^63`, so `span_parse_i64_ok` needs no
   `neg` local (an unused one fails `-Werror`).
3. **The digit is `(uint64_t)c - 48`**, in `u64`, not `(uint64_t)(c - 48)`:
   the printer prints `u8` arithmetic unconverted, and C promotes it to
   `int`, so a `u8` difference used as a value is not the semantics' (see
   "Found" below). Here the subtraction is only reached for `c ≥ 48`, but the
   `u64` form does not depend on that.
4. **A failure resets `acc` to 0**, so the loop state is exactly
   `Option UInt64` (`stepLim`): `ok` is `isSome`, `acc` is `getD 0`. The
   model `stepLim` uses the machine's `UInt64` operations, mirroring the
   code; what it means is proved separately in `Nat` (`digits_eq`).
5. **Specs are on the database view**, as `SpanCount.count_call`: for any
   `V`, any program holding the function, `V.Abs m s` and `VBytes s P bs`.
   A memory-level version (no view) would need the stepping redone at the
   `Ex` level; no user needs it yet.
6. **Leading zeros are accepted**, `+` is not, the empty span and `-` alone
   fail; there is no `amc` function to diverge from (these correspond to
   `algo`'s `u64_ReadStrptrMaybe` etc.), so nothing goes to
   `docs/DIVERGENCE.md`.

## Theorems

`Amcc.Gen.SpanLib` (requirement properties, `Nat`/`Int`):
`eq_iff`; `findByte_le`, `findByte_getElem`, `findByte_first`,
`findByte_eq_length`; `stepLim_some`, `foldl_stepLim`, `digits_eq`;
`parseU64_eq` (succeeds exactly on one or more digits of value < 2^64, with
that value), `parseU64_some`, `parseU64_none`; `toInt64_ofNat`,
`toInt64_neg`, `parseI64_eq` (`(parseI64 w).map toInt64 = i64Req w`: an
optional `-`, one or more digits, value in `[-2^63, 2^63)` in `Int`).

`Amcc.View.SpanLib` (call specifications, memory unchanged): `eq_spec`,
`findByte_spec`, `parseU64Ok_spec`, `parseU64_spec`, `parseI64Ok_spec`,
`parseI64_spec`; their block lemmas `eq_body`, `findByte_body`,
`digitsLoop_body`, `signDigits_body`; helpers `win_length`,
`win_getElem?`, `win_cons`, `take_succ_eq_iff`, `findByte_at`, `pst_*`,
`parseI64_cons_ne`, frame `set` lemmas.

All on `propext`, `Classical.choice`, `Quot.sound` only (`eq_spec`: without
`Classical.choice`). Registered in `scripts/Statements.lean`
(`spanLibSpecs`: 20 names, specs and requirement properties).

Proof effort: the bodies are stepped with `vstep`/`veval_tac` as they are
(`SpanCount` style), with `vexr_forN` for each loop; per branch the work is a
`by_cases` on the byte and the model's `if`, then `vstep` and a frame
equation by `rfl`. Two things to know when doing this: `vstep` does not
unfold a named statement list (`unfold digitBody failS` first), and it
tries `vexr_nil` itself on an empty list, so count the steps.

## Existing theorems changed

None. No statement changed; the only shared-file edits are appended
(`Core.lean`/`Amcc.lean` imports, one `Main.lean` dispatch line,
`Statements.lean`'s `spanLibSpecs` and its two uses).

## Gates

| gate | result |
|---|---|
| `lake build` (full) | pass, 227 jobs (local, warm `.lake`; not on the build server) |
| `schema-proofs.sh --random 1 2 3` | pass, 2 min 19 s: library 537 theorems, many 97, pool 7, round1 308, shop 212, smallstr_ops 55, wide 443, rnd1 120, rnd2 93, rnd3 231, standard axioms; covered counts as before (round1 23, wide 44 not covered; `smallstr.ssim`, `upptr.ssim` not accepted, "no root ctype", as before) |
| `span-lib-fuzz.sh 2000 1 2 3` | pass: 84320 / 84079 / 84594 answers agree (semantics against C, with and without `-DAMCC_SPAN_CHECK`); 8000 reference checks per seed, 0 disagree; the planted parser (no overflow test) caught on every seed: 489 / 512 / 508 disagreements |
| `statements.sh --update` | pass, 11 min: 5119 theorems checked, 0 non-standard axioms; `docs/STATEMENTS.txt` gains the 20 `spanLibSpecs` statements (223 lines added, none removed or changed) |

The test's inputs: decimal values at the edges (2^63 ± 1, 2^64 ± 1,
2^64 + 5/6, `1844674407370955161x`, 10^19, 10^20, 2^128, …) and near them,
with and without `-` and leading zeros (up to 24), a non-digit
(`/ : - + space NUL 0xFF a`) at a random position, random digit strings up
to 25 long, random bytes, the empty span, `-`, `0`, `-0`, `000`; spans at
random offsets with a junk byte after the end; `span_eq` against a copy,
a copy with a byte changed, and a copy one byte longer. The reference
(`oracle` in `SpanLibFuzz.lean`) computes in `__uint128_t`/`__int128` from
the requirement, not from the loop.

## Found

- **The printer and `u8` arithmetic.** `Print.expr` prints `u8` `+ - *` and
  `~` unconverted, and C promotes `uint8_t` to `int`: CSubset's
  `(u64)(c - 48)` is `c - 48 mod 256`, the printed `(uint64_t)(c - 48u)` is
  `c - 48 mod 2^32` (`c = 47`: 255 against 4294967295); `(a + b) == c` on
  bytes differs when `a + b ≥ 256`. Harmless when the result is assigned to
  a `u8` (the assignment converts), wrong as an operand of a cast or a
  comparison. Not fixed here (shared printer, another card); the fix is to
  print `(uint8_t)(…)` around `u8` arithmetic. The library avoids it.

## What remains

- A memory-level form of the specs (without a view), if a user appears.
- `lookupFun (withLib p) "<name>" = .ok <def>` as a lemma, so a client
  using `withLib` discharges `hlk` without computing `lookupFun` on its
  concrete program.
- `scripts/port/catalog.py` regenerates the catalog from `amc`'s `tfunc`
  table and would drop the four `SpanLib` rows; teach it the library (or
  keep the rows by hand).
- The printer's `u8` arithmetic (above).
