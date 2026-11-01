# Card: span-lib — library functions over read-only byte spans

## 0. Header

| | |
|---|---|
| id | `span-lib` (branch `port/span-lib`) |
| reftype | none: a library of fixed CSubset functions over `ValTy.span` (card `csubset-bytespan` §4 item 2), not a reftype |
| catalog rows | none in `amc`'s `tfunc` table; one row per library function is added (`SpanLib.<fn>`) and set to `proved` |
| tier | 1 (the first users are `ssim-read` and the FIX parser, both tier 1 needs) |
| depends on | `csubset-bytespan` (done: spans, `VBytes`, `veval_span*`, `veval_tac`) |
| reference template | `View/SpanCount.lean` (a span loop proved with `vstep` and `vexr_forN`, its call through `vcallR`); `Templates/Smallstr.lean` for fixed `FunDef`s |
| shared files touched | `Amcc/Core.lean`, `Amcc.lean` (imports), `Main.lean` (one dispatch line), `scripts/Statements.lean` (`spanLibSpecs`), `docs/API.md`, `docs/CSUBSET-CAPABILITIES.md`, `docs/port/catalog.tsv`, `docs/STATEMENTS.txt`; appended sections only |
| budget | S1–S2 1 h, S3 1 h, S4 4 h, S5 1 h |
| status | proved (S6; report `docs/port/reports/span-lib.md`) |

## 1. Scope

- In: `span_eq`, `span_find_byte`, `span_parse_u64_ok` + `span_parse_u64`
  (decimal, overflow checked), `span_parse_i64_ok` + `span_parse_i64`
  (optional leading `-`).
- The functions are fixed `FunDef`s (`Amcc/Gen/SpanLib.lean`), and
  `SpanLib.withLib p` puts in front of a program's functions the library
  functions it calls and does not define (a callee is declared first), so
  they are printed into any program using them.
- Excluded: writable spans, allocation, a span result (no user yet),
  hexadecimal and signs other than a leading `-` (no user yet), whitespace
  trimming (the caller narrows with `spanSub`).

## 2. The reference behavior

There is no `amc` function for these (`amc`'s `strptr` helpers live in the
`algo` library: `algo::strptr_Eq`, `algo::FindChar`, `u64_ReadStrptrMaybe`).
The requirement, per function:

| function | arguments | precondition | returns |
|---|---|---|---|
| `span_eq(a, b)` | two spans | in bounds | `true` iff same length and same bytes |
| `span_find_byte(s, c)` | span, `u8` | in bounds | index of the first byte equal to `c`, or `len(s)` if none |
| `span_parse_u64_ok(s)` | span | in bounds | `true` iff `s` is one or more ASCII digits whose decimal value is < 2^64 |
| `span_parse_u64(s)` | span | in bounds | that value when `_ok`, else `0` |
| `span_parse_i64_ok(s)` | span | in bounds | `true` iff `s` is an optional `-` then one or more digits, value in [-2^63, 2^63) |
| `span_parse_i64(s)` | span | in bounds | that value as a two's complement `u64` when `_ok`, else `0` |

Leading zeros are accepted (`"007"` is 7), as `amc`'s readers do. No
divergence from `amc` is recorded: these are not `amc` functions.

**The result shape of the parsers.** CSubset returns only scalars and has no
address of a local, so a parser cannot return a pair or fill a caller's
local. A sentinel is not possible either: every `u64` is a valid result
(`"18446744073709551615"` parses). So each parser is two functions, a
predicate and a value, sharing one loop; a caller writes
`if (span_parse_u64_ok(s)) { v = span_parse_u64(s); … }`. The cost is a
second scan of the span (the inputs are short fields). An out-parameter to a
heap or global struct field would make the library write memory; the card
keeps it read-only.

## 3. The abstract model (L3)

Pure functions on `List UInt8`, in `Amcc/Gen/SpanLib.lean`:

- `win bs o n = (bs.drop o).take n`: the bytes a span `(P, o, n)` sees over
  an array holding `bs`.
- `span_eq`: `decide (wa = wb)`.
- `findByte c w : Nat`: first index of `c`, `w.length` if absent (recursive).
- `stepLim L : Option UInt64 → UInt8 → Option UInt64`: the loop body, with
  the machine's own `UInt64` operations (the overflow test is
  `(L - d) / 10 < acc`); `digits L w = if w = [] then none else
  w.foldl (stepLim L) (some 0)`; `parseU64 w = digits UINT64_MAX w`.
- `parseI64 w`: on `45 :: t` the negation of `digits 2^63 t`, else
  `digits (2^63 - 1) w`.
- Independent requirement model, in `Nat`: `isDigit c = 48 ≤ c ∧ c ≤ 57`,
  `decVal w = w.foldl (fun a c => 10 * a + (c - 48)) 0` on `Nat`.

No memory representation: the library reads only through spans, and a
span's bytes come from `VBytes s P bs` (the client's fact about the array).

## 4. The CSubset shape (L2)

One loop shared by the four parsers (`digitsLoop`), over a span local `t`
and a limit local `lim`:

```c
n = t.n; ok = 0 < n;
for (i = 0; i < n; i++) if (ok) {
  c = t.p[i];
  if (c < 48) { ok = false; acc = 0; }
  else if (57 < c) { ok = false; acc = 0; }
  else { d = (uint64_t)c - 48;
         if ((lim - d) / 10 < acc) { ok = false; acc = 0; } else acc = acc * 10 + d; }
}
```

`span_parse_i64*` first look at the sign: on a leading `-`, `t` becomes
`amcc_span_sub(s, 1, s.n - 1)` and `lim` becomes `2^63` (else `2^63 - 1`);
the value function negates `acc` when `lim == 2^63`, so it needs no extra
local (an unused one is a `-Werror` failure in the `_ok` function).

`span_eq` compares the lengths, then one `forN` setting `ok = false` on a
differing byte. `span_find_byte` keeps `r = n` until the first hit. All
loops are `forN` over `spanLen`; every `spanAt` index is `< n`, so no
`Err.span`; division is by the literal 10 (no `divZero`). No allocation, no
writes, no traps, no calls.

## 5. Theorems

### 5.1 Call specifications (L4), one per public function

In `Amcc/View/SpanLib.lean`, for any view `V`, any program `q` holding the
function (`lookupFun q "<name>" = .ok <def>`), a state `s` with
`V.Abs m s`, and `VBytes s P bs` with `o + n ≤ bs.length`, `n < 2^32`:

- `eq_spec`: `callAt q d m "span_eq" [.span P o n, .span P' o' n']
  = .ok (m, some (.bool (decide (win bs o n = win bs' o' n'))))`.
- `findByte_spec`: `… "span_find_byte" [.span P o n, .u8 c] = .ok (m, some
  (.u32 (UInt32.ofNat (findByte c (win bs o n)))))`.
- `parseU64Ok_spec`: `… "span_parse_u64_ok" [.span P o n] = .ok (m, some
  (.bool (parseU64 (win bs o n)).isSome))`.
- `parseU64_spec`: `… "span_parse_u64" … = .ok (m, some (.u64 ((parseU64
  (win bs o n)).getD 0)))`.
- `parseI64Ok_spec`, `parseI64_spec`: the same with `parseI64`.

Each has its block lemma `<op>_body` (a `V.VExR` judgement, as
`SpanCount.count_spec`), and the parsers share `digitsLoop_body`.

### 5.2 Index / xref (L5): n/a (no index).
### 5.3 View (L6): n/a beyond the specs above (the library reads through the existing `veval_span*` rules; no tactic change expected).
### 5.4 Laws (L7): n/a (no structure).

### 5.5 Requirement properties (in `Nat`/`Int`, from §2, not from the loop)

In `Amcc/Gen/SpanLib.lean`:

- `eq_iff`: `decide (a = b) = true ↔ a.length = b.length ∧ ∀ i < a.length,
  a[i]? = b[i]?`.
- `findByte_le`, `findByte_getElem` (`findByte c w < w.length →
  w[findByte c w]? = some c`), `findByte_first` (`j < findByte c w →
  w[j]? ≠ some c`), `findByte_eq_length` (`findByte c w = w.length ↔ c ∉ w`).
- `parseU64_eq`: `parseU64 w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c) ∧ decVal w <
  2^64 then some (UInt64.ofNat (decVal w)) else none`; with
  `parseU64_some` (`parseU64 w = some v → v.toNat = decVal w`) and
  `parseU64_none` (`parseU64 w = none ↔ w = [] ∨ (∃ c ∈ w, ¬ isDigit c) ∨
  2^64 ≤ decVal w`).
- `parseI64_eq`: the same with value `sign * decVal` in `Int` in
  [-2^63, 2^63), the result read back as `Int` (`Int64` of the `u64`).

### 5.6 Strengthenings: none.

## 6. Tests

- No schema: the library is not a reftype. `amcc --span-lib-fuzz` builds a
  program (`withLib` over three wrappers reading a global byte buffer) and
  draws spans: random bytes, digit strings just below, at and above 2^64 and
  2^63, leading zeros, the empty span, a non-digit at each position, `-`
  alone and leading; the semantics' answers are compared with the compiled
  C (`scripts/span-lib-fuzz.sh`, at least 3 seeds).
- Requirement oracle: the C driver re-derives every parse with a
  `__uint128_t` reference (written from §2, not from the loop) and checks the
  semantics' answer against it too.
- Planted bug: a variant parser without the overflow test, printed into the
  same driver; the gate must report it on the boundary inputs.
- `#guard`/`example` checks of the model on small cases in
  `Amcc/Gen/SpanLib.lean`.

## 7. Acceptance checklist

- [x] every catalog row in §0 is `proved` or `excluded` with a reason
- [x] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gate passed (full build, `schema-proofs.sh --random 1 2 3`, `span-lib-fuzz.sh`, `statements.sh`), locally
- [x] `docs/API.md` section added; `docs/CSUBSET-CAPABILITIES.md` updated
- [x] report written (`docs/port/reports/span-lib.md`)

## 8. Files to read

`Amcc/View/SpanCount.lean`, `Amcc/View/Span.lean`, `Amcc/View/ReadOnly.lean`
(`vexr_forN`, `vcallR`), `Amcc/View/Tactic.lean` (`vstep`, `veval_tac`),
`Amcc/Gen/SpanFuzz.lean`, `scripts/span-fuzz.sh`, `Amcc/CSubset/Eval.lean`
(`evalBin`, `evalCast`, `evalDivMod`).

## 9. Open questions

- Two functions per parser, or a struct return added to CSubset? Default:
  two functions (no language change; see §2).
- Accept `+`? Default: no (`amc`'s `u64` reader does not).
