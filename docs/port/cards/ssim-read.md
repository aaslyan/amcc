# Card: ssim-read — reading and printing a row as one ssim line

## 0. Header

| | |
|---|---|
| id | `ssim-read` (branch `port/ssim-read`) |
| reftype | none of its own: a per-ctype pair of functions over the ctype's `Val`/`Pkey` scalar fields and `rpascal` `Smallstr` fields, switched on by `amc`'s `dmmeta.cfmt` record |
| catalog rows | `Smallstr.ReadStrptrMaybe`, `Smallstr.Print` → `proved`; `Ctype.Print` → `proved` (the record printer); new rows `Ctype.ReadStrptrMaybe`, `Ctype.ReadFieldMaybe` (amc's `read.cpp`, not in `tfunc`) and `SsimLib.<fn>` → `proved`; the other `*.ReadStrptrMaybe`/`*.Print` rows stay with their reftypes' cards |
| tier | 1 (reference data — symbols, users, auction parameters — is loaded from ssim lines at exchange start) |
| depends on | `span-lib` (proved), `smallstr-strptr` (proved) |
| reference template | `Gen/SpanLib.lean` (fixed library `FunDef`s, `withLib`, pure models with `Nat` requirement properties); `Templates/Smallstr.lean` + `Gen/SmallstrStrptr.lean` (per-field emission, memory-level call specifications with `ex_forN_inv`) |
| shared files touched | `Dmmeta.lean` (the `i64` builtin, `Db.cfmts`, the `cfmt` checks: appended), `Ssim/Schema.lean` (the `dmmeta.cfmt` head), `Gen/Schema.lean` (emission when a ctype has a `cfmt`), `Gen/Statements.lean` (a `cfmt` section), `scripts/Statements.lean`, `Main.lean` (one dispatch line), `Core.lean`/`Amcc.lean` (imports), `docs/API.md`, `docs/DIVERGENCE.md`, `docs/CSUBSET-CAPABILITIES.md`, `docs/port/catalog.tsv` |
| budget | S1–S2 2 h, S3 1 h, S4 6 h, S5 1 h |
| status | S6 (proved; report `docs/port/reports/ssim-read.md`) |

## 1. Scope

- In, for a ctype `C` with `dmmeta.cfmt cfmt:C.String printfmt:Tuple read:Y print:Y`:
  - per readable field `f`: `bool C_f_ReadStrptrMaybe(C *row, amcc_span s)`;
  - `bool C_ReadFieldMaybe(C *row, amcc_span name, amcc_span val)` (dispatch on the name);
  - `bool C_ReadStrptrMaybe(C *row, amcc_span line)` (one whole line);
  - `uint32_t C_Print(C *row, uint8_t (*out)[1024])` (one whole line).
- Readable fields: `Val` or `Pkey` with `arg` `u8`, `u32`, `u64`, `i64`,
  `bool`; `Smallstr` `rpascal`. Fields of other reftypes (indexes, pools,
  pointers, up-pointers) are not data and are neither printed nor read. A
  `Val`/`Pkey` of another `arg` (`char`, a record) or a padded `Smallstr` in a
  `cfmt` ctype rejects the schema: `"cfmt C: field f cannot be read or printed"`.
- `i64` becomes a builtin, stored as `u64` (two's complement); an `i64`
  sort field is rejected (`"C.f: an i64 field cannot be a sort key"`): the
  ordered indexes compare unsigned.
- A library of fixed functions (`Gen/SsimLib.lean`, printed into a program
  that uses them, with `SpanLib.withLib`'s rule): `ssim_skip_ws`,
  `ssim_find_ws`, `ssim_find_unsafe` (read-only, over a span),
  `ssim_put_u64`, `ssim_put_i64`, `ssim_put_str` (writing into the output
  array).
- Excluded: other `printfmt`s (`Sep`, `Raw`, `Bitset`, `Extern`) and
  `strfmt:Tuple` (`ReadTupleMaybe`): rejected (`"dmmeta.cfmt: only
  printfmt:Tuple read:Y print:Y"`); quoted values other than the empty `""`
  and `''` (§2); anonymous fields; `dflt` (AMCC has no field defaults: every
  default is zero/empty); `Varlen`, `Tary`, `Inlary`, `Opt`, `Bitfld` printing.

## 2. `amc`'s behavior (the reference)

`cpp/amc/read.cpp` (`GenRead`, `Ctype_ReadStrptrMaybe_Ssim`,
`tfunc_Ctype_ReadFieldMaybe`), `cpp/amc/print.cpp` (`GenPrintTuple`,
`GenPrintField`), `cpp/amc/smallstr.cpp`, `cpp/lib/algo/{string,fmt}.cpp`,
`cpp/gen/_gen.cpp` (the scalar readers).

| function | arguments | effect | returns | source |
|---|---|---|---|---|
| `C_ReadStrptrMaybe` | row, line | `StripTypeTag` (skip ws, word = `ssimfile` or ctype name, skip ws); then `Attr_curs` over the rest: per attribute `retval = retval && ReadFieldMaybe(row, name, value)` — fields after the first failure are not read; the row is **not** cleared first (callers read into a fresh row) | `true` iff the tag matched and every attribute was read | `Ctype_ReadStrptrMaybe_Ssim` |
| `C_ReadFieldMaybe` | row, name, value | look the name up among the fields; read the value into it | `false` on an unknown name ("unrecognized attr") or a value its reader rejects | `tfunc_Ctype_ReadFieldMaybe` |
| `C_f_ReadStrptrMaybe` (Smallstr) | row, value | if `value.n ≤ N`: `SetStrptr`; else nothing ("text too long") | that test | `tfunc_Smallstr_ReadStrptrMaybe` |
| `u8/u32/u64/i64_ReadStrptrMaybe` | ref, value | skip whitespace, optional `+`/`-`, decimal or `0x` hex; reads up to the first non-digit (trailing junk accepted), **saturates** at the type's maximum, empty is `0`, `-` makes an unsigned `0` | `false` only on a bad first character | `_gen.cpp` |
| `bool_ReadStrptrMaybe` | ref, value | `Y N 1 0 yes no true false on off` | `false` otherwise | `algo::Bool` |
| `C_Print` | row, `cstring &` | appends the tag (`ssimfile` or ctype name), then per printable field two spaces, `name:`, the value, quoted (`PickSsimQuoteChar`: `"` or `'`, C escapes) when empty or holding a byte outside `a-zA-Z0-9_;&*^%$@.!:,+/-` | — | `GenPrintTuple`, `PrintAttrSpaceReset` |
| scalar `Print` | | decimal; `bool` as `Y`/`N` | | `fmt.cpp` |

`Attr_curs` splits on whitespace, reads an unquoted name up to `:` and a
value up to whitespace or a bracket (`[]{}()`); a quoted value is unescaped;
a token starting with `#` ends the line.

**Divergences** (each in `docs/DIVERGENCE.md` §3.10):
1. **Numbers are strict.** One or more decimal digits (after a `-` for
   `i64`), value within the field's width; anything else is rejected — no
   whitespace, `+`, hex, trailing junk, saturation, or empty-as-zero.
   Out-of-range and malformed numbers are exactly what the reader must not
   accept silently.
2. **Strings are the unquoted subset.** A value is read only if every byte
   is in `amc`'s quote-safe set (so `amc` would print it unquoted), or it is
   exactly `""` or `''` (the empty string, as `amc` prints it). Any other
   quoted value (which needs escapes) is rejected; so is any byte `amc`
   would quote. The printer refuses (returns `0`) a row holding a string
   with such a byte instead of quoting it.
3. **`bool` reads `Y N 1 0`** (what `amc` prints is `Y`/`N`).
4. **The row is reset before the attributes are read**: every readable
   field to zero / `false` / empty — what `amc`'s loaders do by reading
   into a newly constructed row. On a tag mismatch the row is untouched, as
   in `amc`.
5. **No `#` comment tokens, no brackets as separators**: a token is a
   maximal run of non-whitespace bytes (space, tab, CR, LF).
6. **The tag is the ctype name** as the schema writes it (AMCC has no
   `ssimfile`).
7. **`Print` writes from the start of a caller's array** `uint8_t
   (*out)[1024]` and returns the length (`0`: refused, divergence 2), not an
   append to a `cstring`; a schema whose longest line can exceed 1024 bytes
   is rejected.

## 3. The abstract model (L3)

Pure Lean (`Gen/SsimModel.lean`), over a format `fs : List Fld`
(`Fld = (name : List UInt8, kind : Kind)`, `Kind = u8 | u32 | u64 | i64 |
bool | str N`) and a tag:

- An abstract row: one value per field, `Val = num Nat | int Int | bool Bool
  | str (List UInt8)`; `Valid fs r`: kinds match, numbers below `2^w`, `int`s
  in `[-2^63, 2^63)`, strings of length `≤ N` with every byte safe.
- `dflt fs`: zeros, `false`, empty strings.
- `tokens line`: maximal runs of non-whitespace bytes.
- `readVal k w : Option Val` (in `Nat`/`Int`, from §2's divergence 1–3).
- `readAttr fs r tok`: split at the first `:` (none: fail), unquote `""`/`''`,
  find the field by name (none: fail), `readVal`, set.
- `readLine tag fs line r : Bool × Row`: tokens; the first not `tag` (or
  none): `(false, r)`; else fold `readAttr` over the rest from `dflt fs`,
  stopping at the first failure: `(false, state reached)`, or `(true, final)`.
- `printLine tag fs r : Option (List UInt8)`: `none` if a string has an
  unsafe byte; else `tag ++ ⋯ ++ "  " ++ name ++ ":" ++ printVal v ++ ⋯`.
- Memory: `RowRep fs m o r`: each field's memory holds its value (`u8`,
  `u32`, `u64`, `.bool`, `i64` as the `u64` two's complement, `Smallstr.Rep`
  for strings). Writes: only the readable fields (`Foot`), and `out`'s
  first `len` bytes.

## 4. The CSubset shape (L2)

```c
bool C_f_ReadStrptrMaybe(C *row, amcc_span s)   /* u64 */
{ _ok = span_parse_u64_ok(s); if (_ok) { _v = span_parse_u64(s); row->f = _v; } return _ok; }
/* u32 / u8: also  _ok = _v <= 4294967295 / 255  before the store, (uint32_t)/(uint8_t) cast */
/* i64: span_parse_i64_ok / span_parse_i64; bool: _n == 1 and the byte in Y N 1 0 */
/* str: _ok = s.n <= N; if (_ok) { _u = ssim_find_unsafe(s); _ok = _u == s.n;
        if (_ok) C_f_SetStrptr(row, s); } */
bool C_ReadFieldMaybe(C *row, amcc_span name, amcc_span val) {
  if (name.n == 4 && name.p[0] == 'n' && …) { _r = C_name_ReadStrptrMaybe(row, val); return _r; }
  …  return false; }
bool C_ReadStrptrMaybe(C *row, amcc_span s) {
  _i = ssim_skip_ws(s); _t = amcc_span_sub(s, _i, s.n - _i); _j = ssim_find_ws(_t);
  _a = amcc_span_sub(_t, 0, _j); if (!(tag test on _a)) return false;
  _t = amcc_span_sub(_t, _j, _t.n - _j);
  row->f = 0; C_g_Init(row); …                      /* reset */
  _ok = true; _go = true; _n = _t.n;
  for (_k = 0; _k < _n; ++_k) if (_go) {
    _i = ssim_skip_ws(_t); _t = amcc_span_sub(_t, _i, _t.n - _i);
    if (_t.n == 0) _go = false; else {
      _j = ssim_find_ws(_t); _a = amcc_span_sub(_t, 0, _j); _t = amcc_span_sub(_t, _j, _t.n - _j);
      _c = span_find_byte(_a, ':');
      if (_c == _a.n) { _ok = false; _go = false; } else {
        _v = amcc_span_sub(_a, _c + 1, _a.n - (_c + 1));
        if (empty-quoted test on _v) _v = amcc_span_sub(_v, 0, 0);
        _r = C_ReadFieldMaybe(row, amcc_span_sub(_a, 0, _c), _v);
        if (!_r) { _ok = false; _go = false; } } } }
  return _ok; }
uint32_t C_Print(C *row, uint8_t (*out)[1024]) {
  _u = ssim_find_unsafe(amcc_span_of(row->g, 0, row->n_g)); if (_u != row->n_g) return 0;  /* per string */
  _p = 0; (*out)[_p] = 'C'; _p = _p + 1; …                                               /* the tag */
  (*out)[_p] = ' '; … ':' …; _p = ssim_put_u64(out, _p, (uint64_t)row->f); …               /* per field */
  return _p; }
```

Library (`SsimLib`): `ssim_skip_ws`/`ssim_find_ws`/`ssim_find_unsafe` are
one loop shape (`span_find_byte`'s) with a byte predicate; `ssim_put_u64`
divides by `10^19 … 1` and skips leading zeros (20 iterations);
`ssim_put_i64` writes `-` and calls `ssim_put_u64` on `0 - v`;
`ssim_put_str` writes `""` for the empty span, else copies. Every loop is a
`forN`; subscripts are `< 1024` from the schema check; no allocation, no
traps. The token loop's bound is the line's length (each live iteration
consumes at least one byte).

Nothing new is needed from CSubset: spans as locals and arguments, a pointer
to a `u8` array as a parameter (printed `uint8_t (*out)[1024]`).

## 5. Theorems

### 5.1 Call specifications (L4), memory level
In `Gen/SsimLibProof.lean`, `Gen/SsimProof.lean`. A span argument is given
as `SpanRep m P off len w` (`smallstr-strptr`'s), the output array as
`readMem m Q = some (.arr (bs.map .u8))` with `bs.length = 1024`.
- `SpanLib` at memory level (span-lib's "what remains"): `parseU64Ok_mspec`,
  `parseU64_mspec`, `parseI64Ok_mspec`, `parseI64_mspec`, `findByte_mspec`.
- `skipWs_spec`, `findWs_spec`, `findUnsafe_spec`: return the model's index,
  memory unchanged.
- `putU64_spec`, `putI64_spec`, `putStr_spec`: with `pos + |printed| ≤ 1024`,
  return `pos + |printed|`; the array becomes `bs` with `printed` written at
  `pos`; nothing else written.
- `readField_spec` (per kind): returns `(readVal k w).isSome`; `some v`: the
  field holds `v`, other fields unchanged; `none`: memory unchanged.
- `readFieldMaybe_spec`: returns and writes as `readAttr` on the named field.
- `readStrptrMaybe_spec`: `RowRep fs m o r → ∃ m', returns b ∧ RowRep fs m' o r'`
  with `(b, r') = readLine tag fs w r`, writes within `Foot`.
- `print_spec`: `printLine tag fs r = none →` returns `0`;
  `= some l →` returns `|l|`, the array holds `l` at `0`, the rest as before.
### 5.2 Index / xref (L5): n/a (no index).
### 5.3 View (L6): n/a (string fields have no view rule yet: card `smallstr-view`).
### 5.4 Laws (L7): n/a beyond §5.5.
### 5.5 Requirement properties (on the abstract row; numbers in `Nat`/`Int`)
In `Gen/SsimModel.lean`:
- `read_print` (**round trip**): `Valid fs r → ∃ l, printLine tag fs r = some l ∧
  readLine tag fs l r0 = (true, r)` for every prior row `r0`.
- `print_none_iff`: printing is refused exactly when a string has an unsafe byte.
- `readVal_num`: `readVal (uN) w = some (num n) ↔ w ≠ [] ∧ (∀ c ∈ w, isDigit c)
  ∧ decVal w = n ∧ n < 2^N`; `readVal_int` likewise in `Int`;
  `readVal_bool`, `readVal_str` (`|w| ≤ N`, all bytes safe; `""`/`''` handled by
  `readAttr`).
- Rejection, each with the resulting state "defaults, then the attributes
  before the bad one": `read_unknown` (a name not in `fs`), `read_badnum`
  (a non-digit, empty), `read_overflow` (value `≥ 2^w`), `read_overlong`
  (`|w| > N`), `read_badtag` (row unchanged), `read_nocolon`.
- `read_perm` (**field-order independence**): attribute lists that are
  permutations of each other with distinct names read to the same result.
- `read_missing` (**defaults**): a field no attribute names reads as its
  default.
### 5.6 Strengthenings: none.
### 5.7 As proved
- Library, on memory: `SpanLibMem.findByte_mspec`, `parseU64Ok_mspec`,
  `parseU64_mspec`, `parseI64Ok_mspec`, `parseI64_mspec` (span-lib's proofs
  ported to `MR`, `Gen/MemStep.lean`); `SsimLibProof.findP_mspec`,
  `skipWs_mspec`, `findWs_mspec`, `findUnsafe_mspec`; `SsimPrint.putU64_spec`,
  `putI64_spec`, `putStr_spec` (the line as `wr bs pos printed`).
- Generated: `SsimProof.readField_spec` (one theorem over every kind),
  `readFieldMaybe_spec` (against `attrSet`), `readStrptr_spec` (against
  `readLine`; the token loop is `lsteps`, `lstep_iter`); `SsimPrint.print_spec`
  and `print_spec'` (the bound from `maxLine`, `printLine_len`). The row is
  `RowRep fs m o r`, the footprint `RowFoot fs o` (reader) and `· = Q`
  (printer); the line is apart from the row (`o.overlaps P = false`).
- Requirement properties (`Gen/SsimReq.lean`): `read_print`; `readVal_num`,
  `readVal_i64`, `readVal_bool`, `readVal_str`; `tokens` (byte by byte),
  `tokF_eq`, `readLine_eq`, `printLine_tokens`; `read_reject` with
  `attrOf_none` and `readAttrs_fail` (one theorem for every cause: no `:`,
  unknown name, a value its field rejects, whose causes are the `readVal_*`
  characterizations), `read_badtag`; `read_perm` (stated for a line that is
  read: with a failing attribute the state depends on the order, as in
  `amc`); `read_missing`; `print_none_iff`.
- Per schema (`Gen/Statements.lean`, one `Spec` module per `cfmt` ctype):
  the lookups, `Readers`/`Printers`, `Distinct`, `FmtOk`, `maxLine ≤ 1024`
  by `decide`, and every theorem above instantiated.

## 6. Tests

- Schema `scripts/ssim/ssim_read.ssim`: a root with a pool and a list of
  `Sym` rows with every readable kind (`u8`, `u32`, `u64`, `i64`, `bool`,
  two `rpascal` strings, one of 1 byte) and a `cfmt`; plus a second ctype
  with a `cfmt` and a `Pkey`.
- Differential: `scripts/fuzz.sh scripts/ssim/ssim_read.ssim 4000 1 2 3`
  (the generic fuzzer calls the readers with span arguments; `Print` is
  driven by the dedicated harness).
- Dedicated harness `scripts/ssim-read-fuzz.sh` (`amcc --ssim-read-fuzz`):
  random rows printed and read back; random lines (valid, a field missing,
  shuffled, duplicated, unknown name, no colon, numbers at each width's
  boundary ±1, leading zeros, `-`, overlong strings, unsafe bytes, `""`,
  tag mismatch, extra whitespace); semantics vs compiled C, and both vs the
  model (`readLine`/`printLine`) as the requirement oracle. Planted bug: a
  `u32` reader without the width check, printed into the same driver; the
  gate requires a disagreement on the boundary inputs.
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3`.
- `#guard`s of the model on small cases (`Gen/SsimModel.lean`).

## 7. Acceptance checklist

- [x] every catalog row in §0 is `proved` or `excluded` with a reason
- [x] every theorem in §5 exists (names as in §5.7), no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gate passed (full build, `schema-proofs.sh --random`, `fuzz.sh`, harness, `statements.sh`), locally
- [x] `docs/API.md` section added; `docs/DIVERGENCE.md` §3.10 added
- [x] report written (`docs/port/reports/ssim-read.md`)

## 8. Files to read

`Gen/SpanLib.lean`, `View/SpanLib.lean` (the loop invariants to port to
memory level), `Gen/SmallstrStrptr.lean` (`SpanRep`, `ex_forN_inv`,
`x_set_fidx`, `src_spanAt`), `Logic/Ex.lean`, `Templates/Smallstr.lean`,
`Gen/Schema.lean`, `Gen/Statements.lean` (the `Smallstr` section),
`Gen/SpanLibFuzz.lean`, `Ssim/Schema.lean`; `~/openacr/cpp/amc/{read,print,smallstr}.cpp`.

## 9. Open questions

- Accept `amc`'s other `bool` spellings (`yes`, `true`, `on`, …)? Default:
  no; `Y N 1 0`.
- Quoted values with escapes? Default: not this card (divergence 2); a
  follow-up card if a reference file needs them.
- `Print` into a fixed `1024`-byte array, or a per-ctype size? Default: one
  size, so the library's writers are fixed functions.
