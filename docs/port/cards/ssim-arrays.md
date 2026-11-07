# Card: ssim-arrays — `Varlen`, `Inlary` and `Tary` fields in the ssim line

## 0. Header

| | |
|---|---|
| id | `ssim-arrays` (branch `port/ssim-arrays`) |
| reftype | `Varlen`, `Inlary`, `Tary` as fields of a `dmmeta.cfmt` ctype (card `ssim-read`'s line reader and printer) |
| catalog rows | `Varlen.Print` (was card `varlen-ssim`) → `proved`; `Inlary.Print`, `Inlary.ReadStrptrMaybe` (was `ssim-inlary`) → `proved` for byte arrays; `Tary.Print`, `Tary.ReadStrptrMaybe` (was `tary-ssim`) → `excluded` |
| tier | 1 (`Varlen.Print` is tier 1's last row); 3 (`Inlary`, `Tary`) |
| depends on | `ssim-read`, `varlen` (proved) |
| reference template | `Templates/Ssim.lean` (the `str` kind: reader, reset, refusal, printer), `Gen/VarlenProof.lean` (the forward copy loop over a `u32` count, `src_spanAt`) |
| shared files touched | `Gen/Statements.lean` (none: the `cfmt` section is generic over kinds), `scripts/Statements.lean` (a `ssimArraysSpecs` list), `docs/API.md`, `docs/DIVERGENCE.md` §4.23, `docs/port/catalog.tsv` |
| budget | S1–S2 1 h, S3 1 h, S4 5 h, S5 1 h |
| status | S6 (report `docs/port/reports/ssim-arrays.md`) |

## 1. Scope

- In, for a ctype `C` with `dmmeta.cfmt … printfmt:Tuple read:Y print:Y`:
  - a `Varlen` field `f` of `u8`/`char` (capacity `K`, card `varlen`) is a
    readable field of kind `tail K`: it prints as one attribute `f:<bytes>`
    (`""` when empty) and reads back from one;
  - an `Inlary` field `a` of `u8`/`char` with `min = max = N` (AMCC lowers
    it to `uint8_t a[N]`) is a readable field of kind `fixed N`: it prints
    all `N` bytes as one attribute `a:<bytes>`, and reads at most `N`
    bytes, the rest of the array zero.
- Emitted per such field: `bool C_f_ReadSsimMaybe(C *row, amcc_span s)` for
  a tail (the tail's own `C_f_ReadStrptrMaybe` is `Varlen`'s setter, which
  accepts any bytes), `bool C_a_ReadStrptrMaybe(C *row, amcc_span s)` for a
  byte `Inlary` (no other function of that name exists); the line reader's
  reset, the printer's refusal check and its `ssim_put_str` call gain an arm.
- Rejected (in a `cfmt` ctype):
  - an `Inlary` of anything but bytes: `"cfmt C: Inlary a of T cannot be
    printed without a separator (amc.inlary_not_printed)"` — `amc` rejects it
    too (`CheckSep`), since AMCC has no `cfmt.sep`;
  - a counted byte `Inlary` (`min < max`): `"cfmt C: Inlary a of bytes with
    min < max has no count in AMCC"` (AMCC keeps no count for an `Inlary` of
    a scalar);
  - a `Tary` whose element ctype has a `cfmt`: `"cfmt C: Tary t of E would
    print each element as a quoted tuple"`.
- Unchanged: a `Tary` whose element has no `cfmt`, and indexes, pools and
  pointers, are not data and not printed (as `amc`, which prints a `Tary`
  only when its element has a string form).
- Excluded rows: `Tary.Print`, `Tary.ReadStrptrMaybe` — AMCC's `Tary`
  elements are always records (`.strct`); `amc` prints such a `Tary` as
  `t.0:"E  x:1  y:2"  t.1:…`, each element's tuple quoted because it holds
  spaces, and AMCC's reader and printer are the unquoted subset (card
  `ssim-read`, divergence 2). Composing them needs quoting with escapes and
  `name.N` attribute names: a card of its own if a reference file needs it.

## 2. `amc`'s behavior (the reference)

`cpp/amc/inlary.cpp` (`tfunc_Inlary_Print`, reused by `tfunc_Varlen_Print`
and `tfunc_Tary_Print`; `tfunc_Inlary_ReadStrptrMaybe`, `CheckSep`),
`cpp/amc/tary.cpp` (`tfunc_Tary_ReadStrptrMaybe`), `cpp/amc/varlen.cpp`,
`cpp/amc/print.cpp` (`GenPrintField`), `cpp/amc/read.cpp`
(`tfunc_Ctype_ReadFieldMaybe`: `Pathcomp(field, ".LL")`),
`cpp/amc/main.cpp` (`GetSep`: the ctype's `cfmt.sep`); generated examples
`cpp/gen/atf_amc_gen.cpp` (`InlaryPrint`, `TaryU8`, `Text`, `Varlen2Msg`),
`algo_gen.cpp` (`U32Ary`).

| function | element | text form | read |
|---|---|---|---|
| `f_Print` (Varlen, Inlary, Tary) | `char` | `rhs << f_Getary(parent)`: the bytes, then quoted by `PrintAttrSpaceReset` as any string | — |
| | `u8` | `memptr_ToStrptr(Getary)`: the same | — |
| | other, `cfmt.sep` set | elements joined by `sep`, each by its own `Print`; the whole quoted (`"1 2 3"`) | split on `sep`, each by its own `ReadStrptrMaybe` |
| | other, no `sep` | `f_Print` not generated; the tuple printer prints `f.0:v0  f.1:v1 …`, one attribute per element (when the element has a string form) | `ReadFieldMaybe` strips `.N` and calls `f_ReadStrptrMaybe` once per attribute: one element appended |
| `Varlen.ReadStrptrMaybe` | bytes | appends the string to the message being built | always `true` |
| `Inlary.ReadStrptrMaybe` | bytes | copies `min(|s|, max)` bytes; a counted one sets `n`; a fixed one leaves the rest as it was | always `true` (silent truncation) |
| `Tary.ReadStrptrMaybe` | bytes | replaces the array | always `true` |
| | other, no `sep` | appends one element read from the value; on failure removes it | the element's result |

`CheckSep`: an `Inlary` of anything but `char`/`u8`/`pad_byte` in a ctype
with a string-read `cfmt` and no `sep` is an error
(`amc.inlary_not_printed`).

**Divergences** (`docs/DIVERGENCE.md` §4.23):
1. **A byte array is a string field.** Reading takes at most the capacity of
   quote-safe bytes, or `""`/`''`; anything longer or with a byte `amc`
   would quote is refused (`amc` truncates and always succeeds). The
   printer refuses a row whose array holds such a byte (card `ssim-read`'s
   divergence 2), so a fixed `Inlary` prints only when all `N` bytes are
   quote-safe (a zero byte is not).
2. **A fixed byte `Inlary` reads zero-padded**: the bytes after the value
   are zero (the line reader resets every field first, card `ssim-read`'s
   divergence 4; `amc`'s loaders read into a fresh row, the same result).
3. **The tail's ssim reader is `C_f_ReadSsimMaybe`**: `C_f_ReadStrptrMaybe`
   is `Varlen`'s setter (card `varlen`), which takes any bytes.
4. **`Tary` printing is excluded** (§1), and a counted byte `Inlary` is
   rejected (AMCC keeps no count for it).

## 3. The abstract model (L3)

`Gen/SsimModel.lean`: `Kind` gains `tail (n)` and `fixed (n)`; the value is
`.str w` in both.

- `tail n`: `dflt = .str []`; `readVal` as `str n` (at most `n` safe
  bytes); `ValidV`: `|w| ≤ n`, all safe; `maxWidth = max n 2`.
- `fixed n`: `dflt = .str (replicate n 0)`; `readVal (fixed n) w = some
  (.str (w ++ replicate (n - |w|) 0))` when `|w| ≤ n` and all safe;
  `ValidV`: `|w| = n`, all safe; `maxWidth = max n 2`.
- `printVal (.str w)`, `unsafeVal`, `printLine`, `readAttr`, `readLine`:
  unchanged.
- Memory (`FldRep`): a tail is `Varlen.Rep f.c n` (array of `n` bytes,
  `u32` count `n_f ≤ n`, the value its first `n_f` bytes); a fixed array is
  `rdP m o f.c = .arr (w.map .u8)` with `|w| = n < 2^32`. The reader writes
  the field and the count (`FFoot`, unchanged).

## 4. The CSubset shape (L2)

```c
bool C_f_ReadSsimMaybe(C *row, amcc_span s) {        /* tail, capacity K */
  _ok = s.n <= min(K, 2^32-1);
  if (_ok) { _u = ssim_find_unsafe(s); _ok = _u == s.n;
    if (_ok) { _n = s.n; for (_i = 0; _i < _n; ++_i) row->f[_i] = s.p[_i]; row->n_f = _n; } }
  return _ok; }
bool C_a_ReadStrptrMaybe(C *row, amcc_span s) {      /* fixed, N bytes */
  _ok = s.n <= N;
  if (_ok) { _u = ssim_find_unsafe(s); _ok = _u == s.n;
    if (_ok) { _n = s.n; for (_i = 0; _i < N; ++_i) { if (_i < _n) row->a[_i] = s.p[_i]; else row->a[_i] = 0; } } }
  return _ok; }
/* C_ReadStrptrMaybe's reset:  row->n_f = 0;   C_a_ReadStrptrMaybe(row, amcc_span_of(row->a, 0, 0)); */
/* C_Print: the refusal on amcc_span_of(row->f, 0, row->n_f) / amcc_span_of(row->a, 0, N),
   then ssim_put_str on the same span */
```

Both copies are forward, reading byte `i` before writing it, so the source
may be the row's own array. No allocation, no traps; nothing new in CSubset.

## 5. Theorems

### 5.1 Call specifications (L4)
The existing statements, unchanged, now cover the new kinds (they are
universally quantified over the format): `SsimProof.readField_spec`,
`readFieldMaybe_spec`, `readStrptr_spec`, `SsimPrint.print_spec`,
`print_spec'`, `printLine_len`. Internal: `SsimProof.tail_ex`, `fixed_ex`
(the readers' bodies), `fsrc_spanAt` (the source byte in round `i`, the row's own
array included), `me_spanOfFld`, `SsimPrint.me_tailSpan`.
### 5.2 Index / xref (L5): n/a (no index).
### 5.3 View (L6): n/a (card `ssim-read` has none).
### 5.4 Laws (L7): n/a beyond §5.5.
### 5.5 Requirement properties
Unchanged and now covering the new kinds: `read_print` (the round trip),
`printVal_read`, `read_reject`, `read_perm`, `read_missing`,
`print_none_iff`. New: `readVal_tail` (a tail reads at most its capacity of
safe bytes), `readVal_fixed` (a fixed array reads at most `N` safe bytes,
zero-padded to `N`).
### 5.6 Strengthenings: none (the specifications cover more formats).

## 6. Tests

- Schema `scripts/ssim/ssim_arrays.ssim`: a root with a pool and a list of
  `Msg` rows with a `cfmt`: scalars, a fixed `char` `Inlary`, a `char` tail
  and a `u8` tail.
- `scripts/ssim-read-fuzz.sh`: the harness's `Sym` gains a tail and a fixed
  array (drawn values, overlong and unsafe values, `""`).
- `scripts/fuzz.sh scripts/ssim/ssim_arrays.ssim 4000 1 2 3`, also `FAULT=7`.
- `scripts/schema-proofs.sh --random 1 2 3 4 5`.
- `#guard`s on the model (`Gen/SsimModel.lean`).

## 7. Acceptance checklist

- [x] every catalog row in §0 is `proved` or `excluded` with a reason
- [x] every theorem in §5 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates passed (report)
- [x] `docs/API.md` section; `docs/DIVERGENCE.md` §4.23
- [x] report written

## 8. Files to read

`Templates/Ssim.lean`, `Gen/SsimModel.lean`, `Gen/SsimProof.lean`
(`str_ex`, `readField_spec`, `reset_one`), `Gen/SsimPrint.lean`
(`me_strSpan`, `printField_ex`, `unsafe_ex`), `Gen/VarlenProof.lean`
(`readStrptr_core`, `src_spanAt`), `Gen/SsimFuzz.lean`;
`~/openacr/cpp/amc/{inlary,tary,varlen,print,read}.cpp`.

## 9. Open questions

- `cfmt.sep` (amc's separated form for arrays of numbers): not read by
  AMCC's `dmmeta.cfmt`; a follow-up card with quoting would carry it.
- Print a fixed byte array up to its first zero byte (C-string style)? Not
  `amc`'s behavior; default no.
