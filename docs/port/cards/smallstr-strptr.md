# Card: smallstr-strptr — a string's bytes in and out through spans

## 0. Header

| | |
|---|---|
| id | `smallstr-strptr` (branch `port/smallstr-strptr`) |
| reftype | `Smallstr` (`dmmeta.smallstr`: length, `strtype`) |
| catalog rows | `Smallstr.Getary`, `.SetStrptr`, `.AddStrptr` → `proved` (for `rpascal`); `.AssignStrptr`, `.CtorStrptr` → `excluded` (C++ `operator=` and constructor, both `SetStrptr`); `.ReadStrptrMaybe`, `.Print` → card `ssim-read` |
| tier | 1 |
| depends on | `smallstr` (proved), `csubset-bytespan` (implemented) |
| reference template | `Templates/Smallstr.lean` + `Gen/SmallstrProof.lean` (`Rep`, `Foot`, `x_set_fidx`); loops by `ex_forN_inv` (`Logic/Ex.lean`); spans by `CSubset/Span.lean` |
| shared files touched | `Gen/Statements.lean` (the `Smallstr` arms: three more ops and their theorems), `scripts/Statements.lean`, `Gen/Fuzz.lean` (span arguments and results), `docs/API.md`, `docs/DIVERGENCE.md`, `docs/port/catalog.tsv` |
| budget | S1–S2 1 h, S3 1 h, S4 6 h, S5 1 h |
| status | S6 (proved) |

## 1. Scope

- In, for `rpascal` fields: `Getary` (the value as a span), `SetStrptr(span)`,
  `AddStrptr(span)`.
- Excluded:
  - `AssignStrptr`, `CtorStrptr`: in `amc` they are a C++ `operator=` and a
    constructor, generated only for a ctype with one field, and their body is
    `$name_SetStrptr(*this, str)`. C has neither form; a client calls
    `SetStrptr`. No behaviour of their own.
  - `ReadStrptrMaybe`, `Print`: parsing and printing, card `ssim-read`.
  - Padded shapes (`rightpad`, `leftpad`): no operations, as before
    (`docs/DIVERGENCE.md` §3.7).
- Schema attributes: unchanged from `smallstr`.

## 2. `amc`'s behavior (`cpp/amc/smallstr.cpp`)

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Getary` | row | — | none | `aryptr(ch, n_ch)` | `tfunc_Smallstr_Getary` |
| `SetStrptr` | row, `strptr rhs` | — | `len = min(rhs.n, N)`; `ch[i] = rhs[i]` for `i < len` (a forward byte loop); `n_ch = len` | — | `tfunc_Smallstr_SetStrptr` |
| `AddStrptr` | row, `strptr str` | — | `n_new = str.n`, clipped to `N - n_ch`; `memcpy(ch + n_ch, str.elems, n_new)`; `n_ch += n_new` | — | `tfunc_Smallstr_AddStrptr` |
| `AssignStrptr` | `*this`, strptr | ctype has one field | `SetStrptr` | — | `tfunc_Smallstr_AssignStrptr` |
| `CtorStrptr` | strptr | ctype has one field | `SetStrptr` on a new value | — | `tfunc_Smallstr_CtorStrptr` |

Unspecified by `amc`: `AddStrptr` with a source overlapping the bytes it
writes is a `memcpy` with overlap (undefined in C). `SetStrptr`'s forward loop
is well defined for any source, its own field included.

Divergences (`docs/DIVERGENCE.md`):
- Clipping is `amc`'s and is kept: both copies silently clip at `N` (`amc`'s
  comment on `AddStrptr` also says "dump core in debug mode"; its code does
  not, and neither does AMCC).
- `AddStrptr` copies with a forward byte loop, not `memcpy`, so an overlapping
  source is defined; the call specification covers a source that is the
  row's own value (a sub-span of `Getary`, self-append) and every source
  outside the bytes written.
- `Getary` returns `amcc_span` (read-only), not `aryptr<char>` (writable):
  writes go through the array (`csubset-bytespan` §1).
- `AssignStrptr`, `CtorStrptr`: not emitted (§1).

## 3. The abstract model

The value is a byte string of length ≤ N (`Rep fld N m o v`, from `smallstr`).
A span `.span P off len` over a `u8` array holding `src` means
`spanBytes src off len = (src.drop off).take len`.
- `Getary`: returns a span whose bytes are `v`.
- `SetStrptr s`: the value becomes `s.take N`.
- `AddStrptr s`: the value becomes `(v ++ s).take N`.
Writes: only the row's `f` and `n_f` (`Foot`).

## 4. The CSubset shape

```c
amcc_span C_f_Getary(C *row) { return amcc_span_of(row->f, 0u, (uint32_t)row->n_f); }
void C_f_SetStrptr(C *row, amcc_span s) {
  _n = s.n; _n = _n < N ? _n : N;
  for (_i = 0; _i < _n; ++_i) { row->f[_i] = s.p[_i]; }
  row->n_f = (uint8_t)_n;
}
void C_f_AddStrptr(C *row, amcc_span s) {
  _k = (uint32_t)row->n_f; _n = s.n; _n = _n < N - _k ? _n : N - _k;
  for (_i = 0; _i < _n; ++_i) { _j = _k + _i; row->f[_j] = s.p[_i]; }
  row->n_f = (uint8_t)(_k + _n);
}
```
Locals `u32`, zeroed. Loops `forN` bounded by `_n ≤ N`. No allocation, no
traps; the subscripts are `< N + 1` and the span reads `< s.n`. The clip in
`AddStrptr` subtracts (`N - _k`, with `_k ≤ N`) rather than adding
(`_k + s.n > N`), so a long span cannot wrap the sum.

## 5. Theorems

### 5.1 Call specifications (`Gen/SmallstrStrptr.lean`)
For `Rep fld N m o v`, `N < 256`, a span `.span P off len` over an array
holding `src` (`readMem m P = some (.arr (src.map .u8))`,
`off + len ≤ |src|`, `len < 2^32`):
- `getary_spec`: returns `.span (fldPath o fld) 0 |v|`, memory unchanged.
- `setStrptr_spec`: ∃ m', returns, `Rep … m' o ((spanBytes src off len).take N)`,
  `PWrites (Foot o fld) m m'`. No condition on `P` (its own field included).
- `addStrptr_spec`: ∃ m', returns, `Rep … m' o ((v ++ spanBytes src off len).take N)`,
  `PWrites (Foot o fld) m m'`; when `P` is the row's own field, the span
  lies within the value or past it (`off + len ≤ |v| ∨ |v| ≤ off`).
### 5.2 Index / xref: n/a (a value field).
### 5.3 View: n/a here; string fields on the view are card `smallstr-view`.
### 5.4 Laws
- `getary_bytes`: the span `Getary` returns has length `|v|` and reads `v[i]`
  at every `i < |v|`.
- `setStrptr_getary`: `SetStrptr(Getary(row))` leaves the value as it was.
### 5.5 Requirement properties (in `Nat`, from §2)
- `setStrptr_value`: after `SetStrptr(s)` the value is `s.take N`, so its
  length is `min |s| N`.
- `addStrptr_value`: after `AddStrptr(s)` the value is `(v ++ s).take N`;
  length `min (|v| + |s|) N`.
- `setStrptr_frame`, `addStrptr_frame`: every path not overlapping the row's
  `f` and `n_f` reads as before, the source span's array among them.
- Aliasing, stated explicitly: `setStrptr_self` (source a sub-span of the row's
  own value: the value becomes that sub-string), `addStrptr_self` (source the
  row's own value: the value becomes `(v ++ v).take N`), and
  `addStrptr_keeps_prefix` (the bytes before the old count are not altered,
  so a source within the value reads the same bytes after the call).
### 5.6 Strengthenings: none.
### 5.7 As proved (`Gen/SmallstrStrptr.lean`)
As listed, with the source given as `SpanRep m P off len s` (the array at `P`
holds `src`, `off + len ≤ |src|`, `len < 2^32`, `s = (src.drop off).take len`)
and `setM`, `addStrM` for the models. Additions: `getary_rep` (the returned
span reads `v`, as `SpanRep`), `setStrptr_src` (a source apart from the
row's field reads the same after `SetStrptr`), `addStrptr_src` (any source
`AddStrptr` is specified for, except one past the value, reads the same
after: so the stated aliasing case is "the source is unmodified"). For
`SetStrptr` from its own field the source is the destination, so the
aliasing statements are `setStrptr_self` (the value becomes the sub-string
read before the call) and `setStrptr_getary`. Internal: `setStrptr_core`,
`addStrptr_core` (the loops, by `ex_forN_inv` with the invariant "the array
is `cpy bs sb j i`"), `src_cases` (a `u8` array path overlapping the row's
string is that string's array, and never its count byte), `src_read`,
`src_spanAt`. The client tactic (`vsteps`) is not used: these are
memory-level call specifications like `smallstr`'s, with no view rule yet.

## 6. Tests

- Schema `scripts/ssim/smallstr_ops.ssim`, extended with a second `rpascal`
  field `note` of length 64, so long spans are clipped. (The plan was 255,
  `amc`'s ceiling; a 256-byte inline array makes `Tpool.ZOk`'s `decide` in the
  schema's spec file exceed the default heartbeats — 40 s unbounded — a
  `Tpool` limit outside this card. The `N = 255` boundary is in the `#guard`s.)
- Differential: `scripts/fuzz.sh scripts/ssim/smallstr_ops.ssim 4000 1 2 3`.
  The fuzzer draws span arguments over the live rows' byte arrays (the row's
  own field included), in bounds; a span result is printed as its bytes.
- Requirement oracle: after each `SetStrptr` / `AddStrptr` the fuzzer checks
  the new value against `s.take N` / `(v ++ s).take N` computed on Lean lists
  (unbounded), independent of the emitted code; `#guard`s in
  `Gen/SmallstrStrptrChecks.lean` run the oracle at the boundaries
  (`N = 255`, a full string, a span longer than `N`, self-append) and a
  planted `AddStrptr` that clips to `N` instead of `N - n` must fail them.
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5` (`randschema.py`
  already draws `rpascal` fields).

## 7. Acceptance checklist

- [x] every catalog row in §0 is `proved` or `excluded` with a reason
  (`ReadStrptrMaybe`, `Print` moved to card `ssim-read`)
- [x] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gate passed (full build, `schema-proofs.sh --random 1 2 3 4 5`, `fuzz.sh`, `statements.sh`)
- [x] `docs/API.md` section added; `docs/DIVERGENCE.md` §3.8 updated, §3.9 added
- [x] report written (`docs/port/reports/smallstr-strptr.md`)

## 8. Files to read

`Amcc/Templates/Smallstr.lean`, `Amcc/Gen/SmallstrProof.lean`,
`Amcc/CSubset/Span.lean`, `Amcc/View/Span.lean` (`rep_spanAt`),
`Amcc/Logic/Ex.lean` (`ex_forN_inv`, `callAt_ex`), `Amcc/Gen/Fuzz.lean`,
`~/openacr/cpp/amc/smallstr.cpp`.

## 9. Open questions

- `AddStrptr` with a source overlapping the bytes it writes (a span over the
  row's dead bytes straddling the count): defined in AMCC (forward loop) but
  not specified; `amc`'s `memcpy` is undefined there. Default: leave it out
  of the specification.
