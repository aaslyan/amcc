# Card: varlen — the variable-length tail of a record (`Varlen`)

## 0. Header

| | |
|---|---|
| id | `varlen` (branch `port/varlen`) |
| reftype | `Varlen` (capacity from an optional `dmmeta.inlary` `max`) |
| catalog rows | `Varlen.Init`, `.N`, `.Addr`, `.Getary`, `.ReadStrptrMaybe` → `proved`; `.curs` → `excluded` (replaced by `Getary` and a loop over the span); `.Print` → `todo`, card `varlen-ssim` |
| tier | 1 (39 corpus fields: message text and payloads, the FIX gateway's frames) |
| depends on | `smallstr-strptr` (spans, `SpanRep`, the copy-loop lemmas), `csubset-bytespan` |
| reference template | `Templates/Smallstr.lean` + `Gen/SmallstrStrptr.lean` (a per-field template adding fields to its owner; memory-level call specifications; the copy loop by `ex_forN_inv`) |
| shared files touched | `Dmmeta.lean` (one `AttrTag.fits` arm: an `inlary` record may describe a `Varlen`), `Gen/Schema.lean` (`generated`, an `emitField` arm), `Gen/Statements.lean` (a `Varlen` section), `scripts/Statements.lean`, `Core.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§3.11), `docs/port/catalog.tsv` |
| budget | S1–S2 1 h, S3 1 h, S4 4 h, S5 1 h |
| status | S6 (proved; report `docs/port/reports/varlen.md`) |

## 1. Scope

- In, for a `Varlen` field `f` of `arg:u8` or `arg:char` on any record ctype
  `C` (the root, a pooled row): the array `uint8_t f[K]` and the count
  `uint32_t n_f`, added to `C` by the template, and five functions:
  `C_f_Init`, `C_f_N`, `C_f_Addr`, `C_f_Getary`, `C_f_ReadStrptrMaybe`.
- Capacity `K`: the field's `dmmeta.inlary` `max`, else 1024
  (`Templates.Varlen.defaultCap`).
- Rejected, with these messages:
  - another element type: `"C.f: Varlen of <arg>: only u8 or char elements are generated"`
    (the corpus's `u32` and message-struct tails: a follow-up card, which
    needs arrays of other scalars in spans);
  - a capacity that is not a legal array size: `"C.f: Varlen capacity <K> is not a legal array size"`;
  - a non-`Varlen` field after it (`amc`'s `amc.varlen_last`): `"C.f: Varlen field(s) must be last"`.
- Excluded:
  - `curs` (`Reset`, `ValidQ`, `Next`, `Access`): `amc`'s cursor walks a raw
    byte pointer and returns a reference to the element. CSubset has no
    reference results and no pointer arithmetic; the same walk is a `forN`
    over `Getary`'s span (`spanLen`, `spanAt`), which a client already proves
    with the span rules.
- Not here: `Print` (a `Varlen` field printed as part of its row's ssim
  line) — the row printer is `ssim-read`'s `C_Print`, whose proof covers a
  closed set of field kinds; adding one is card `varlen-ssim`.
- No message length field (`dmmeta.lenfld`): the count is stored (§2).

## 2. `amc`'s behavior (`cpp/amc/varlen.cpp`)

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Addr` | parent | — | — | `(u8*)&parent + sizeof(parent)` (+ the previous varlen's end) | `tfunc_Varlen_Addr` |
| `N` | parent | — | — | last field: `(max(length, sizeof) - sizeof - prevend) / sizeof(elem)` from the length field; else `(end - prevend) / sizeof(elem)` | `tfunc_Varlen_N` |
| `Getary` | parent | — | — | `aryptr(Addr, N)` | `tfunc_Varlen_Getary` |
| `Init` | parent | — | not the last field: `$name_end = 0`; the last: nothing (the length field says the tail is empty) | — | `tfunc_Varlen_Init` |
| `ReadStrptrMaybe` | parent, `strptr` | the message is being built in `algo_lib::_db.varlenbuf` | `char`/`u8`: the string's bytes appended to the buffer (the tail) | `true` | `tfunc_Varlen_ReadStrptrMaybe` |
| `curs` | parent | the length field is set | iterate the elements | — | `tfunc_Varlen_curs` |
| `Print` | parent, `cstring&` | — | `Inlary_Print`: the elements | — | `tfunc_Varlen_Print` |

Unspecified by `amc`: the bytes past the struct are whatever the buffer
holds; reading the tail of a struct not inside a large-enough buffer is
undefined.

Divergences (`docs/DIVERGENCE.md` §3.11):
1. **The tail is inline, with a capacity.** AMCC's memory has no bytes past
   a struct, so the tail is `uint8_t f[K]` inside it and the count is
   `n_f` (in elements). There is no `sizeof` arithmetic and no length field.
2. **`ReadStrptrMaybe` refuses a string longer than `K`** (returns `false`,
   the row unchanged); `amc` grows the buffer and always returns `true`. It
   sets the value (the tail is the string), as `amc`'s does for the one
   tail it builds.
3. **`Getary` returns a read-only `amcc_span`**, not a writable `aryptr`
   (writes go through `ReadStrptrMaybe`), as `Smallstr`'s (`csubset-bytespan` §1).
4. **`Addr` returns `&row->f[0]`**: a pointer to the first element, of no
   further use without pointer arithmetic, which CSubset lacks; kept for
   `amc`'s API.
5. `Init` resets the count for every field (the last one included).
6. Elements are bytes only; `curs` is not emitted (§1).

## 3. The abstract model

The value is a byte string `v` with `|v| ≤ K`. `Rep fld K m o v`: the row at
`o` has the `u8` array `fld` of exactly `K` bytes `bs`, the `u32` count
`n_fld = k` with `k ≤ K`, and `bs.take k = v`.
- `Init`: the value becomes `[]` (from any array of `K` bytes and readable
  count).
- `N`: returns `|v|`.
- `Addr`: returns the path of element 0.
- `Getary`: returns a span reading `v`.
- `ReadStrptrMaybe s`: `|s| ≤ K`: the value becomes `s`, returns `true`;
  else nothing changes, returns `false` (`readM K v s`).
Writes: only the row's `fld` and `n_fld` (`Foot`).

## 4. The CSubset shape

`Templates/Varlen.lean`: `initDef` (`row->n_f = 0u`), `sizeDef`
(`return row->n_f`), `addrDef` (`return &row->f[0]`), `getaryDef`
(`amcc_span_of(row->f, 0u, row->n_f)`), `readStrptrDef`:
```c
_n = (s).n;
if ((K < _n)) { return false; }
for (_i = 0; _i < _n; ++_i) { row->f[_i] = (s).p[_i]; }
row->n_f = _n;
return true;
```
Locals `u32`, zeroed. One `forN`, bounded by `_n ≤ K`. No allocation, no
traps (subscripts `< K`, span reads `< s.n`).

## 5. Theorems

### 5.1 Call specifications (`Gen/VarlenProof.lean`, namespace `Amcc.Gen.Varlen`)
- `init_spec`: `Init` returns, memory `wrP m o (n_fld) (.u32 0)`; `init_rep`:
  from an array of `K` bytes and a readable `u32` count, the row holds `[]`;
  `init_writes`: `PWrites (Foot o fld)`.
- `n_spec`: `Rep … v` → returns `.u32 |v|`, memory unchanged.
- `addr_spec`: `Rep … v`, `0 < K` → returns `.ptr (elemP o fld 0)`, memory unchanged.
- `getary_spec`: returns `.span (fldPath o fld) 0 |v|`, memory unchanged;
  `getary_rep`: that span reads `v` (`SpanRep`).
- `readStrptr_spec`: for a source `SpanRep m P off len s`, any `P` (the
  row's own field included): ∃ m', returns `.bool (decide (|s| ≤ K))`,
  `Rep … m' o (readM K v s)`, `PWrites (Foot o fld) m m'`.
### 5.2 Index / xref: n/a (a value field).
### 5.3 View: n/a (as `Smallstr`: string fields on the view are card `smallstr-view`).
### 5.4 Laws
- `n_init`: after `Init`, `N` returns 0.
- `readStrptr_getary`: after a successful `ReadStrptrMaybe(s)`, `Getary`
  returns a span reading `s`.
- `rep_length_le`: `|v| ≤ K` always.
### 5.5 Requirement properties (in `Nat`, from §2)
- `readStrptr_ok`: `|s| ≤ K` → returns `true` and the value is `s`.
- `readStrptr_long`: `K < |s|` → returns `false` and memory is unchanged.
- `readStrptr_src`: a source apart from the row's field reads the same
  bytes after the call.
- `readStrptr_self`: a source that is a part of the row's own value: the
  value becomes that part (aliasing).
### 5.6 Strengthenings: none.

## 6. Tests

- Schema `scripts/ssim/varlen.ssim`: a root `Log` with a pool of `Msg` rows
  and a list; each `Msg` has a `char` tail `text` (capacity 32) and a `u8`
  tail `data` (capacity 8), both last; the root has a tail `scratch` with
  the default capacity, so a `Varlen` sits on the root and on a pooled row.
- Differential: `scripts/fuzz.sh scripts/ssim/varlen.ssim 4000 1 2 3`, and
  with `FAULT=7` (the pool allocates). The fuzzer's span arguments already
  draw over live rows' byte arrays (`smallstr-strptr`), the row's own field
  included, some longer than the capacity.
- Requirement oracle: after `ReadStrptrMaybe` the fuzzer checks the value
  against `if |s| ≤ K then s else v` and the result against `|s| ≤ K`, on
  Lean lists. A planted variant (`K < _n` as `K + 1 < _n`) must fail it.
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5`; `randschema.py`
  draws a `Varlen` tail (small capacity) on some row ctypes.

## 7. Acceptance checklist

- [x] every catalog row in §0 is `proved` or `excluded` with a reason (`Print`: card `varlen-ssim`)
- [x] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gate passed (full build, `schema-proofs.sh --random 1 2 3 4 5`, `fuzz.sh`, `statements.sh`, `smoke.sh`)
- [x] `docs/API.md` section added; `docs/DIVERGENCE.md` §3.11 added
- [x] report written (`docs/port/reports/varlen.md`)

## 8. Files to read

`Amcc/Templates/Smallstr.lean`, `Amcc/Gen/SmallstrStrptr.lean` (`SpanRep`,
`cpy`, `src_cases`, `setStrptr_core`), `Amcc/Gen/SmallstrProof.lean`
(`x_set_fidx`, `readMem_elemP`), `Amcc/Logic/Ex.lean`, `Amcc/Gen/Fuzz.lean`,
`~/openacr/cpp/amc/varlen.cpp`, `~/openacr/include/gen/ams_gen.inl.h`
(`LogMsg_text_*`).

## 9. Open questions

- The capacity: an AMCC-only record, or `dmmeta.inlary` on the field?
  Default: `dmmeta.inlary` (no new table; `Thash` already reads its bucket
  count from one), with 1024 when absent so corpus schemas are accepted.
- Tails of `u32` and of message structs (the corpus's `atf_amc` tests,
  `ams.MsgBlock`): default: rejected here, card `varlen-elem`.
