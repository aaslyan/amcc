# Card: t5a — a full `Ptr` stops `XrefMaybe`; `Fconst`

## 0. Header

| | |
|---|---|
| id | `t5a` (branch `port/t5a`) |
| reftype | `Ptr` under an xref (`dmmeta.xref`); `Fconst` (`dmmeta.fconst`) |
| catalog rows | `Fconst.GetEnum`, `SetEnum`, `ToCstr`, `Print`, `SetStrptr`, `SetStrptrMaybe`, `ReadStrptrMaybe`; the `Ptr` fix moves no row (`Ptr.InsertMaybe`/`Remove` were `proved`) |
| tier | 5 |
| depends on | `tier3-small` (`Xref.ptrIx`), `ssim-read` (span and ssim libraries), `tier5-triage` |
| reference template | `uniqStmt` / `IxSpec.find` (the pre-check); `Bitfld` (a value-like field); `SsimProof.numBody_ex`, `SsimPrint.putBytes_ex` |
| shared files touched | `Gen/XrefProof.lean`, `Gen/Schema.lean`, `Gen/Statements.lean`, `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Fuzz.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.28); also `CSubset/Syntax.lean`, `Codegen/Print.lean`, `Parse.lean`, `Split.lean` (`Program.consts`) |
| budget | 6 h |
| status | `proved` |

## 1. Scope

- In (`ptr-xref-fix`): `XrefMaybe` checks a `Ptr` index with `Get()` before
  any insert; `xrefMaybe_spec` unchanged, `Xref.ptrIx` with a real `Fit`.
- In (`fconst`): the constants as `static const`s, and the seven functions,
  each with a call specification.
- Excluded: none of the seven. Rejected (`schema rejected: fconst …`):
  string-valued fields and `bool`; non-decimal values (`LE_STR…`, C
  expressions; at read time); empty names, names with other than
  `[A-Za-z0-9_]`; a bit set or a `Bitfld`'s source; a ctype with a `cfmt`;
  a name given twice; a constant whose C name is a generated function's.

## 2. `amc`'s behavior

`Ptr`: `amc`'s `XrefMaybe` calls `InsertMaybe` and returns `false` when the
`Ptr` was full, after the other indexes were written. AMCC now checks first
(§4.28).

`Fconst` (`cpp/amc/fconst.cpp`, `enum.cpp`, `gen.cpp:gen_prep_fconst`), for
a non-string, non-bitset field:

| function | arguments | effect | returns |
|---|---|---|---|
| `GetEnum` | parent | — | the field as the enum |
| `SetEnum` | parent, rhs | field = rhs | — |
| `ToCstr` | parent | — | the first name of the value (`ind_fconst_int` keeps the first), or `NULL` |
| `Print` | parent, `cstring &lhs` | appends the name, else the number | — |
| `SetStrptrMaybe` | parent, `strptr rhs` | field = the named value, if any | whether |
| `SetStrptr` | parent, rhs, dflt | `SetStrptrMaybe`, else `SetEnum(dflt)` | — |
| `ReadStrptrMaybe` | parent, rhs (only with a `cfmt`) | a name, else the type's reader | whether |

Divergences (all in `docs/DIVERGENCE.md` §4.28): constants are
`static const`s; functions take a row pointer (the root's address under the
root); `ToCstr`/`Print` write into the caller's line from `pos` and return
the position after (no string constants in CSubset); `ReadStrptrMaybe` for
every such field; name compares in file order instead of a length/prefix
switch (same answer).

## 3. The abstract model (L3)

`Fc` = owner, field, type, `cs : List (List UInt8 × Nat)`. `nameOf cs v`,
`valOf cs w`, `printM cs v`, `readM f w` (`Gen/Fconst.lean`,
`FconstProof.lean`). The representation is the field itself:
`rdP m o f.fld = some (enc f.ty v)`.

For the `Ptr`: `Fit _ _ v q := v = [] ∨ v = [q]`, `Ok o _ q := Sep o q`.

## 4. The CSubset shape (L2)

`getEnumDef`, `setEnumDef`, `toCstrDef` (an `if (row->f == K)` arm per
constant writing the name with `putBytes`), `printDef` (`ToCstr`, then
`ssim_put_u64` when it wrote nothing), `setStrptrMaybeDef` (an `isBytes` arm
per constant), `setStrptrDef`, `readStrptrMaybeDef` (`SetStrptrMaybe`, then
the ssim reader's `numBody`). No loops of their own, no allocation. A
program with constants takes `SsimLib.withLib`.

`XrefIx.fitCall?`: `Find` with the key for a unique hash, `Get` for a `Ptr`;
`XrefMaybe`'s `_f<k>` local and check follow it.

## 5. Theorems

### 5.1 Call specifications
`Fconst.getEnum_spec`, `setEnum_spec`, `setStrptrMaybe_spec`,
`setStrptr_spec`, `readStrptrMaybe_spec`, `toCstr_spec`, `print_spec` — the
table in `docs/API.md` (`Fconst`).
### 5.2 Index / xref
`IxSpec.getChk`, `IxSpec.get` (`Get()` says whether `q` fits);
`fitTriv` now needs `getChk = false` too. `Xref.ptrIx` takes `Get`'s
lookup. `xrefMaybe_spec`: statement unchanged.
### 5.3 View: n/a (the field is a scalar; the view's field rules apply).
### 5.4 Laws: n/a beyond the model's definitions.
### 5.5 Requirement properties: the specifications are stated on `valOf`,
`nameOf`, `printM`, `readM`, written from `amc`'s behavior (first name of a
value, first constant of a name).
### 5.6 Strengthenings
`XrefProof.xrefMaybe_names` (`f` local for `fitCall?.isSome`, weaker
hypothesis); `Xref.ptrIx`'s `insert` now from `Sep` alone (`Ok` weaker).
`uniq_nil` takes `fitCall? = none` (internal, unused).

## 6. Tests

- `scripts/ssim/t5a_fconst.ssim`: a root field and three row fields, `u8`,
  `u32`, `u64`, two names for one value, a value past `2^63`, names longer
  than eight bytes; the root's 1024-byte line.
- `scripts/fuzz.sh scripts/ssim/t5a_fconst.ssim 2000 1`; the fuzzer learned
  line arguments (`&h.f`) and draws name spans near a line's start.
- `scripts/schema-proofs.sh` on it, and on `tier3_small`, `round1`, `wide`.

## 7. Acceptance checklist

- [x] the seven rows `proved`
- [x] theorems under their names; no `sorry`/axioms
- [x] light gates (the full suite is the batch's)
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.28
- [x] report `docs/port/reports/t5a.md`

## 8. Files to read

`Amcc/Gen/XrefProof.lean` (`IxSpec`, `uniqStmt`, `ex_uniqs`),
`Amcc/Gen/XrefIx.lean` (section `ptr`), `Amcc/Gen/Fconst.lean`,
`Amcc/Gen/FconstProof.lean`, `Amcc/Gen/SsimProof.lean` (`numBody_ex`,
`me_isBytes`), `Amcc/Gen/SsimPrint.lean` (`putBytes_ex`, `putU64_spec`).

## 9. Open questions

- The ssim line of a `cfmt` ctype with constants (read and printed by name,
  `amc`'s behavior) — rejected now; a card of its own (`fconst-ssim`).
- String-valued constants (`const char *`) — rejected; they would need
  CSubset string constants.
