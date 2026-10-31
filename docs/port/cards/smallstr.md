# Card: smallstr — inline strings (`Smallstr`, `rpascal`)

## 0. Header

| | |
|---|---|
| id | `smallstr` (branch `port/smallstr`) |
| reftype | `Smallstr` (`dmmeta.smallstr`: length, `strtype`, `pad`) |
| catalog rows | `Smallstr.Init`, `.N`, `.Max`, `.Add` → `proved` (for `rpascal`); `.Getary`, `.AddStrptr`, `.SetStrptr`, `.AssignStrptr`, `.CtorStrptr`, `.ReadStrptrMaybe`, `.Print` → card `smallstr-strptr` |
| tier | 1 (140 corpus fields; every business schema has names and codes) |
| depends on | none for this card; `smallstr-strptr` depends on `csubset-bytespan` |
| reference template | `Templates/Smallstr.lean` (the model, `absRpascal_encode`, the four `FunDef`s); `Ptr` for a per-field template in `Gen/Schema.lean` |
| shared files touched | `Gen/Schema.lean` (`generated`, `emitField`), `Gen/Statements.lean`, `Dmmeta.lean` checker examples, `docs/API.md`, `docs/DIVERGENCE.md` (§3.8 is out of date: `u8` exists) |
| budget | S1–S2 2 h, S3 1 h, S4 6 h, S5 1 h |
| status | S6 (proved; view rule deferred) |

## 1. Scope

- In: a schema with `Smallstr` fields is accepted. Every shape lowers to its
  `u8` array (`Dmmeta.fieldTy`: `N + 1` bytes for `rpascal`, `N` otherwise).
  An `rpascal` field also gets its count byte `n_<f>` on the owning struct and
  four operations: `Init`, `N`, `Max`, `Add`.
- Padded shapes (`rightpad`, `leftpad`; 120 of the corpus's 140) get the
  array and no operations: their read-back law is false without a side
  condition `amc` never states (`docs/DIVERGENCE.md` §3.7, a design decision
  deferred there). Recorded, not guessed.
- Excluded to `smallstr-strptr`: every function taking or returning a byte
  span (`strptr`, `aryptr`), which CSubset cannot express yet.
- Not here: a `Smallstr` field as a hash or tree key (keys are one scalar
  field; card `composite-keys`).

## 2. `amc`'s behavior (`cpp/amc/smallstr.cpp`)

| function | effect | returns | source |
|---|---|---|---|
| `Init` | count := 0 (the bytes are not cleared) | — | `tfunc_Smallstr_Init` |
| `N` | — | the count | `tfunc_Smallstr_N` (`rpascal`: `n_ch`) |
| `Max` | — | `N` (an enum constant) | `tfunc_Smallstr_Max` |
| `Add(c)` | if count < N: `ch[count] = c; count++` | — | `tfunc_Smallstr_Add` |

Divergences (already in the template): `Max` is a function, not an enum
constant; `Add` copies the count to a `u32` local before indexing (a
subscript must be a `u32` local in the subset).

## 3. The abstract model

The value is a byte string of length ≤ N: `absRpascal ch n = ch.take n`, with
the invariant `n ≤ N` (`RpascalInv`). Its proved laws stay as they are
(`absRpascal_encode`, `encodeRpascal_injective`).
- `Init`: the value becomes `[]`.
- `N`: returns the value's length.
- `Max`: returns `N`.
- `Add c`: the value becomes `v ++ [c]` when `|v| < N`, else it is unchanged.

## 4. The CSubset shape

The template's `initDef`, `sizeDef`, `maxDef`, `addDef`, unchanged. No loops,
no allocation, no traps (`Add`'s subscript is `< N` into an `N + 1` array).

## 5. Theorems

### 5.1 Call specifications
On the row's two fields, `Str` value `v`, invariant `|v| ≤ N`:
`init_spec`, `n_spec`, `max_spec`, `add_spec` (both outcomes), each with
`PWrites` naming only `f` and `n_f` of that row.
### 5.2 Index / xref: n/a.
### 5.3 View: the row's value read and written through these four calls, by
the client tactic (`vcall_*`); a field rule for the array value if the view
lacks one for inline arrays of scalars.
### 5.4 Laws: `add` then `n` is `n + 1` below `N`; `init` then `n` is 0;
`n ≤ max` always.
### 5.5 Requirement properties: from `amc`'s documented behavior (§2): a full
string is unchanged by `Add` (no overrun), and the bytes before the count are
never altered by `Add` (append-only). Arithmetic in `Nat`.
### 5.6 Strengthenings: none.
### 5.7 As proved (`Gen/SmallstrProof.lean`)
`Rep f N m o v`, `Foot o f`; `init_spec`, `init_rep`, `init_writes`,
`n_spec`, `max_spec`, `add_room`, `add_full`, `add_spec`; laws `n_init`,
`n_add`, `n_le_max`; requirement properties `add_full` (no overrun) and
`add_keeps_prefix` (append-only, room or full). Statement notes: `Add`,
`n_add` and `n_le_max` take `N < 256` (the checker's ceiling, discharged by
`decide` per field), because the count is a `u8` and `count + 1` is cast
back to one; `init_rep` asks only for the array's `N + 1` bytes and a
readable count, not a `Rep` of an old value. §5.3 (view) is deferred: the
view models scalar fields only, and a string field there is a new kind of
field value, not a rule (card `smallstr-view`).

## 6. Tests

- Schema `scripts/ssim/smallstr_ops.ssim`: a root with a pool of rows, each
  with an `rpascal` name (length 16) and a `rightpad` code (length 8), plus a
  list, so strings sit beside an index.
- Differential: `scripts/fuzz.sh scripts/ssim/smallstr_ops.ssim 4000 1 2 3`;
  `Add` past `Max` is exercised by the random draw (length 16, many adds).
- Acceptance: `scripts/schema-proofs.sh --random`, with `randschema.py`
  drawing `rpascal` strings on row ctypes.
- Checker: the `Dmmeta.lean` examples for an accepted `rpascal` field and a
  padded one (accepted, no operations).

## 7. Acceptance checklist

- [x] catalog rows set
- [x] theorems in §5 exist, no `sorry`/`admit`/`native_decide`/new `axiom` (§5.3 deferred)
- [x] S5 gate passed
- [x] `docs/API.md` section; `docs/DIVERGENCE.md` §3.8 rewritten (u8 exists; what is and is not emitted)
- [x] report `docs/port/reports/smallstr.md`

## 8. Files to read

`Amcc/Templates/Smallstr.lean`, `Amcc/Dmmeta.lean` (`smallstr?`, `fieldTy`),
`Amcc/Gen/Schema.lean` (`generated`, `emitField`), `Amcc/Gen/PtrProof.lean`
(a per-field template's specs), `Amcc/View/Tactic.lean`,
`~/openacr/cpp/amc/smallstr.cpp`.

## 9. Open questions

- Padded strings: side-conditioned read-back with a normalizing `Set`, or a
  corpus check that no stored value ends in the pad? Default: neither here;
  padded fields stay storage-only until the owner decides (§3.7).
