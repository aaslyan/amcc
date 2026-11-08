# Card: t6b — a ssim line into a new row; string fields compared

## 0. Header

| | |
|---|---|
| id | `t6b` (branch `port/t6b`) |
| reftype | `Global`, `Io`, `Pool` (the load path); `Cmp` (`dmmeta.fcmp`); `Fconst` in a `cfmt` ctype |
| catalog rows | `Global.InsertStrptrMaybe`, `Pool.InsertMaybe`, `Cmp.Cmp`, `Cmp.Lt` (proved); `Io.LoadStatic`, `Pool.UpdateMaybe`, `Cmp.Nextchar` (excluded) |
| tier | 5 |
| depends on | `ssim-read`, `ssim-arrays`, `cascdel` (`GetOrCreate`'s shape), `t5c` (`ccmp`), `t5a` (`Fconst`) |
| reference template | `Cascdel.getOrCreate_*` (calls composed by hypotheses); `SpanLibMem.eq_mbody` (a span loop on one memory); `Ccmp` (one expression over the fields) |
| shared files touched | `Gen/Schema.lean`, `Gen/Statements.lean`, `Dmmeta.lean`, `Ssim/Schema.lean`, `Core.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.32), `docs/port/catalog.tsv` |
| budget | 8 h for the card |
| status | `ssim-load`, `fcmp` proved; `fconst-ssim` not done (see the report) |

## 1. Scope

- In:
  - `E *E_InsertStrptrMaybe(amcc_span s)` per `cfmt` ctype with a root
    `Tpool`; `bool <Root>_InsertStrptrMaybe(amcc_span s)`, the dispatch;
    `E *E_InsertMaybe(E *rhs)` per pooled ctype of scalar fields, in a
    schema with a `cfmt`.
  - `dmmeta.fcmp` on an `rpascal` `Smallstr`: `uint8_t span_cmp(a, b, ci)`
    (library), `C_f_Cmp`, `C_f_Lt`.
  - A `ccmp` ctype with `rpascal` string fields: `Cmp`, `Eq`, `Lt`, `Min`,
    `Max` (`Gen/CcmpS.lean`).
- Excluded:
  - `Io.LoadStatic`: static tuples are compiled-in strings; CSubset has no
    string constants. A client calls the dispatch per line.
  - `Pool.UpdateMaybe`: needs `dmmeta.finput update:Y`, not read; `amc`
    takes the row out of its other indexes and does not put it back.
  - `Cmp.Nextchar`: private, with an in-out index (no address of a local);
    its case fold is `span_cmp`'s loop body.
- Rejected: `fcmp versionsort:Y` (`fcmp versionsort:Y (digits compared as
  numbers) is not generated`), `extrn:Y`, an `fcmp` on a non-`rpascal`
  string; `chash` on a `ccmp` ctype with a string field; `Update*` not
  emitted for such a ctype. `Fconst` in a `cfmt` ctype stays rejected (card
  `t5a`'s message).

## 2. `amc`'s behavior

| function | `amc` | AMCC |
|---|---|---|
| `Global.InsertStrptrMaybe(str)` | `GetTypeTag`, switch on the table id, `ReadStrptrMaybe` into a value, `InputMaybe` (user hook) | first word against each table's tag; `E_InsertStrptrMaybe` |
| `Pool.InsertMaybe(value)` | `Alloc`, `CopyIn`, `XrefMaybe`; on refusal `Delete`, `NULL` | the same; the copy is the scalar fields |
| `Pool.UpdateMaybe(value)` | find by primary key, remove from other indexes, copy fields; else `InsertMaybe` | excluded |
| `Io.LoadStatic` | each static tuple through `InsertStrptrMaybe` | excluded |
| `Cmp.Cmp(parent, rhs)` | `i32`; length compare, then `Nextchar` pairs until one differs | `u8` `0`/`1`/`2`; `span_cmp` |
| `Cmp.Lt` | `Cmp < 0` | `span_cmp == 0` |
| `Cmp.Nextchar` | next char, downcased when `casesens:N`, digit runs when `versionsort:Y` | the fold inside `span_cmp` |

Divergences: `docs/DIVERGENCE.md` §4.32.

## 3. The model

- Load: the callees' results (hypotheses); `XrefRes` for "no `XrefMaybe`
  or its answer"; `headW` the line's first word.
- Strings: `cmpW` (first differing byte, prefix below), `foldB`, `cmpF`.
- Ctype keys: `K` (`.n x` / `.s w`), `c1` per field, `cmpK`.

## 4. The CSubset shape

- `insDef`, `insMDef`, `dispDef` (`Gen/SsimLoad.lean`): straight-line calls;
  the dispatch has one `isBytes` arm per table.
- `span_cmp`: `forN` over the shorter length, a `u8` verdict; then the
  lengths (`Gen/Fcmp.lean`).
- `CcmpS.fn2`: one `span_cmp` call per string field into `_s_<f>`, then one
  `return` expression.

## 5. Theorems

`Gen/SsimLoadProof.lean`: `insertStrptr_kept/unread/refused/noMem`,
`insertMaybe_kept/refused/noMem`, `dispatch_hit`, `dispatch_miss`.
`Gen/FcmpProof.lean`: `cmpW_le/one/two/irrefl/trans/total`, `cmp_mbody`,
`cmp_mspec`, `fcmp_spec`, `flt_spec`. `Gen/CcmpSProof.lean`: `cmpK_le`,
`cmpK_refl`, `cmpK_swap`, `cmpK_trans`, `At.typed`, `cmp_spec`, `eq_spec`, `lt_spec`, `min_spec`,
`max_spec`.

## 6. Tests

`scripts/ssim/t6b_load.ssim`, `scripts/ssim/t6b_fcmp.ssim`.
