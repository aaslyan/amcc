# Card: t6c — length-framed messages (`msgs`) and the wire codecs (`ctype-codec`)

## 0. Header

| | |
|---|---|
| id | `t6c` (branch `port/t6c`) |
| reftype | `Opt`; `Ctype` (`dmmeta.lenfld`, `dmmeta.ckafka`, `dmmeta.fkafka`, `dmmeta.cfast`) |
| catalog rows | `Opt.Get`, `Getary`, `Print`, `ReadStrptrMaybe`; `Ctype.GetMsgLength`, `GetMsgMemptr`; `Ctype.FastEncode`, `FastDecode`, `FixEncode`, `KafkaEncode`, `KafkaDecode` |
| tier | 5 |
| depends on | `varlen` (inline tails), `ssim-read` (`C_Print`, `C_ReadStrptrMaybe` and their specifications), `t5a` (the line `uint8_t (*out)[1024]`) |
| reference template | `Fconst` (a ctype-level construct with its own spec module); `SsimPrint.putBytes_ex` (bytes into the line) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Statements.lean`, `Core.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.33), the catalog |
| budget | 8 h |
| status | `proved` (8 rows), `excluded` (5 rows) |

## 1. Scope

- In (`msgs`): `GetMsgLength` for every ctype with a `dmmeta.lenfld`; an
  `Opt` field's `Get`; `Print` when the record has a `cfmt`;
  `ReadStrptrMaybe` when it has a `cfmt` and no length field of its own.
- In (`ctype-codec`): `KafkaEncode` and `KafkaDecode` for fixed-width fields
  (`u8`, `bool`, `u32`, `u64`, `i64`), with the round trip.
- Excluded, with reasons:
  - `Ctype.GetMsgMemptr`, `Opt.Getary`: a struct's bytes as a span. A span
    is a window onto a `u8` array; a struct in CSubset's memory is a value,
    so the bytes do not exist to point at.
  - `Ctype.FastEncode`, `FastDecode`: FAST (stop-bit integers, presence maps,
    copy/delta/increment operators whose dictionary state lives across
    messages, templates and template ids). A codec of its own size; no
    corpus ctype has a `dmmeta.cfast`, and nothing in the exchange needs it.
  - `Ctype.FixEncode`: `amc` emits it only for a `dmmeta.cfast` ctype (the
    FAST template rendered as FIX tag=value), so it follows FAST; the FIX
    gateway lives in OpenACR (owner's decision), so no proof is needed here.
- Rejected at generation (`schema rejected`): an `Opt` without a lenfld on
  its owner, not last, or twice; a message field other than `Val`, `Pkey`,
  `Smallstr`, `Bitfld`; a length field not `u8`/`u32`; `scale` outside
  1 … 65535, `|extra|` ≥ 65536; a `Varlen` with a lenfld (card
  `varlen-elem`); Kafka `flexible_versions`, `nullable_versions`,
  `tagged_versions`, `kind:response`, and wire fields of other types.

## 2. `amc`'s behavior

`cpp/amc/opt.cpp`, `ctype.cpp` (`GetMsgLength`, `GetMsgMemptr`),
`main.cpp:LengthExpr`, `kafka.cpp:KafkaCodec`, `fast.cpp`.

| function | effect | returns |
|---|---|---|
| `GetMsgLength(parent)` | — | `i32(parent.f * S - E)` |
| `GetMsgMemptr(row)` | — | `memptr((u8*)&row, length)` |
| `Opt.Get(parent)` | — | `(C*)((u8*)&parent + sizeof(P))` when `sizeof(P) + sizeof(C) <= length` (and, when `C` has a lenfld, `clen >= sizeof(C)` and `sizeof(P) + clen <= length`), else `NULL` |
| `Opt.Getary(parent)` | — | the bytes after `sizeof(P)` up to the length |
| `Opt.Print(parent, out)` | appends `*Get(parent)` when there is one | — |
| `Opt.ReadStrptrMaybe(parent, s)` | with a record lenfld: reads a default `C` from `s` into the message being built, sets the record's length | success |
| `KafkaEncode(buf, parent, version)` | appends each `fkafka` field the version has, big-endian | — |
| `KafkaDecode(buf, parent, version)` | reads them back, field by field | `ok` |

Divergences: `docs/DIVERGENCE.md` §4.33 (inline record, exact tests,
`uint32_t` length and version, `Print`/`Encode` into the line, `Decode`
all-or-nothing, the read sets the owner's length).

## 3. The abstract model (L3)

Messages (`Gen/Msgs.lean`): `Lf` (field, type, scale, extra), `Lf.total n =
n * S - E` (Int), `Op`, `Mg`; `present g op n k`; `Lf.cover need` (least `n`
with `total n ≥ need`). Representation: `Lf.Holds l m q n`, the record at
`fldPath o f` (`SsimProof.RowRep` for `Print`/`Read`).

Kafka (`Gen/KafkaProof.lean`): `be w x`, `foldBE`, `fromBE`, `encM v ps`,
`encLen v fs`, `decM v ps bs`, `mix v fs r0 r`; `KRep m o ps`.

## 4. The CSubset shape (L2)

`Msgs.lenDef` (one `return`), `getDef` (`present ? &row->f : NULL`),
`printDef` (`if (present) _r = C_Print(&row->f, out);`), `readDef`
(`_ok = C_ReadStrptrMaybe(&row->f, s); if (_ok) row->len = cover;`).
`Kafka.encodeDef`: version test, `_n` summed (`sizeSS`), fit test, then per
field `(*out)[_p] = (uint8_t)(row->x / 256^j); _p = _p + 1;` most significant
first. `decodeDef`: version test, `_n`, `s.n < _n` test, then per field
`_w = 0; _w = _w * 256 + s.p[_i]; _i = _i + 1; … row->x = (T)_w;`. No loops.

## 5. Theorems

### 5.1 Call specifications
`Msgs.len_spec`, `get_spec`, `print_spec`, `read_spec`; `Kafka.encode_spec`,
`decode_spec` — the tables in `docs/API.md`.
### 5.2 Index / xref: n/a (no index).
### 5.3 View: n/a (value-like fields).
### 5.4 Laws
`Msgs.read_present`; `Kafka.decM_encM`, `decM_encM2`, `mix_self`,
`foldBE_be`, and the memory-level `Kafka.roundtrip` (encode then decode
gives the values back).
### 5.5 Requirement properties
`get_spec` is stated on `present`, written from `amc`'s three tests as
integer inequalities; `ev_present` shows the emitted `uint64_t` test is it.
### 5.6 Strengthenings: none (no existing statement changed).

## 6. Tests

- `scripts/ssim/t6c.ssim`: `Msg` (u32 length, extra 0, an `Opt` `Body` with
  a `cfmt`: `Get`, `Print`, `ReadStrptrMaybe`), `Frame` (u8 length, scale 4,
  extra −2, an `Opt` `Sub` with its own length: the three-test `Get`), `Sub`,
  and `Req` (Kafka, valid versions 0–3, fields from versions `0+`, `1+`,
  `0-2`, `2+`, one field not on the wire).
- `scripts/schema-proofs.sh scripts/ssim/t6c.ssim`;
  `scripts/fuzz.sh scripts/ssim/t6c.ssim 2000 1`.

## 7. Acceptance checklist

- [x] eight rows `proved`, five `excluded` with reasons
- [x] no `sorry`, no new axioms
- [x] light gates
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.33, catalog
- [x] report `docs/port/reports/t6c.md`

## 8. Files to read

`Amcc/Gen/Msgs.lean`, `MsgsProof.lean`, `Kafka.lean`, `KafkaProof.lean`;
`Amcc/Gen/SsimPrint.lean` (`print_spec`, `x_set_didx`, `putBytes_ex`),
`SsimProof.lean` (`readStrptr_spec`).

## 9. Open questions

- Kafka strings, byte arrays, arrays and the flexible encoding (varints,
  tagged fields) — need a growing output buffer or a bounded one with
  varints; a card of its own.
- `Opt.ReadStrptrMaybe` for a record with its own length field (`amc`'s only
  case): needs the record's length written after the read without breaking
  `RowRep`; follow-up.
- `typefld`/`Msgs` dispatch (`Opt.Print` and `ReadStrptrMaybe` by message
  type) — not generated.
