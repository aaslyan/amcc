# Report: card `t6c` — length-framed messages (`msgs`), wire codecs (`ctype-codec`)

Branch `port/t6c` from `main` `72053ef`. Not merged. 2026-11-07.

## Rows

| rows | decision |
|---|---|
| `Ctype.GetMsgLength` | proved (`Msgs.len_spec`) |
| `Opt.Get` | proved (`Msgs.get_spec`, `ev_present`) |
| `Opt.Print` | proved (`Msgs.print_spec`), emitted when the record has a `cfmt` |
| `Opt.ReadStrptrMaybe` | proved (`Msgs.read_spec`, `read_present`), emitted when the record has a `cfmt` and no length field of its own |
| `Ctype.KafkaEncode`, `KafkaDecode` | proved (`Kafka.encode_spec`, `decode_spec`), with the round trip (`Kafka.decM_encM`, `decM_encM2`, `roundtrip`) |
| `Ctype.GetMsgMemptr`, `Opt.Getary` | excluded: they return a struct's bytes as a span, and in CSubset a span is a window onto a `u8` array while a struct is a value with no bytes to point at |
| `Ctype.FastEncode`, `FastDecode` | excluded: FAST needs stop-bit integers, presence maps, operator dictionaries kept across messages, and templates; no corpus ctype has a `dmmeta.cfast` |
| `Ctype.FixEncode` | excluded: `amc` emits it only for a `dmmeta.cfast` ctype, so it depends on FAST; the FIX gateway lives in OpenACR |

## Stages and commits

| stage | commit | what |
|---|---|---|
| msgs S1–S4 | `t6c (msgs S1-S4): …` | reads `dmmeta.lenfld`, `ckafka` and `fkafka`; adds `Gen/Msgs.lean` (resolution, `wireSize`, the four emitters) and `Gen/MsgsProof.lean`; adds `Gen/Kafka.lean` (the emitters); wires `Gen/Schema.lean` (`.Opt` generated, the record inline on the owner, functions after the ssim ones) and `layoutDeps`; adds the test schema; fuzz seed 1 |
| codec S3–S4 | `t6c (ctype-codec S3-S4): …` | `Gen/KafkaProof.lean`: the model, `putE_ex` (computed bytes into the line), `getBs_ex`, `encFs_ex`, `decFs_ex`, the two call specifications, the round trip |
| S5–S6 | `t6c (S5-S6): …` | the statement generator (a module per message and per Kafka ctype), `scripts/Statements.lean` (`t6cSpecs`), API, DIVERGENCE §4.33, catalog, card, report |

## Decisions

1. **The record is stored inline** (`C f` on the owner, through `Msgs.ownerField`), the same choice as `Varlen`. The length field still decides whether the record is there, as in `amc`. `sizeof` is the packed size of the declared fields (`wireSize`).
2. **The length tests are exact.** `amc` compares `i32`s. Here `extra` is moved to the side where it is non-negative and the comparison is done on `uint64_t`, so the emitted test is the integer inequality itself (`ev_present`). The bounds come from the schema: length field `u8`/`u32`, `scale` below 2^16, `|extra|` below 2^16, sizes below 2^20.
3. **`ReadStrptrMaybe` sets the owner's length** to `cover`, the least value that makes the record present (`read_present`). `amc` sets the record's own length and leaves the owner's to the owner's reader. AMCC has no `varlenbuf` pass, so the case where the record has its own length field is left for a follow-up.
4. **Kafka**:
   - Only fixed-width fields.
   - The version is `uint32_t`.
   - `Encode` writes into the caller's line from `pos`, the way the ssim printers do.
   - `Decode` checks the whole length before it writes anything, so it is all-or-nothing.
   - Big-endian bytes are produced with `/ 256^j` and a `uint8_t` cast, not with shifts.
   - Decode accumulates in a `uint64_t` word.
5. **The round trip** is proved twice:
   - on the model: `decM v ps (encM v ps ++ rest) = values`;
   - in memory: `Encode` then `Decode` of the bytes it wrote. Fields the version does not have keep the target row's values (`mix`, and `mix_self` when the target already held them).

## Strengthenings

None. No existing statement changed.

## Divergences

`docs/DIVERGENCE.md` §4.33.

## Gates (local, final tree)

| gate | result |
|---|---|
| `lake build` | pass, 307 jobs |
| `scripts/schema-proofs.sh scripts/ssim/t6c.ssim` | OK: 118 theorems, standard axioms, 35 functions covered, 0 not covered |
| `scripts/fuzz.sh scripts/ssim/t6c.ssim 2000 1` | OK: 3483 operations, 42/46 functions called. Never called: the three ssim printers' library writers, and `Sub_GetMsgLength` (no `Sub` row is pooled; `Sub` is only an embedded record) |

Not run here (left to the batch): `--random`, `statements.sh`, `FAULT`. `docs/STATEMENTS.txt` was not edited.

## Shared files touched (each a small append tagged `t6c`)

- `Amcc/Dmmeta.lean`: `Lenfld`, `Ckafka`, `Fkafka`; `Db.lenflds`, `ckafkas`, `fkafkas`; `layoutDeps` (an `Opt` orders like an embedding).
- `Amcc/Ssim/Schema.lean`: `readInt?`, the three readers, `assemble`, the three writers, `ofDb`.
- `Amcc/Gen/Schema.lean`: imports, `generated .Opt`, `emitField .Opt`, `genSchema`.
- `Amcc/Gen/Statements.lean`: section `t6c` (`msgsOf`, `kafkasOf`, `msgsSection`, `kafkaSection`) and its hooks in `emit`.
- `Amcc/Core.lean`: imports.
- `scripts/Statements.lean`: `t6cSpecs`.
- `docs/API.md`: section; `docs/DIVERGENCE.md`: §4.33; `docs/port/catalog.tsv`: 11 rows.

`Gen/Fuzz.lean` was not touched; the fuzzer already handled the new signatures.

## What remains

- Kafka strings, byte arrays and arrays, and the flexible encoding (varints, tagged fields).
- `Opt.ReadStrptrMaybe` for a record with its own length field.
- `typefld` dispatch (`Msgs_Print`, `Msgs_ReadStrptrMaybe`).
- A `Varlen` tail with a `dmmeta.lenfld` (card `varlen-elem`).
- FAST, if ever needed.
- Separately: a `cfmt` ctype with no string field emits an unused `_u` in `C_Print`, which `-Werror` rejects. This is an existing `Templates/Ssim` issue. The test schema works around it with a `Smallstr` in `Body`.
