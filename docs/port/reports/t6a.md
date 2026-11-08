# Report: t6a (`Alias`, `Delptr`, `Ctype.Init`, `Bitset.bitcurs`)

Card: `docs/port/cards/t6a.md`. Branch `port/t6a` (from `main` `72053ef`).
2026-11-07.

## Outcome

| catalog rows | status |
|---|---|
| `Alias.Get`, `Set`, `ReadStrptrMaybe` | proved |
| `Delptr.Access`, `Delete` | proved |
| `Ctype.Init` (and `Val.Init`, tier 3, which it writes) | proved: an explicit `<C>_Init(parent)` the client calls after `Alloc`; the reader now accepts a non-zero `dflt:` on a `u8`/`u32`/`u64`/`bool` `Val` |
| `Bitset.bitcurs` | proved, for the one-word bit set (`amc` emits it for that form too) |
| `Bitset.ExpandBits`, `AllocBit` | `todo`, follow-up card `bitset-tary`: emitted only for a `Tary`/counted `Inlary` of words, and AMCC generates no `Tary` of an integer (the `Tary` template is over rows) nor functions for an `Inlary` of scalars |

Theorems: `Alias.get_spec`, `set_spec`, `get_set`, `set_writes`,
`readStrptrMaybe_spec`; `Delptr.access_some`, `access_new`,
`access_refused`, `delete_none`, `delete_some`; `Init.init_spec`,
`init_reads`, `init_writes`, `reads`, `writes`; `Bitcurs.scanN_cases`,
`nextB_le`, `nextB_set`, `nextB_least`, `scan_loop`, `reset_spec`,
`next_spec`, `validQ_spec`, `access_spec`. Registered in
`scripts/Statements.lean`'s `t6aSpecs`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S1–S5 alias, delptr | `t6a (S1-S5 alias, delptr): …` | `dmmeta.falias` (tag, payload, `fits`, `checkRecord`, reader head), `Gen/Alias*.lean`, `Gen/Delptr*.lean`, `Schema` (`aliasOf`, `aliasReads`, `aliasReaders`, `delptrOf`, `generated`), statement sections, `scripts/ssim/t6a.ssim` |
| S1–S5 dflt | `t6a (S1-S5 dflt): …` | `Db.dflts` (reader, `assemble`, `fieldTupleD` printer), `Gen/Init*.lean`, `Schema.inits`, one spec module per ctype with an `Init` |
| S1–S6 bitcurs, docs | `t6a (S1-S6 bitcurs): …` | `Gen/Bitcurs*.lean`, the bit set's emission and statements, the fuzzer's walk of a scalar cursor, `scripts/Statements.lean`, API, DIVERGENCE §4.31, catalog, card, this report |

## Decisions

1. **`Init` is explicit.** Allocation still clears; `<C>_Init` writes only
   the non-zero defaults, so no allocation theorem moved. The defaults are a
   `Db` list (`dflts`), not a `Field` member: `Field`'s `Repr` is printed in
   the checked-in generated files, which a new member would have changed.
2. **The alias reader is a call.** Its specification is "whatever the
   source's reader does, one call deeper", so it needs nothing of the ssim
   proofs.
3. **`Delptr` traps when refused**, as `Tpool.Alloc`; its value is `T`'s
   zero, so a `Delptr`'s `dflt:` stays rejected.
4. **`bitcurs` reads before it writes**, so `reset_spec`/`next_spec` state
   the resulting memory exactly with no separation hypothesis between the
   cursor and the word.

## Divergences

`docs/DIVERGENCE.md` §4.31.

## Gates (local)

| gate | result |
|---|---|
| `lake build` | pass |
| `scripts/schema-proofs.sh scripts/ssim/t6a.ssim` | OK: 195 theorems, standard axioms; 71 functions covered, 0 not covered |
| `scripts/fuzz.sh scripts/ssim/t6a.ssim 2000 1` | OK: 3811 operations kept, 71/74 functions called (never: `ssim_put_u64`, `ssim_put_i64`, `ssim_put_str`, library functions) |

Not run, as asked: `--random`, the other schemas, `statements.sh`, `FAULT`.
`docs/STATEMENTS.txt` not edited.

## Shared files touched (each a tagged append, `t6a`)

- `Amcc/Dmmeta.lean`: `AttrTag.falias`, its name, `AttrData.falias`, `tag`,
  `needsAttr .Alias`, `fits`, `checkAttrData`, `checkRecord`; `Db.dflts`.
- `Amcc/Ssim/Schema.lean`: the `dmmeta.falias` head; `Raw.dflts`, the
  `dflt:` reading (replacing `tier3-last`'s blanket rejection with the
  narrower one), `assemble`, `fieldTupleD` used by `ofDb`.
- `Amcc/Gen/Schema.lean`: imports, `generated` (`Alias`, `Delptr`),
  `emitField` arms (and the bit set's `bitcurs`), `aliasOf`, `aliasReads`,
  `aliasReaders`, `delptrOf`, `inits`, `genSchema`'s function list.
- `Amcc/Gen/Statements.lean`: `proved`, `sectionOf`, `emitTerm`, decls and
  imports arms for `.Alias`, `.Delptr`; `bitcursOps`/`bitcursSection` on
  the `.Val` arm; the `Init` modules (`ins`, `icov`, `ispecs`).
- `Amcc/Gen/Fuzz.lean`: the C walk prints a scalar `Access` as a number.
- `Amcc/Core.lean` (imports), `scripts/Statements.lean` (`t6aSpecs`),
  `docs/API.md` (one section), `docs/DIVERGENCE.md` (§4.31),
  `docs/port/catalog.tsv` (10 rows).
- New: `Amcc/Gen/{Alias,AliasProof,Delptr,DelptrProof,Init,InitProof,Bitcurs,BitcursProof}.lean`,
  `scripts/ssim/t6a.ssim`, the card, this report.

`scripts/randschema.py` unchanged: a random schema's bit set now also gets
`bitcurs` (the `--random` batch checks it).

## Found on the way

- A `cfmt` ctype with no `Smallstr` field prints `uint32_t _u = 0u;` unused
  in `<C>_Print`, which fails `-Werror` (ssim-read's printer); the test
  schema gives `Opt` a string field to avoid it.

## Not done

- `bitset-tary`: a `Tary` of an integer, then the array forms of the
  `Bitset` functions, `ExpandBits`, `AllocBit`.
- The ssim reader starting an absent attribute at its default.
- Freeing a `Delptr`'s value with its owner.
