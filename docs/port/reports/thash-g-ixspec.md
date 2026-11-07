# Report: thash-g-ixspec (the general `Thash` as an xref index and in the view)

Card: `docs/port/cards/thash-g-ixspec.md`. Branch `port/thash-g-ixspec`.
2026-11-07.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S4a | `ced51e1` | `Xref.thashGIx`, `Xref.thashNuIx`; `XrefIx.uniqStr`/`IxSpec.uniqStr` and `keyArg`; `ThashStr.keyArg_ka`; `DelOk` relaxed; the generator's IxSpec terms; xref over a string key accepted; `strkey.ssim` with xrefs; fuzz oracle fix |
| S4b | `73b9d09` | `View.thashNuV`, `View.thash_find_nu`, the `FindNU` laws; `hasIxSpec`/`vixTerm` for `unique:N` scalar hashes; `randschema.py` draws xrefs over string keys |
| S6 | last | docs, this report |

## Decisions

1. **Two IxSpecs, not one.** A unique and a `unique:N` hash emit different
   `InsertMaybe`s (`insertMaybeG` with the duplicate search,
   `insertMaybeNuG` without), so their specs take different lookups:
   `thashGIx` (any key, `uniq = true`) and `thashNuIx` (any key,
   `uniq = false`). `Th.thashIx` is unchanged.
2. **`Find`'s argument is an expression over `row`.** `IxSpec.find` used to
   read the key field (`rdP m q key`); it now evaluates `keyArg uniqStr key`
   in any frame whose `row` is `q` — the field, or a string key's span
   (`Thash.keySpan`). The scalar specs (`thashIx`, `ohashIx`) prove it by
   `ev_pq`, as before.
3. **`find` uses `find_spec_nu`.** Whether `q` fits needs only "`NULL`
   exactly when no row has the key" and "a row found is in the set", which
   holds without uniqueness; so `thashGIx` needs no `find?` reasoning.
4. **The view only for scalar `unique:N`.** A string key's readiness needs
   the key array readable, but a new row's zeros are written per byte (`Zw`
   holds `[.fld k, .idx i]`, not `[.fld k]`), so `VIx.readyZero` cannot be
   met from `rz`. Left to `smallstr-view`, with the view rule for string
   fields.

## Found

- **`DelOk` asked too much.** Its third conjunct required every row field
  with leaves below it (a `Smallstr` array) to be none of the indexes' read
  names. The proof (`delete_spec`, `hshape`) only needs the owned and written
  names; the read-only conjunct is dropped (a hypothesis weakened: the
  theorem is stronger).
- **The fuzzer put a freed row in a string hash** through `XrefMaybe`, which
  its oracle excluded only for `InsertMaybe`. With a later `Alloc` reusing the
  row, the oracle saw a row out of the hash that the chain still held.
  `keyWrite` now excludes `XrefMaybe` of a freed row too (outside `amc`'s
  contract as well). The C and the semantics agreed throughout.

## Gate

- Full build: 241 modules.
- `statements.sh`: 5,596 theorems, standard axioms; 206 call specifications
  unchanged.
- `schema-proofs.sh`: `strkey` 192 theorems, 57 functions covered, 0 not
  covered (was 53 covered: xrefs over all three hashes now); `nonunique` 88
  theorems, 34 covered, 0 not covered (was 32, the `Order` xref not
  covered). 
- `schema-proofs.sh --random 1 2 3 4 5 7 8 11 12`: every seed OK (seed 1, which draws an xref over a string key, was refused before).
- `smoke.sh`: OK.
- `fuzz.sh strkey 4000 1 2 3`: OK, 58/58 functions; with `FAULT=7`: OK.
  `nonunique 4000 1 2`: OK.

## Not done

- The view of a string-keyed hash (card `smallstr-view`).
- A per-schema model section for `unique:N` hashes (the laws are generic in
  `View/Laws.lean`; `<Stem>Model.lean` stamps none for them yet).
