# Report: tier3-small (the remaining tier-3 rows)

Card: `docs/port/cards/tier3-small.md`. Branch `port/tier3-small` (from
`main` `99912ff`). 2026-11-07.

## Outcome

| catalog rows | status |
|---|---|
| `Bitfld.Get`, `Bitfld.Set` | proved (new attribute table `dmmeta.bitfld`) |
| `Ptr.InsertMaybe`, `Ptr.Remove`, `Ptr.Cascdel` | proved (a `Ptr` under an xref is an index: `Xref.ptrIx`) |
| `Ptr.Init`, `Upptr.Init`, `Tpool.Init` | excluded (a new row is zero; `amc` rejects a `Ptr` `dflt`; AMCC keeps no `blocksize`) |
| `Tpool.AllocMem`, `FreeMem`, `ReserveMem` | excluded (`amc`'s pool internals; AMCC's `AllocMaybe`/`Delete`/`Reserve` do both steps and are proved) |
| `Val.N`, `Val.RowidFind` | excluded (`field.reflect` only, C++ `ImrowPtr`) |
| `Base.Castbase`, `Castdown`, `CopyIn`, `CopyOut` | excluded (`Dmmeta` has the `Base` reftype but nothing generates it; `amc`'s `Base` clones the base's fields with their records, a schema transform of its own; the casts are `reinterpret_cast`) |
| `Val.Init`, `Bitfld.Init` | todo, card `dflt` (`amc` writes `field.dflt`; AMCC reads no `dflt`, and honouring it changes every allocation's clearing) |

Theorems: `Bitfld.get_spec`, `set_spec`, `get_set`, `set_writes`,
`getN_setN`, `setN_getN`, `setN_lt`, `getN_setN_apart`;
`Ptr.insertMaybe_ok`, `insertMaybe_full`, `remove_hit`, `remove_miss`;
`Xref.ptrIx` (an `IxSpec`); `Cascdel.ptr_after`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `tier3-small (S0): card` | the card |
| S1, S2 bitfld | `… dmmeta.bitfld read and checked; Bitfld Get/Set emitted …` | `Dmmeta` (tag, payload, checker), `Ssim/Schema` head, `Gen/Bitfld.lean`, `scripts/ssim/tier3_small.ssim` |
| S3, S4 bitfld | `… Bitfld Get, Set proved …` | `Gen/BitfldProof.lean`; statement generator's `Bitfld` section |
| S1, S2 ptr | `… a Ptr under an xref emits InsertMaybe and Remove …` | `Ptr.emitX`, `insertOp .Ptr`, `Cascdel.ptrDef`; `XrefMaybe` keeps `_t` for a `Ptr` too |
| S3–S5 ptr | `… Ptr InsertMaybe, Remove proved …` | `Gen/PtrIx.lean`, `Xref.ptrIx`, `Cascdel.ptr_after`; statement generator; `randschema.py` |
| S5, S6 | last | statements, API, DIVERGENCE §4.24, catalog, this report |

S3 was folded into S4, as in the earlier cards.

## Decisions

1. **`Bitfld` without shifts.** CSubset has none; the run is `src / 2^off`
   masked, and `Set` is `(src & keep) | ((V)rhs & mask) * 2^off`, constants
   as literals. The model is on `Nat` (`getN`, `setN`); the laws are proved
   bit by bit (`Nat.testBit`), the evaluation by `toNat` for each of `u8`,
   `u32`, `u64`.
2. **A `Ptr` index keeps a flag**, `$xfname_in`, as every AMCC index does,
   so `Unxref` and `IxSpec` are unchanged.
3. **`Ptr.Ok` is the empty field.** `XrefMaybe` does not check the `Ptr`
   before writing (no `Find` to call), so its proof covers an empty `Ptr`;
   `InsertMaybe`'s own two theorems cover both answers. The alternative, a
   `Find`-shaped pre-check, would have needed a dummy key or a change to
   `xrefMaybeDef`'s proof.
4. **One existing internal lemma changed**: `XrefProof.xrefMaybe_names` (the
   `_t` local exists for a `Thash` **or a `Ptr`**: a weaker hypothesis, so a
   stronger statement) and `thash_of_ret` (a returning insert is a `Thash`
   or a `Ptr`). Neither is a call specification; `xrefMaybeDef` emits the
   same locals for every schema without a `Ptr` index.
5. **`Tpool.AllocMem`/`FreeMem` excluded** rather than exposed: they are the
   steps inside `AllocMaybe` and `Delete`, and alone they hand out an
   uncleared row or free a row still in its indexes.

## Divergences

`docs/DIVERGENCE.md` §4.24.

## Gates (local, 2026-11-07, on the final tree)

| gate | result |
|---|---|
| `lake build` | pass (280 jobs) |
| `scripts/statements.sh` | 6273 theorems, standard axioms, 0 bad; 356 call specifications; 13 new (156 lines added to `docs/STATEMENTS.txt`, none removed or changed) |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK; `tier3_small`: 126 theorems, 38 functions covered, 0 not covered; the checked-in schemas unchanged (no regeneration needed); rnd1–rnd5 OK (each draws bitfields or a `Ptr` index) |
| `scripts/smoke.sh` | pass |
| `scripts/fuzz.sh scripts/ssim/tier3_small.ssim 4000 1 2 3` | OK, 35/35 functions called |
| same with `FAULT=7` | OK, 33/35 (the two pools' `Alloc` not drawn under faults, as for every pool) |
| also `cascdel.ssim` (`4000 1`) | OK |

## Shared files touched (each a small, tagged append, `tier3-small`)

- `Amcc/Dmmeta.lean`: `AttrTag.bitfld`, `AttrData.bitfld`, `bitfld?`,
  `bitfldBits`, `needsAttr .Bitfld`, `fits` (`.bitfld`, `.xref .Ptr`,
  `.cascdel` for a `Ptr`), `checkAttrData`, `checkRecord` arm.
- `Amcc/Ssim/Schema.lean`: the `dmmeta.bitfld` head.
- `Amcc/Gen/Schema.lean`: import, `generated .Bitfld`, `bitfldOf`, the
  `Bitfld` and `Ptr` (under an xref) `emitField` arms, `insertOp .Ptr`,
  `cascdelDef .Ptr`, `xrefMaybeDef`'s `_t` condition.
- `Amcc/Gen/Seq.lean` (`Ptr`: `inF`, `insertMaybeDef`, `removeDef`, `emitX`),
  `Amcc/Gen/Cascdel.lean` (`ptrDef`), `Amcc/Gen/CascdelProof.lean`
  (`ptr_after`), `Amcc/Gen/XrefIx.lean` (section `ptr`),
  `Amcc/Gen/XrefProof.lean` (decision 4).
- `Amcc/Gen/Statements.lean`: `ptrIndexed`, the `Ptr`/`Bitfld` arms of
  `proved`, `sectionOf`, `emitTerm`, `ixDepth`, `ixSpecTerm`, `cascdelTerm`,
  `cascdelSection`, the decls (`bf_`), the spec modules' imports;
  `ptrIxSection`, `bitfldSection`.
- `Amcc/Core.lean` (an import), `scripts/Statements.lean`
  (`tier3SmallSpecs`), `scripts/randschema.py` (a seventh stream),
  `docs/API.md` (two subsections after `Ptr`), `docs/DIVERGENCE.md` (§4.24),
  `docs/port/catalog.tsv`, `docs/STATEMENTS.txt` (additions).
- New: `Amcc/Gen/Bitfld.lean`, `BitfldProof.lean`, `PtrIx.lean`,
  `scripts/ssim/tier3_small.ssim`.

## Not done

- Card `dflt` (`Val.Init`, `Bitfld.Init`): defaults other than zero.
- A card `base`: `Base` fields (cloning, `CopyIn`/`CopyOut`).
- A `Ptr` index in the view (`hasIxSpec` stays `false` for `Ptr`), and the
  emptiness of a row-owned `Ptr` in a new pool row (`emptyRep` has no case).
- `Bitfld` over a big-endian source (`fbigend`; AMCC has none).
