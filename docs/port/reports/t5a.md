# Report: card `t5a` — a full `Ptr` stops `XrefMaybe`; `Fconst`

Branch `port/t5a` from `main` `702db40`. Not merged.

## Rows

| rows | decision |
|---|---|
| `Fconst.GetEnum`, `SetEnum`, `ToCstr`, `Print`, `SetStrptr`, `SetStrptrMaybe`, `ReadStrptrMaybe` | proved (`Fconst.*_spec`) |
| (`ptr-xref-fix`) | no catalog row; `xrefMaybe_spec`'s promise now holds with a `Ptr` index |

None excluded.

Theorems: `Fconst.getEnum_spec`, `setEnum_spec`, `setStrptrMaybe_spec`,
`setStrptr_spec`, `readStrptrMaybe_spec`, `toCstr_spec`, `print_spec`
(with `valArms_ex`, `nameArms_ex`, `enc_eq`, `castv_enc`, `filt_eq`);
`IxSpec.get` (new field), `XrefProof.parArgs_eval_nil`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| ptr-xref-fix | `t5a (ptr-xref-fix): XrefMaybe checks a Ptr index with Get before any insert` | `XrefIx.fitCall?`, `uniqStmt` over it, `IxSpec.getChk`/`get`, `fitTriv`, `staticOkB`, `ex_uniqs`; `Xref.ptrIx` (`Fit`, `Ok`, `get`); the statement generator's `ptrIx` term |
| fconst | `t5a (fconst): …` | `Program.consts` (printer, parser, split); `Dmmeta.Fconst`, `checkFconsts`; the `dmmeta.fconst` reader; `Gen/Fconst.lean`, `Gen/FconstProof.lean`; `genSchema`; the statement generator's `Fconst` section; the fuzzer's line arguments; test schema; docs |

## Decisions

1. **The pre-check is the index's own fit check.** `uniqStmt` now reads
   `XrefIx.fitCall?`: `Find(key)` for a unique hash, `Get()` for a `Ptr`;
   `NULL` or the row itself says the row fits, as before. `IxSpec` gained
   `getChk : Bool := false` and `get` (with a default proof), so the other
   instances only changed `fitTriv` (it now also needs `getChk = false`).
   `staticOkB` checks `getChk` against the reftype. `xrefMaybe_spec`'s
   statement is unchanged; `Dup` now covers a full `Ptr` through its `Fit`.
2. **`Ptr.Fit`** is the view `[]` or `[q]` (the field `NULL` or the row);
   `Ok` is the separation alone. `Get` is emitted for every xref'd `Ptr`
   already, so no function was added.
3. **Constants in the header.** `Program.consts` (`ConstDef`: a name and a
   literal), printed `static const T name = v;` after the structs, parsed
   back (`Parse.constLit`, item kind 10). No semantics: the functions write
   values as literals. Not printed in the single-unit `Print.program`.
4. **Row pointer everywhere**, the root's address under the root, so
   `ReadStrptrMaybe` reuses the ssim reader's `numBody` (and its proof)
   unchanged.
5. **No string constants in CSubset**: `ToCstr` and `Print` write into the
   caller's line from `pos` (`SsimPrint.putBytes_ex`, `putU64_spec`), and
   return the position after; names are not empty, so `ToCstr` returning
   `pos` means "no name" (`amc`'s `NULL`).
6. **A `cfmt` ctype with constants is rejected**: `amc` reads and prints such
   a field by name in the ssim line, which would change `SsimProof`'s field
   model; and AMCC's field reader `C_f_ReadStrptrMaybe` is the name `amc`'s
   `Fconst.ReadStrptrMaybe` takes. Follow-up card `fconst-ssim`.
7. `checkFconsts` runs in `genSchema`, not inside `Dmmeta.check`, whose shape
   `Templates/LayoutWf.lean` destructures.
8. The fuzzer: `Arg.bytes` (`&h.f`, a row's byte array as a line), name spans
   drawn near a line's start, and `strptrOracle` skips the three-argument
   `Fconst.SetStrptr`. `put_span` in the driver is marked unused.

## Strengthenings and changed internal lemmas

- `XrefProof.xrefMaybe_names`: the `_f<k>` local for `fitCall?.isSome`
  (weaker hypothesis than `uniq.isSome`).
- `XrefProof.uniq_nil`: hypothesis `fitCall? = none` (was `uniq = none`; the
  old statement is false for a `Ptr`); unused.
- `IxSpec.fitTriv`: one more hypothesis (`getChk = false`); a field of a
  structure, not a theorem.
- `Xref.ptrIx`: `Ok` weaker (separation only), an extra lookup argument.
- No call specification's statement changed.

## Divergences

`docs/DIVERGENCE.md` §4.28 (the `Ptr` check, which supersedes §4.24's
sentence on a full `Ptr`; `Fconst`).

## Gates (local, 2026-11-07, final tree)

| gate | result |
|---|---|
| `lake build` | pass |
| `scripts/schema-proofs.sh` `t5a_fconst`, `tier3_small`, `round1`, `wide` | all OK, standard axioms, 0 not covered: `t5a_fconst` 85 theorems / 32 functions; `tier3_small` 126 / 38; `round1` 639 / 265; `wide` 947 / 388; checked-in generated files unchanged |
| `scripts/fuzz.sh scripts/ssim/tier3_small.ssim 2000 1` (after the `Ptr` fix) | OK, 35/35 functions called |
| `scripts/fuzz.sh scripts/ssim/t5a_fconst.ssim 2000 1` | OK, 43/43 functions called |
| `amcc --parse-back` on `t5a_fconst` | the files parse back to the program |

Not run here (the batch's): `--random`, `statements.sh`, `FAULT`.
`docs/STATEMENTS.txt` not edited; `scripts/Statements.lean` lists the seven
new call specifications (`t5aSpecs`).

## Shared files touched (each a small, tagged append, `t5a`)

- `Amcc/Gen/XrefProof.lean`: `IxSpec.getChk`/`get`, `fitTriv`, `staticOkB`
  and `staticOk_facts` (one conjunct), `uniqStmt`, `uniq_nil`,
  `xrefMaybe_names`, `ex_uniqs`, `parArgs_eval_nil`, a docstring.
- `Amcc/Gen/Schema.lean`: `XrefIx.fitCall?`, `xrefMaybeDef`'s check and
  local; `fconstFields`, `genSchema` (check, functions, constants, library).
- `Amcc/Gen/Statements.lean`: the `ptrIx` term; section `t5a` (`fcTag`,
  `fconstFns`, `fconstSection`) and its hooks in `emit`.
- `Amcc/Dmmeta.lean`: `Fconst`, `Db.fconsts`, `fconstsOf`, `checkFconsts`.
- `Amcc/Ssim/Schema.lean`: the `dmmeta.fconst` head (read, write).
- `Amcc/Gen/Fuzz.lean`: `Arg.bytes`, `drawBytes`, `lineLen?`,
  `Info.fspans`, `bytesHelper`, the `strptrOracle` guard, `put_span`.
- `Amcc/CSubset/Syntax.lean` (`ConstDef`, `Program.consts`),
  `Amcc/Codegen/Print.lean`, `Parse.lean`, `Split.lean`.
- `Amcc/Gen/XrefIx.lean`, `XrefBheap.lean` (`fitTriv`), `PtrIx.lean`
  (docstring), `Amcc/Core.lean` (imports).
- `scripts/Statements.lean` (`t5aSpecs`), `docs/API.md` (`Fconst`),
  `docs/DIVERGENCE.md` §4.28, `docs/port/catalog.tsv`.
