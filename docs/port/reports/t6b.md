# Report: card `t6b` — a ssim line into a new row; string fields compared

Branch `port/t6b` from `main` `72053ef`. 2026-11-07. Not merged.

## Rows

| rows | decision |
|---|---|
| `Global.InsertStrptrMaybe` | proved: `<Root>_InsertStrptrMaybe` (`SsimLoad.dispatch_hit`, `dispatch_miss`) over `E_InsertStrptrMaybe` (`SsimLoad.insertStrptr_kept`, `_unread`, `_refused`, `_noMem`) |
| `Pool.InsertMaybe` | proved: `E_InsertMaybe(rhs)`, scalar fields (`SsimLoad.insertMaybe_kept`, `_refused`, `_noMem`) |
| `Io.LoadStatic` | excluded: static tuples are compiled-in strings (CSubset has no string constants); a client passes each line to the dispatch |
| `Pool.UpdateMaybe` | excluded: needs `dmmeta.finput update:Y` (not read), and `amc` takes the row out of its other indexes without putting it back |
| `Cmp.Cmp`, `Cmp.Lt` | proved: `dmmeta.fcmp` on an `rpascal` `Smallstr`, `C_f_Cmp`/`C_f_Lt` over the library `span_cmp` (`Fcmp.fcmp_spec`, `flt_spec`, `cmp_mspec`) |
| `Cmp.Nextchar` | excluded: private, with an in-out index (no address of a local in CSubset); its case fold is `span_cmp`'s loop body, proved with `Cmp`/`Lt`; `versionsort:Y` rejected |
| (no row) `ccmp` with string fields | proved: `CcmpS.cmp_spec`, `eq_spec`, `lt_spec`, `min_spec`, `max_spec` |
| (no row) `fconst-ssim` | not done; `t5a`'s rejection stays (below) |

Laws: `Fcmp.cmpW_le`, `cmpW_one`, `cmpW_two`, `cmpW_irrefl`, `cmpW_trans`,
`cmpW_total` (the string order, folded); `CcmpS.cmpK_le`, `cmpK_refl`,
`cmpK_swap`, `cmpK_trans` (with `At.typed`). Internal: `Fcmp.cmp_mbody`
(the loop, `cmpP_take_succ`, `cmpW_eq`), `SsimLoad.ex_head`, `ex_arms_miss`,
`CcmpS.ex_calls`, `ev_cmpE`, `ev_eqE`, `ev_ltE`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| ssim-load | `t6b (ssim-load): …` | `Gen/SsimLoad.lean`, `SsimLoadProof.lean`; `Schema.loadsOf`; the statement generator's `loadSection`; `scripts/ssim/t6b_load.ssim` |
| fcmp | `t6b (fcmp): dmmeta.fcmp, span_cmp …` | `AttrTag.fcmp`/`AttrData.fcmp` and its reader; `Gen/Fcmp.lean`, `FcmpProof.lean`; `fcmpFields`, `fcmpFuns`; `fcmpSection`; `scripts/ssim/t6b_fcmp.ssim` |
| fcmp, ctype | `t6b (fcmp, ccmp with strings): …` | `Gen/CcmpS.lean`, `CcmpSProof.lean`; `ccmpSOf`/`ccmpSs`; `ccmps` leaves string ctypes to them; the test schema's `Key` |
| docs | `t6b (docs): …` | card, this report, API, DIVERGENCE §4.32, catalog (7 rows), `scripts/Statements.lean` |

## Decisions

1. **Read in place.** `E_InsertStrptrMaybe` reads into the row `Alloc`
   gives (no value and copy, as `amc` does through `InputMaybe`), so the
   path is `Alloc`, `ReadStrptrMaybe`, `XrefMaybe`, `Delete` on refusal:
   `cascdel`'s `GetOrCreate` shape, returning `NULL` where that traps.
2. **Composites by hypotheses.** Every load theorem takes its callees'
   `callAt` results as hypotheses; the client discharges them with
   `Tpool.alloc_ok`, `readStrptr_spec`, `xrefMaybe_spec`, `delete_spec`
   from the memory it holds. `XrefRes` folds "no `XrefMaybe`" (a table
   without an index keeps every line it reads) into one hypothesis.
3. **The dispatch reads the first word** with `ssim_skip_ws`/`ssim_find_ws`
   (as `readStrptrDef` does) and tests each tag with `isBytes`;
   `dispatch_hit` names the table by its place, `pre ++ l :: post`, with the
   tags of `pre` differing from the word (`decide` per schema: the tags are
   the ctype names).
4. **`InsertMaybe` only in a schema with a `cfmt`**, for a ctype whose
   fields are all scalar `Val`s: gating it there leaves every checked-in
   schema's program as it was. (A `cfmt` ctype with no string field does not
   compile under `-Werror`: `C_Print`'s `_u` is unused. Found here, not
   fixed; `t6b_load.ssim`'s scalar `Lvl` has no `cfmt` for that reason.)
5. **One library comparison.** `span_cmp(a, b, ci)` is proved once on one
   memory (`cmp_mbody`, as `SpanLibMem.eq_mbody`); it is emitted only in a
   program that compares strings, after the other functions, so no other
   program changes.
6. **A `ccmp` ctype with strings** runs `span_cmp` per string field into
   `_s_<f>`, then `t5c`'s one-expression shape; the model is `cmpK` over
   keys `K`. `Eq` is `Cmp == 1`. `t5c`'s `Cc`, its functions and theorems
   are untouched: `ccmps` passes string ctypes to `ccmpSs`.

## Strengthenings and changed internal definitions

- None of an existing theorem. `Schema.ccmps` filters out the ctypes with a
  string field (they used to be rejected); `Fcmp.setv`/`u8l` are public.

## Divergences

`docs/DIVERGENCE.md` §4.32.

## Gates (local, final tree)

| gate | result |
|---|---|
| `lake build` | pass, 309 jobs |
| `scripts/schema-proofs.sh t6b_fcmp t6b_load t5c ssim_read` | all OK, standard axioms, 0 not covered: `t6b_fcmp` 179 theorems / 48 functions; `t6b_load` 277 / 81; `t5c` 224 / 86 (unchanged); `ssim_read` 272 / 77 (it gains the load functions; 230 / 66 before) |
| `scripts/fuzz.sh t6b_load.ssim 2000 1` | OK: 3090 operations; 74/79 functions called (never: the three `ssim_put_*`, `Db_ind_sym_FindX`, `Sym_Print`) |
| `scripts/fuzz.sh t6b_fcmp.ssim 2000 1` | OK: 2646 operations; 48/48 functions called |

`ssim-read-fuzz.sh` not run: the ssim reader is unchanged. Not run (the
batch's): `--random`, `statements.sh`, `FAULT`.

## Shared files touched (each a tagged append, `t6b`)

- `Amcc/Gen/Schema.lean`: imports; `ccmpHasStr`, the filter in `ccmps`;
  sections `loadsOf`, `fcmpFields`, `fcmpFuns`, `ccmpSOf`, `ccmpSs`; three
  lines in `genSchema`.
- `Amcc/Gen/Statements.lean`: `loadLds`, `loadFns`, `loadSection`,
  `fcmpSection`; in `emit`: `lroot`, `lds`, `fks`, `kss`, their terms in
  `funText`, declarations, `lcov`/`kfcov`, `specOf`, two modules.
- `Amcc/Dmmeta.lean`: `AttrTag.fcmp`, `AttrData.fcmp`, their `name`/`tag`/
  `fits`/`checkAttrData`/`checkRecord` arms.
- `Amcc/Ssim/Schema.lean`: the `dmmeta.fcmp` head.
- `Amcc/Core.lean` (six imports), `scripts/Statements.lean` (`t6bSpecs`),
  `docs/API.md`, `docs/DIVERGENCE.md` §4.32, `docs/port/catalog.tsv`.
- New: `Amcc/Gen/SsimLoad.lean`, `SsimLoadProof.lean`, `Fcmp.lean`,
  `FcmpProof.lean`, `CcmpS.lean`, `CcmpSProof.lean`,
  `scripts/ssim/t6b_load.ssim`, `t6b_fcmp.ssim`, the card, this report.

## Not done: `fconst-ssim`

An `Fconst` field in a `cfmt` ctype stays rejected. What it needs, as far
as this card got:

- A field kind for it (`Kind.named t cs`). The cheapest model keeps
  `printVal` and `printLine` as they are: the field's value is `.str` of
  what it prints (`Fconst.printM cs n`), and `readVal` maps a name to its
  value, else the number, then to that string. `read_print` then needs the
  names distinct (checked) and no name equal to a decimal numeral (a new
  check, e.g. no name starting with a digit, in a `cfmt` ctype).
- The reader is `Fconst`'s `ReadStrptrMaybe`, which calls
  `SetStrptrMaybe`; `SsimProof.readField_spec` allows no per-field callee
  but `rpascal`'s `SetStrptr`. Either the arms are inlined into the ssim
  reader (and `Fconst` omits its own for such a field), or
  `Readers`/`Printers` gain a hypothesis for the named fields, which
  changes those theorems' hypotheses. Inlining is the one that keeps every
  statement; it needs `FconstProof.valArms_ex`/`nameArms_ex` moved below
  `SsimProof`/`SsimPrint` (they live in `FconstProof`, which imports
  `SsimPrint`).
- New cases in `read_print`, `printVal_read`, `printLine_len`,
  `readField_spec`, the reset, and `print_spec`. That is `ssim-arrays`'
  size of work; it did not fit after the two row groups above.

`ccmp` with strings: `Update*` and `Hash` for such a ctype are not
generated (a string is copied by a loop; `chash` rejected).
