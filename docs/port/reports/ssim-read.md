# Report: ssim-read (a row as one ssim line)

Card: `docs/port/cards/ssim-read.md`. Branch `port/ssim-read` (from `main`
`7b99cb0`). 2026-11-01. Reading reference data (symbols, users, auction
parameters) from ssim lines at exchange start, and printing rows back.

## Outcome

| catalog row | status |
|---|---|
| `Smallstr.ReadStrptrMaybe`, `Smallstr.Print` | proved (as fields of the line reader and printer) |
| `Ctype.ReadStrptrMaybe` (new row), `Ctype.ReadFieldMaybe`, `Ctype.Print` | proved, for `cfmt` ctypes (`printfmt:Tuple`) |
| `SsimLib.ssim_skip_ws`, `ssim_find_ws`, `ssim_find_unsafe`, `ssim_put_u64`, `ssim_put_i64`, `ssim_put_str` (new rows) | proved |

Every generated function and every library function a `cfmt` schema prints
has a call specification; the schema's coverage list shows none "not
covered" (`ssim_read.ssim`). No `sorry`, `admit`, `native_decide` or axiom.

## What is proved

- **The model and the requirement** (`Gen/SsimModel.lean`, `Gen/SsimReq.lean`).
  `readLine`/`printLine` compute what the C computes; the properties are
  stated without the scans: the round trip `read_print` (a valid row, printed,
  reads back as itself from any prior row); what a field accepts, in
  `Nat`/`Int` (`readVal_num`: one or more digits, value `< 2^w`;
  `readVal_i64`: `[-2^63, 2^63)`; `readVal_str`: `≤ N` quote-safe bytes;
  `readVal_bool`); the line as its tokens (`tokens`, defined byte by byte;
  `readLine_eq`); rejection with the state it leaves (`read_reject`:
  defaults plus the attributes before the bad one, causes in `attrOf_none`;
  `read_badtag`: row untouched); field-order independence (`read_perm`);
  defaults (`read_missing`); the printer's refusal (`print_none_iff`) and
  bound (`printLine_len`).
- **The C, on memory** (`Gen/SsimProof.lean`, `Gen/SsimPrint.lean`):
  `readStrptr_spec` (the line reader computes `readLine`, writes only the
  readable fields), `readFieldMaybe_spec`, `readField_spec` (all kinds),
  `print_spec`/`print_spec'` (writes `printLine` from 0 into the caller's
  array, returns its length or 0); library: `SpanLibMem.*_mspec` (span-lib's
  specifications on memory), `SsimLibProof.*_mspec`, `SsimPrint.put*_spec`.
- **Per schema** (`Gen/Statements.lean`): for each `cfmt` ctype a `Spec`
  module with the lookups, `Readers`/`Printers`, `Distinct`, `FmtOk`,
  `maxLine ≤ 1024` (all by `rfl`/`decide`) and every theorem instantiated.

## Design decisions

1. **Opt-in by `amc`'s own record**, `dmmeta.cfmt cfmt:C.String
   printfmt:Tuple read:Y print:Y`; other forms rejected.
2. **Printing writes into the caller's `uint8_t (*out)[1024]`** (no writable
   spans): a pointer to an array is a CSubset parameter, the bytes go through
   `(*out)[_p]`, the client owns the array (global, field, heap) and reads it
   back as `amcc_span_of(*out, 0, n)`. One size for every ctype so the
   writers are fixed library functions; the generator rejects a `cfmt` whose
   longest line can exceed it. The return is the length, `0` for a refused row.
3. **Fixed library + thin generated code.** Loops live in the library (scans,
   digit printer, byte copy) and in one generated loop (tokens), proved once
   generically; field names are compared by one unrolled expression
   (`isBytes`, no string constants in CSubset).
4. **Memory-level specifications.** The view requires the line's array to be
   part of the database; a line comes from anywhere, so the specs are on
   memory. `Gen/MemStep.lean` is `VExR` for one memory (`MR`, `mstep`), and
   span-lib's proofs ported to it mechanically (`Gen/SpanLibMem.lean`).
5. **Reset first** (amc's loaders read into a fresh row), **strict numbers**,
   **unquoted subset**, `bool` as `Y N 1 0`: see the divergences.
6. **`i64` is a builtin** stored as `u64`, rejected as a sort key.

## Divergences (`docs/DIVERGENCE.md` §3.10)

Strict numbers (no whitespace, `+`, hex, junk, saturation, empty-as-0);
strings only in the unquoted subset plus `""`/`''`, the printer refusing what
`amc` would quote; `bool` reads `Y N 1 0`; the row reset before reading;
tokens split on whitespace only (no `#` comments, brackets); the tag is the
ctype name; printing into a 1024-byte array; `i64` builtin.

## Tests and gates

All local (the worktree's warm `.lake`; not on the build server).

| gate | result |
|---|---|
| `lake build` (full) | pass, 239 jobs |
| `schema-proofs.sh --random 1 2 3` | pass: library 537, many 97, pool 7, round1 308 (23 not covered, as before), shop 212, smallstr_ops 103, **ssim_read 230 theorems, 66/66 functions covered**, wide 443 (44, as before), rnd1–3 136/109/263; standard axioms; `smallstr`, `upptr` not accepted (no root), as before |
| `fuzz.sh ssim_read.ssim 4000 1 2 3` | pass: 7712 / 7749 / 7805 operations, 74/77 functions called (the three `ssim_put_*` are only called through `C_Print`) |
| `ssim-read-fuzz.sh 2000 1 2 3` | pass: 8496 / 8502 / 8502 answers agree, C (with and without `-DAMCC_SPAN_CHECK`) against the semantics; 4000 answers per seed agree with the model (`readLine`/`printLine`) |
| `statements.sh --update` | pass, 9.6 min: 5476 theorems checked, 0 non-standard axioms; `docs/STATEMENTS.txt` gains 544 lines, none removed or changed |

Planted bug: `scripts/ssim-read-fuzz.sh` prints a second ctype `Bad` whose
`u32` reader lacks the width check (`badLot`) and requires the model oracle
to disagree with it on every seed. Caught on every seed: 12 / 11 / 19 disagreements (a value
past `2^32 - 1` read as true, the field truncated). The same bug planted in the
emitter (`Templates/Ssim.lean`, the `u32` limit set to `none`) fails
`lake build Amcc.Gen.SsimProof` (`readField_spec` no longer holds); reverted.

## Commits

`03e748f` S0 card; S1 library, emitter, `dmmeta.cfmt`, `i64`, test schema;
S2 model and harness; S3/S4 requirement properties; `MemStep`/`SpanLibMem`;
scans; field readers; dispatch; line reader; `wrM`/`ssim_put_u64`; `put_i64`;
`put_str`; `putBytes`; `printField`; fields and refusal; `C_Print`; the
bound; S5 statements registration; S6 docs (this commit). `git log
7b99cb0..port/ssim-read` lists them.

## What remains

- Quoted values with escapes (reading and printing), `amc`'s other `bool`
  spellings, `#` comments: a follow-up card if a reference file needs them.
- `dmmeta.cfmt` forms other than `printfmt:Tuple` (`Sep`, `Raw`, `Bitset`),
  `ReadTupleMaybe`; `Varlen`/`Tary`/`Inlary` printing.
- A view rule for string fields (`smallstr-view`) would let a client use these
  calls through `vcall_*`.
- `randschema.py` does not draw `cfmt` records yet.
