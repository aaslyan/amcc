# Report: ptrary-rest (`Ptrary` under an xref, heap-like `Ptrary`)

Card: `docs/port/cards/ptrary-rest.md`. Branch `port/ptrary-rest` (from
`main` `a717655`). 2026-11-07.

## Outcome

| catalog row / construct | status |
|---|---|
| xref over a `unique:Y` `Ptrary` (`Xref.ptraryIx`; the element's `XrefMaybe`, `Unxref`, the pool's `Delete`) | proved |
| xref over a heap-like `Ptrary` (`Xref.ptraryHIx`) | proved |
| xref over a `unique:N` `Ptrary` | rejected (no flag on the row; no corpus field) |
| `First`, `Last`, `RemoveFirst`, `RemoveLast` (heap-like) | proved |
| heap-like `Insert`, `InsertMaybe`, `Remove`, `RemoveAll`, `Reserve`, readers | proved (`PtraryC.Ph`; the readers through `Pa` at `ph.pa`) |
| `Getary`, `Uninit` | excluded (span of bytes only; no destructors) |
| `curs`, `oncecurs` | todo (card `cursors`) |
| `Cascdel` | card `cascdel` (untouched) |

`RemoveLast` without `heaplike`: `amc` does not emit it (`tfunc_Ptrary_RemoveLast`
is under `if (ptrary.heaplike)`), so AMCC does not either.

Theorems: `Xref.ptraryIx`, `Xref.ptraryHIx` (defs: `IxSpec`s);
`PtraryC.Ph.reserve_spec`, `insert_spec`, `insert_in`, `insertMaybe_spec`,
`insertMaybe_in`, `remove_spec`, `remove_out`, `removeAll_spec`,
`first_spec`, `last_spec`, `removeEnd_spec`, `removeFirst_spec`,
`removeLast_spec`, `rep_zero`, `rep_frame`, and `hdel_last`, `mem_hdel`,
`hdel_eq`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0, S1–S5 `ptrary-xref` | `bdcaaa7` | card; `Xref.ptraryIx`; the flag renamed `<xf>_in`; `insertOp .Ptrary = Insert`; the checker's fit and `unique:N` refusal; `ixDepth`/`ixSpecTerm`; xrefs in `ptrary.ssim`; `randschema.py` draws `Ptrary` fields |
| S1–S5 `ptrary-heaplike` | `649419b` | `Gen/PtraryHeap.lean` (emitter), `PtraryH`, `PtraryHRem`, `PtraryHIns` (proofs), `Xref.ptraryHIx`; `heaplike:Y` accepted; the statement generator's heap-like section; `ptrary.ssim` with two heap-like arrays; random heap-like draws |
| S6 | this commit | API, DIVERGENCE §4.21, catalog, this report |

## Decisions

1. **The `unique:Y` flag is `<xf>_in`.** `IxSpec` and `Unxref` test the
   flag `c.xfN "in"` for every index; renaming the `Ptrary` flag (`amc`:
   `_in_ary`) keeps both unchanged. The `ptrary` call specifications name
   the flag through `Ptrary.inF`, so their statements are unchanged.
2. **`XrefMaybe` calls `Insert`**, as `amc`'s (`ctype.cpp`: `InsertMaybe` only
   for `Thash` and `Ptr`). `kIns = 1` (`Insert` calls `Reserve`).
3. **No `IxSpec` for `unique:N`.** The row has no flag, and `IxSpec`'s
   `memFlag`/`readyFlag` and `Unxref`'s test are about one. The 97 corpus
   fields under an xref are all `unique:Y`.
4. **Heap-like is its own handle `Ph`** with `Rep := Pa.Rep (unique:Y) ∧ idx
   facts`, so `Pa`'s theorems are untouched and its readers, `Reserve` and
   `RemoveAll` are reused. The row keeps a `bool` flag and a `u32 idx`
   (Bheap's layout), not `amc`'s `i32 idx = -1`.
5. **`RemoveFirst`/`RemoveLast` call `First`/`Last` then `Remove`** (one
   generic `removeEnd_spec`), as AMCC's `Bheap.RemoveFirst`.
6. **The heap-like view is the array order**, `del := hdel` (the last row
   into the hole), stated by slots in `remove_spec`.

## Divergences

`docs/DIVERGENCE.md` §4.21.

## Shared files touched (each a small append, tagged `ptrary-rest`)

- `Amcc/Dmmeta.lean`: `fits .xref .Ptrary`; the `unique:N` xref refusal;
  `ptraryHeap`; the `heaplike:Y` refusal lifted; `#guard`s (one updated: the
  `heaplike:Y` example now expects `[]`).
- `Amcc/Gen/Schema.lean`: import, `insertOp .Ptrary`, the heap-like `emitField` branch.
- `Amcc/Gen/XrefIx.lean`: import; sections `ptrary`, `ptraryH`.
- `Amcc/Gen/Statements.lean`: `ptraryHOps`, `isHeapPtrary`, `ptraryHSpecs`,
  `ptraryHSection`; arms in the ops, `emptyRep`, `sectionOf`, `emitTerm`,
  the decls (`ph_`), the spec module's import, `ixDepth`, `ixSpecTerm`.
- `Amcc/Gen/Fuzz.lean`: `RemoveLast` of a `via` index is driven through
  `Unxref` only.
- `scripts/Statements.lean`: `ptraryHSpecs`, one `isSpec` arm.
- `scripts/randschema.py`: a `Ptrary` stream (`seed * 104729 + 11`).
- `Amcc.lean`: `import Amcc.Gen.PtraryHIns`.
- `docs/API.md` (a `Ptrary` subsection; two lines of the `Ptrary` section
  updated), `docs/DIVERGENCE.md` (§4.21), `docs/port/catalog.tsv`.

## Gates (local, 2026-11-07, on the final tree)

| gate | result |
|---|---|
| `lake build` | pass (262 jobs) |
| `scripts/statements.sh` | 15 new call specifications (`PtraryC.Ph.*`), additions only (325 lines added to `docs/STATEMENTS.txt`, 0 removed or changed); 5972 theorems, standard axioms; 306 call specifications |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK; `ptrary`: 187 theorems, 72 functions covered, 0 not covered (was 109 / 40); random seeds 3, 4 draw a heap-like `Ptrary` under an xref, 5 a `unique:Y` one |
| `scripts/smoke.sh` | pass |
| `scripts/fuzz.sh scripts/ssim/ptrary.ssim 4000 1 2 3` | OK, about 6000 operations per seed, 64/64 functions called |
| same with `FAULT=7` | OK (each seed ends in an allowed trap) |

After the xref stage alone (`bdcaaa7`): the same gates passed; `ptrary`
116 theorems, 42 covered, 0 not covered; statements unchanged (291).
