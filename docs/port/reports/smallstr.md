# Report: smallstr (pilot 3)

Card: `docs/port/cards/smallstr.md`. Branch `port/smallstr`. 2026-10-31.

## Outcome

| catalog row | status |
|---|---|
| `Smallstr.Init`, `.N`, `.Max`, `.Add` (`rpascal`) | proved |
| `Smallstr.Getary`, `.AddStrptr`, `.SetStrptr`, `.AssignStrptr`, `.CtorStrptr`, `.ReadStrptrMaybe`, `.Print` | todo, card `smallstr-strptr` (byte spans) |

New module `Amcc/Gen/SmallstrProof.lean` (namespace `Amcc.Gen.Smallstr`):
`Rep`, `Foot`, `addM`; call specifications `init_spec`, `init_rep`,
`init_writes`, `n_spec`, `max_spec`, `add_room`, `add_full`, `add_spec`;
laws `n_init`, `n_add`, `n_le_max`; requirement properties `add_full` (a
full string is unchanged) and `add_keeps_prefix` (the bytes before the count
are never altered). Helpers: `x_set_fidx` (a write through `row->f[i]` into
an inline array is a write of the whole field), `setPath_snoc`,
`readMem_elemP`, `ev_cast`, `add_exec` (the exact memory `Add` leaves).

Registered in `Gen/Statements.lean` (`smallstrLen`, `smallstrOps`,
`smallstrSection`, arms in `proved`, `sectionOf`, `emitTerm`, and the import
in the field's spec file): every schema states twelve theorems per `rpascal`
field. `emitTerm` had no `Smallstr` arm, so before this card the schema's
`program` term silently lacked the four functions (its C had them) and they
were listed "not covered"; `smallstr_ops` now covers 20/20.

Statement notes (card §5.7): `Add`, `n_add`, `n_le_max` take `N < 256`, the
checker's ceiling, discharged per field by `decide`. No strengthening of any
existing theorem. Checked-in schemas' generated files are unchanged (none has
a `Smallstr` field).

## Gates

| stage | gate | result | wall time |
|---|---|---|---|
| S3 | statements, `lake build Amcc.Gen.SmallstrProof` with `sorry` | pass | 5 s |
| S4 | the proofs, no `sorry` | pass after about 12 module builds | ~1 h |
| S5 | full `lake build` | pass (217 jobs) | 62 s |
| S5 | `schema-proofs.sh --random 1 2 3 4 5` | pass: 7 checked-in/test schemas and 5 random; `smallstr_ops` 55 theorems, 20/20 covered | 2 min 16 s |
| S5 | `fuzz.sh smallstr_ops 4000 1 2 3` | pass, 20/20 functions called per seed | 26 s |
| S5 | `statements.sh --update` | 5038 theorems, standard axioms; the twelve `Smallstr` statements added to `docs/STATEMENTS.txt`, no existing one changed | 17.5 min and 12.3 min (two runs) |

`randschema.py` now draws `rpascal` and `rightpad` strings on row ctypes
(card §6), from a second random stream so every seed's other fields are as
before; seeds 1, 3, 5 have an `rpascal` field.

## What the pilot teaches the process

1. **A per-field template outside `FieldCtx.fnP` needs its own frame.** The
   Smallstr functions take `row` and use `amc`'s names, not `parent` and
   `fn`; `frame_fnP` does not apply. The frames were `rfl`, so this cost
   nothing, but the guide's "search Calls.lean first" should say which
   helpers assume `fnP`.
2. **Lookups must use the names the theorem uses.** Stating the generated
   lookup as `(names owner fld).init` rather than `ctx.fn "Init"` keeps the
   instantiation syntactic; two different string expressions for the same
   name would need the elaborator to compute strings.
3. **Check the program term, not just the C.** The S1–S2 gate (C compiles,
   fuzz agrees) passed while `program` in the schema's Lean file lacked the
   functions. S1 should also run `amcc --ssim` and grep the `.lean` for
   "not covered" / the program term (or build the `Check` module).
4. **Writes into inline arrays had no helper.** `x_set_idx` covers heap
   blocks only; `x_set_fidx` (field array of a row at any path) now exists in
   `SmallstrProof.lean` and belongs in `Logic/Path.lean` when a second user
   appears.
5. **`scripts/Statements.lean` must be told about a new reftype.** Its
   fingerprint list is per reftype; the first run passed and recorded
   nothing new. A card adding a proof module should add its spec names
   there (S5 checklist). The runs took 12–18 min here, not 5.
6. **The view is the real gap for value-like constructs.** The database view
   models scalar fields only; a string there is a new kind of field value,
   not a rule. §5.3 is deferred to card `smallstr-view`.

## Deferred

- §5.3 view rule (card `smallstr-view`).
- `docs/CONFORMANCE.md` still counts `Smallstr` as rejected; it is generated
  by `scripts/conformance/run.sh` against the corpus, not edited here.
- Operations on padded strings (DIVERGENCE §3.7), strptr functions.
