# Report: thash-rest (`EmptyQ`, `FindX`, `FindRemove` of the chained `Thash`)

Card: `docs/port/cards/thash-rest.md`. Branch `port/thash-rest`. 2026-11-07.

## What was done

- Emitted for every chained hash (any key, either uniqueness):
  `Thash.emptyQDef`, `findXG kty`, `findRemoveG kty`.
- Proved over `ThashC.G` (`Amcc/Gen/ThashRest.lean`): `G.emptyQ_spec`,
  `G.findX_spec`, `G.findRemove_spec`, with `Th` wrappers for the scalar key.
  `FindX` and `FindRemove` use `find_spec_nu` and `remove_spec` as callee
  specifications: no new reasoning about the chains.
- The generator states the three for every chained `Thash` field (scalar,
  string, `unique:N` sections).
- Catalog: `EmptyQ`, `FindX`, `FindRemove` proved; `Init` excluded;
  `GetOrCreate`, `Cascdel`, `Uninit` to card `thash-pool`; `curs` to `cursors`.

## Found

- A function whose body names no owner field, under the root, has no
  `parent` local, and the frame lemma (`frame_fnPV`) needs one. The empty-table
  test (`n == 0`) at the top of `FindX` and `FindRemove` names it; it also
  answers an empty table at once, as `amc`'s bucket arithmetic does.
- The fuzzer ended each sequence at the first `FindX` of an absent key (a
  trap), cutting runs to a few hundred operations. Such a draw is now
  dropped (`Fuzz.run`), as `amc`'s exception path is; the trap is proved.

## Gate

- Full build: 256 jobs. `statements.sh`: 5,893 theorems, standard axioms;
  277 call specifications unchanged.
- `schema-proofs.sh`: every schema OK; `strkey` 66 functions covered (was
  57), `nonunique` 43 (was 34), `round1` 145, `wide` 200; random seeds 1 2 3
  4 5 7 8 OK.
- `smoke.sh` OK. `fuzz.sh strkey` and `nonunique` 4000 ×2: OK, every
  function called; `FAULT=7`: OK.
