# Report: thash-nonunique (the chained `Thash` with `unique:N`)

Card: `docs/port/cards/thash-nonunique.md`. Branch `port/thash-nonunique`.
2026-11-05. The call specifications of every function for `unique:N` are
proved, for scalar and string keys; the card's xref and view parts (§5.2–5.4)
move to one follow-up card with the string key's, since both need an
`IxSpec` for `ThashC.G`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S1, S2 | first | the checker accepts `unique:N` (`open:Y` with it refused); `Thash.insertMaybeNuG`: no duplicate search and none of its locals; `scripts/ssim/nonunique.ssim`; fuzz |
| S4 | second | `G.uniq`, `find_spec_nu`, `insertMaybeNu_spec`, `insertMaybeNu_reserved`, the instances, `Empty.G.rep_zero`, the generator (`thashNuSection`) |
| S5, S6 | last | `randschema.py` draws `unique:N` a third of the time; `docs/API.md`; this report |

## Decisions

1. **Uniqueness is a flag of the general hash** (`G.uniq`), not a second
   copy of the proofs: `Rep`'s distinct-keys conjunct is `uniq = true → …`.
   `Remove` and `AbsReserve` carry it through unchanged; `G.find_spec` takes
   `uniq = true` (a default `rfl` argument, so its callers do not change);
   the scalar `Th` statements are unchanged (`Th.toG` has `uniq := true`).
2. **`Find` is stated as a relation** (`FindRel`): `NULL` exactly when no
   row has the key, else some row with it (card §9: the default). The
   unique statement follows from it with the distinct keys.
3. **`InsertMaybe` for `unique:N` is its own function and theorem**: the
   scan and its locals are not emitted (an unused local fails `-Werror`),
   so the C differs in shape from `unique:Y`'s, and the theorem is the
   unique one's proof without the search and its branch.
4. **The fuzzer needed no change**: it is differential — the semantics and
   the C walk the same chain in the same order, so even with duplicate keys
   `Find`'s answers agree exactly.

## Found

- A row-owned general hash (a string key or `unique:N` on a row) needs
  "zero is the empty set" for `G` (`Empty.G.rep_zero`); `thash-strkey`'s test
  schema had only root-owned string hashes, so it never came up.

## Not done (card `thash-g-ixspec`)

- `IxSpec` for `ThashC.G` (any key, either uniqueness), so `XrefMaybe` /
  `Unxref` over such a hash is covered; then `thashV` and the view rules
  and laws (§5.3–5.4) for both.
