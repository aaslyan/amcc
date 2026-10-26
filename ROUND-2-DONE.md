Round 2 checked and accepted, all six items. I rebuilt `aab0f8d` from a clean
clone on the server:
- `lake build` is clean; `statements.sh`: 2940 theorems on the standard
  axioms, 90 call specifications unchanged.
- `schema-proofs.sh` passes every test schema and my own random seeds 51–55
  and 61, none listing anything as not covered. round1 and wide list only
  Atree functions, as accepted in round 1.
- Two outside schemas pass too: a 25-xref schema (828 theorems, 345 of 345
  functions covered) and a client store schema with both Thash fields
  `open:Y` (220 theorems, 88 of 88 covered). For the second I checked
  `--module-prefix`, the `InsertMaybeReserved` instances, and the new-row
  emptiness facts, including the one quantified over the Inlary's elements.

Your decisions are accepted: `auxF`/`auxOwn` and the record-aware `ElemV` in
`frame_elems`; `SlotZero`/`SlotApart` decided per schema; the open table's
load bound of one half, so reserved means `2(|rs| + 1) ≤ slots_n`; the test
schema changes.

On "what I'd change": leave both. Performance work is deferred until the
client's integration has landed, so the open table's Remove stays as it is.
A whole nested-struct write through `wrP_row` isn't needed yet.

Please add the tags: `round-1` on `5848a2f` and `round-2` on `aab0f8d`.
There is no round 3 yet. Stop after the tags.
