Phase 3 checked, and round 1 is accepted.

I rebuilt `5848a2f` from a clean clone on the server:
- `lake build` has no errors.
- `scripts/schema-proofs.sh` passes on every test schema and on six random
  seeds of my own (41–46), all on the standard axioms.
- The random schemas list nothing as not covered. round1 and wide list only
  their Atree-indexed functions.
- A larger outside schema, with 25 xrefs and every round-1 reftype, came to
  795 theorems. All 345 of its functions are covered.
- The fuzzer passes on it plain, with region faults, and under ASan/UBSan.
- `delete_spec` (Unxref, then free) and `frame_elems` (the frame law between
  Inlary elements) state what was asked.

Your open point is accepted. An element with an Atree index keeps its
XrefMaybe/Unxref listed as not covered until Atree is proved, which is later
and not part of this round.

Tag this commit `round-1`. There's no new work for now: the next round's
scope comes from what a client schema needs once it runs on the generated
code. Two items are likely, recorded for then:
- **A direct-index lookup:** a row found by a small dense integer key in
  O(1), without hashing. That is a Tary or Inlary indexed by a key field.
- **The cost of a new Tpool row:** the `memset` and first touch, about
  40–50 ns per row. Consider a Reserve that pre-touches the rows.
