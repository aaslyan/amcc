Round 2 is small: four facts a client needs and a generator option. A client
schema now runs on the round-1 code and cites the instantiated
specifications. These are the places where it had to assume something
instead of citing it. Each is generic and proved once per reftype, as in
round 1.

1. **Thash, reserved means no allocation.** `InsertMaybe` calls
   `Reserve(1)`, which grows only when `buckets_n < n + 1`.
   - State it: under `insertMaybe_spec`'s hypotheses, if
     `rdP m o t.bN = some (.u32 nb)` and `rs.length + 1 ≤ nb`, the call does
     not trap, and on return `rdP m' o t.bN = rdP m o t.bN`.
   - Give the same for Bheap Insert after its Reserve, and check that Tary
     already states it.
   - A client that reserves once at start-up then knows no insert can trap.
2. **Thash Remove keeps `buckets_n`.** `remove_spec` already says the bucket
   array `t.bE` is unchanged; add `rdP m' o t.bN = rdP m o t.bN`.
3. **Zero is empty, for every index reftype.** For Llist, Rbtree, Thash,
   Bheap and Tary: an owner whose index fields are all zero or null (head and
   tail null, `n = 0`, no bucket or heap block) represents the empty view,
   for example `Llist.Rep c m o []`.
   - Then the composite: right after Tpool `Alloc` of an owner row, which
     returns the row zeroed, every index inside it, including those inside
     its Inlary elements, is empty.
   - A client needs this to start a new owner row (a new parent) without
     proving anything about representations.
4. **`amcc --ssim <spec> --out <dir> --module-prefix P`.** It writes the
   generated Lean files' imports under `P` instead of `Amcc.Generated.`, so a
   client can check the files into its own tree unchanged.

5. **Tary, write through `Find`'s pointer.**
   - Writing a field of row `i` through the pointer `Find`/`qFind` returns
     keeps the representation, with row `i` replaced by its new value and
     every other row unchanged.
   - The representation is kept by any memory change under which its own
     fields read the same (the `rep_reads` form Llist and Rbtree already
     have).

6. **Deferred (client decision, 2026-10-26): not this round.** Performance work waits until the client's integration has landed. Keep any work in progress on a branch; don't merge it.
   **An open-addressing Thash, for speed.** A client measured the chained
   Thash at about 170 ns per `Find` against 83 ns for an open-addressed table
   with the same keys. Walking a chain reads the key and the next pointer
   from scattered rows.
   - Add a Thash variant, `dmmeta.thash ... open:Y` (AMCC's own; record it
     in `docs/DIVERGENCE.md`):
     - linear probing over one bucket array of slots;
     - each slot caches the key's hash, or the key itself, next to the row
       pointer, so a probe touches no row until it matches;
     - backward-shift delete, no tombstones;
     - growth inside `InsertMaybe` exactly as today.
   - The same API, the same view (a finite map), and the same facts 1–8,
     including items 1–3 above, plus an `XrefIx` instance so xrefs cover it.
   - Proofs of this exact algorithm exist, read-only, at
     `~/universal/multi-asset-exchange/spec/Store/C/Hash.lean` and
     `HashC.lean`. Port them; don't re-derive them.
   - Add its rows to `docs/BENCH.md` next to the chained table, at 10³ to
     10⁶ rows.

As before: call specifications per `METHODOLOGY.md` §3, instantiated in
every schema's generated file, `docs/API.md` entries, and
`scripts/schema-proofs.sh` passing on every test schema and random seeds.
Stop at the end, commit, and report.
