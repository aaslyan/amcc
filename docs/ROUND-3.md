# Round 3: how the database view is built

*Implementation design for `ROUND-3-STATEMENTS.md` (the statements, accepted
by the user on 2026-10-27, "as drafted"). `docs/GOALS.md` stays canonical.*

## Why

A client today composes per-container call specifications on `Mem` and proves
every frame itself. The exchange's `spec/Store/A` does that for one schema in
about 17,500 lines, of which about 8,000 are container facts restated (its
`Coupling`, `Keep`, `Paths`, `Reads`, `Init*`, `Queue`, `Side`, `Index`,
`Heap*`, `StopIx`, `Stops`, `Order*`, `Level*`). Those belong here, proved once
for every accepted schema. After round 3 a client never mentions `Mem`.

## Decisions

1. **One generic `State`, not a generated structure per schema.** The theorems
   are proved once over every schema, so they need one type. Each schema's
   Lean file adds typed accessors (`S.Order.qty s r : UInt64`) as definitions
   over it, so a client reads names, not strings.
2. **Every index is an `IxSpec`.** `Llist`, `Rbtree`, `Thash` (chained and
   open) and `Bheap` already have one (`Gen/XrefIx.lean`, `XrefBheap`,
   `XrefOhash`), all with view `List Path`. The view layer is built on these
   and on nothing reftype-specific, so a new index reftype joins by giving its
   `IxSpec`. An `Rbtree`'s spec takes the rows' keys; the view supplies them
   from the state's values.
3. **Ghosts are hidden by `Abs`.** The pools' free lists, the live lists'
   order and the hash and heap orders are existential in `Abs`; `State` is
   what a client may rely on.
4. **The frame law is by object and name**, ported from the exchange's
   `Store/A/Paths.lean` (`Obj`, `Clash`, `keep`) and generalized: objects are
   rows, the root global, elements of inline arrays (of rows or of the root),
   and elements of array blocks. Whole blocks are written only when new or
   when they hold records of an index's `auxF` names.
5. **Disjointness is decided per schema.** That two parts' names are distinct
   (an index's owner and row names, the value fields, the pools' names) is a
   finite check, `decide`d in the schema's file; the generic frame theorem
   takes it as a hypothesis.

## Modules (`Amcc/View/`)

| Module | What |
| --- | --- |
| `Obj` | objects, `Clash`, the frame law `keep` |
| `Sch` | the view of a schema: its tables (pools), value fields, indexes (`IxSpec` per field with its owner kind), Tarys; the decidable side conditions |
| `State` | `State`, `Wf` (members are live rows of the element's table; a row is in at most one owner's view of an index; views have no duplicates) |
| `Abs` | `Abs sch m s`: pools, values, every index's `Rep` at every owner, readiness of rows outside an index, the separation facts; its read set by part |
| `Frame` | an operation that writes one part's footprint keeps every other part: the one generic frame theorem |
| `Llist`, `Rbtree`, `Thash`, `Bheap`, `Tpool`, `Tary`, `Xref` | each generated function as a function on `State` (`ROUND-3-STATEMENTS.md` §3) |
| `Field` | field read and write (§4), `FieldFree` |
| `Triple` | the three rules (§5): seq, field write, call of a generated function |

## Order of work

1. `Obj`, `Sch`, `State`, `Abs`, `Frame`; then `Llist` (insert, remove,
   reads) with field access and the three rules.
2. The acceptance proof on the exchange's `store.ssim`: `qPush`
   (`st_q_push`) from §§2–5 alone, about 30 lines, no `Mem`.
3. `Rbtree`, `Thash`, `Bheap`, `Tpool`, `Xref`, `Tary`, `abs_init`; the
   schemas' files emit the view statements; `API.md`.
4. The exchange's `Store/A` rebuilt on it (in the exchange's repository).

## Status (2026-10-27)

Done, for every schema, standard axioms only:
- `Obj`, `Ix` (`VIx` for `Llist`, `Rbtree`, `Thash`, open `Thash`, `Bheap`),
  `Abs`, `Frame`, `Op` (`op_frame`, the one frame theorem), `Ins`
  (`ix_insert`, `ix_remove`), `Field` (`field_read`, `field_write`),
  `Check` (`namesOkB`, `fieldFreeB`), `Triple` (`VEx`, `VEval`; rules for
  insert, remove, field write, cond, skip, trap).
- Every schema's files include `<Stem>View.lean`: its `VSch`, `view_names`
  by `decide`, pools and indexes by name. `round1`, `wide`, `many` and the
  exchange's `store.ssim` (8 indexes: inline-owned trees, open hashes, the
  heap) pass.
- Acceptance shape: `View/Accept.lean` on `many`; the exchange's
  `st_q_push` body proved from the rules alone in about 15 lines (scratch;
  it goes into the exchange with the migration).

Decisions recorded:
- Two indexes may share owner names when their owners are never the same
  object (`ownApart`: different pools or different inline arrays).
- Inline array names are checked per row, not globally (`inlVRow`).
- A key field is written only through the keyed index's own rule (below);
  `field_write` covers fields no index reads.

Done since (2026-10-28), every schema, standard axioms only:
- Reads (`Read.lean`): list and tree first/next, tree and open-hash find,
  heap first; a call that changes nothing (`vex_read`).
- Pools (`Alloc.lean`, `Delete.lean`): take a row off the free list, or a new
  one from the allocator (or a refusal); give a row back (its `Unxref` on a
  row in no index: `Gen/UnxrefOff.lean`); the empty-pool test.
- Key writes (`WriteOk`, `vex_setW`): an index's key on a row outside it.
- Room: each index instance's capacity in the state; an insert with room
  returns; removes keep it; `AbsReserve` on the hashes; count and room reads.
- Arrays (`Ary.lean`): in the view, kept by every operation; find, read and
  write an element's field, reserve, append, length.
- The empty database (`abs_init`).
- Statement changes (strengthenings): `BheapC.Bh.remove_spec` states the
  heap's `max` is unchanged; `Tary.alloc_spec` states a grown block is new.

Scope recorded: the view covers pools whose rows are flat (fields, and
fields of inline elements) for deletion and clearability; a growing insert
(an index without room) is not on the view; `Atree` and non-unique `Thash`
have no `VIx`. Each is a later addition, not a restriction of the target.

For the exchange's helpers (2026-10-28):
- Pools expose their free lists (`State.free`); taking a row is the head
  (`pool_alloc`, `vex_alloc_head`), giving it back pushes it.
- `VEx V q c ss s loc Q T` runs in the client's program `q` (`ExtOf p q`,
  `Logic/ProgExt.lean`), names the trap codes it allows (`T`, `ExK`), and
  keeps the trace and the host (the view's program is host-free, `VSch.hf`).
  Added rules: `vex_ret`, `vex_svar`, `vex_blk`, and `vcall` (a client
  function proved on the view, as a call).
- More rules: `vex_insertR` (an insert that returns, the hashes'
  `InsertMaybe`), `vex_forN` (a loop by an invariant on the database),
  `vex_setSame` (a field written the value it holds: `wrP_self`), `ptr_set`
  and `ptr_get` (a `Ptr` field's generated functions), `inl_qfind` (an
  inline array's `qFind`), and the read-only blocks (`VExR`, `vcallR`:
  a helper that only looks up, memory unchanged).

Next: the exchange's `Store/A` rebuilt on the view (in its repository).
