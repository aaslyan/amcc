# Exchange API: what the exchange may cite

One entry per container or layer this round moves or adds
(`docs/EXCHANGE-ROUND.md`). Each entry gives the operations, the facts the
exchange may cite (with their Lean names), and any fact still carried as a
named hypothesis. **A fact listed under "hypotheses" is not proved**: a
theorem that uses it takes it as an argument, and it is tested
differentially until it is proved.

Axiom audit: every theorem below depends on `propext`, `Classical.choice`
and `Quot.sound` only.

## Program logic (`Amcc.Logic`)

Moved from the exchange's `Store/C/Logic.lean` and `Frame.lean` (namespaces
`Amcc.Logic`, `Amcc.Logic.Frame`), with the generic part of its
`Footprint.lean` stated over any representation.

| Module | What | Cite |
| --- | --- | --- |
| `Amcc/Logic/Basic.lean` | symbolic execution: `rdB`/`wrB`/`rdG`/`wrG`, the `x_*` statement rules, `ev_*` expression rules, `forLoop_inv`/`forLoop_variant`, `callAt`, `x_call_*`, `execStmt_mono` | as in the exchange |
| `Amcc/Logic/Frame.lean` | the frame rule of the evaluator: a run on fewer blocks runs the same on more, the extra blocks untouched | `callAt_frame`, `callAt_split`, `restrict` |
| `Amcc/Logic/Fresh.lean` | the counter is above every block, kept by every run | `Mem.Fresh`, `callAt_fresh`, `Mem.Fresh.lt` |
| `Amcc/Logic/Footprint.lean` | `Rep α` (an encoding reading only its footprint), `CallSpec`; a call is local to its footprint | `callAt_footprint`, `CallSpec.footprint`, `CallSpec.outside`, `disjoint_call`, `disjoint_call_mem` |

**Changes from the exchange's text**, all forced by allocation:
- the frame relation (`StR`, `MR`) also equates the allocator and its
  history, and selects every identity at or above the counter (`fresh`);
- `callAt_split` takes `hfr` (the selected blocks include every identity not
  yet issued) and the allocator's agreement;
- the footprint theorems' frame conclusions speak of blocks **below the
  counter**, and the new footprint is inside the old one **or** at or above
  the old counter (blocks the call allocated). `disjoint_call` and
  `disjoint_call_mem` take `Mem.Fresh` of the shared memory, which turns
  "a block the other state holds" into "a block below the counter";
- a `Rep` may read globals (`agree` takes their equality).

Hypotheses: none.

## Allocation (`Stmt.alloc`, `Stmt.free`, `Amcc.Alloc`)

| Statement | C | Semantics (`Amcc/CSubset/Eval.lean`) |
| --- | --- | --- |
| `.alloc x T none` | `x = amcc_alloc(sizeof(T));` | the allocator grants: a fresh block (identity `next`) holding `T`'s zero value, `x` points at it; refuses: `x = NULL`. Either way the history records it |
| `.alloc x (E[k]) (some n)` | `x = amcc_alloc_n(n, sizeof(E));` | the same, an array of `n ≤ k` zeroed `E`s (`n > k` is `oob`) |
| `.free x T` | `amcc_free(x, sizeof(T));` | `x` points at a live block's root: the block is gone, its identity never reissued. `NULL` → `nullDeref`, freed → `useAfterFree`, interior or global → `badFree` |
| `.free x (E[k])` | `amcc_free_n(x);` | the same, for an array |

A program that allocates prints `#include "amcc_alloc.h"`; the client
supplies the header (`runtime/amcc_alloc.h` is a `calloc` one). A pointer to
an array type is always an array block, anything else a row
(well-formedness), so the runtime can send rows to pools by size and
arrays to the heap.

Facts:
- **any allocator**: a granted block is fresh (`Store.allocBlock`), a
  refusal is `NULL` and changes no block. Container laws hold for every
  allocator; `Mem.al` decides only when a refusal can happen.
- `Amcc.Alloc.ofValloc route init`: the allocator on the verified heap and
  pools (`Valloc.Contract`, cited). `refuse_pool`: a refused row had no spare
  row and the heap could not grow a chunk (`Pool.alloc_none`). `refuse_heap`:
  a refused array had no fit and the region source gave nothing or too
  little (`Heap.grow_none`).
- small-step: rules `allocSome`, `allocNone`, `free`; `execAt_sound` and
  `step_det` cover them.
- `execStmt_al`, `callFun_al`: every run keeps the allocator, and an
  `allocFree` program keeps its history.

Hypotheses: `refuse_pool` takes, of the replayed state, that the heap is well
formed and the pool linked to it. Both follow from Valloc's `wf_*` laws along
the history; that induction is not done yet.

## Composition (`Amcc.Lens`)

Footprints at (block, field) granularity, so one row can sit in several
containers.

| Cite | What |
| --- | --- |
| `Fp`, `Fp.fields S F`, `Fp.Disjoint` | a footprint: (block, field) pairs and whole blocks |
| `Writes W m m'` | from `m` to `m'` only `W` changed (blocks below the counter outside `W` keep shape and other fields) |
| `Reads R P` | `P` depends only on `R` |
| `frame_disjoint` | an op writing `W` keeps every `P` reading `R` when `W`, `R` are disjoint and `R`'s blocks are below the counter |
| `Writes.step`, `Writes.seq` | a step that keeps every old block outside `W`'s whole blocks; two operations in sequence (the second's footprint counts on old blocks only) |
| `Owns W m m'` | `W`'s whole blocks have no fields before and after (an index table, or freed) |
| `frame_fields` | `frame_disjoint` by field names: only (block, field) pairs must differ, given `Owns` and that `R`'s whole blocks are not records |

Two containers commute when their fields differ (queue vs stop list on one
row), and two instances of one container when their blocks differ (the
queues of two levels).

Hypotheses: none.

## `IList` (`Amcc.Containers.IList`)

Intrusive doubly linked list, parent by pointer parameter, optional back
pointer and parent sum. Model `Model.lean` (moved from the exchange's
`Store/C/List.lean`), template `Template.lean`, C proof `Proof.lean`.

Operations: `<insert>(par, o)` (tail), `<remove>(par, o)`,
`<setVal>(o, v)` (with back pointer and sum).

Facts (`Layout.*`, for every `Valid` layout):
- `Rep m pb qs`: memory holds list `qs` headed at `pb`;
- `rep_insert`: `o ∉ qs` → after the call `Rep m' pb (qs ++ [o])`; writes
  only the layout's fields of `o`, `pb`, the old tail; back pointer set;
  sum `+=` value;
- `rep_remove`: `o ∈ qs` → `Rep m' pb (qs.erase o)`, `o`'s links `NULL` and
  flag false; writes only the layout's fields of `pb` and listed rows; sum
  `-=` value; back pointer `NULL`;
- `setVal_callAt`: a listed element's parent sum changes by the difference;
- reads `Rep.head`, `Rep.tail`, `Rep.count`, `Rep.next` (`nextAfter`),
  `Rep.inl`, `Rep.nodup`; `Rep.lt` (blocks below the counter);
- `rep_reads`: `Rep` reads the layout's six list fields of `pb` and `qs`;
- example `Checks.stopInsert_keeps_queue`: a stop-list insert keeps every
  queue.

Printed C: `Checks.queue`/`Checks.stops` print the exchange's five list
functions byte for byte (`scripts/exchange-gen/`).

Hypotheses: none.

## `OrdList` (`Amcc.Containers.OrdList`)

A red-black tree on a `uint64_t` key threaded by a doubly linked list in
key order, headed in a parent row passed as `db`. One layout covers both
directions (`wantSucc`: ascending or descending); the exchange's bids and
asks are one layout computed from the side (`Checks.side`), never chosen by
a branch. Model: `Tree.lean`, `Side.lean` (moved from the exchange); tree C
proof: `TreeC.lean` (moved, re-stated on memory); side C proof:
`Proof.lean`.

Operations: `<pfx>_insert(db, l)`, `<pfx>_remove(db, l)`,
`<pfx>_find(db, k)`, and the tree functions they call.

Facts (`Layout.*`, for every `Valid` layout, in a fresh memory):
- `Rep m db zs`: the side read off memory (`sproj`) satisfies the model's
  invariant (tree holds `zs` by key; list threads `zs` in the layout's
  direction; size is the length) and its fields have the right shapes;
- `insert_callAt`: `l ∉ zs`, `l` a node with a key no listed row has →
  `Rep m' db (insertBy key ws l zs)` (`l` before the first row it is ahead
  of: `Side.ahead`, `Side.insertBy_split`); no node outside `l :: zs`
  changes;
- `remove_callAt`: `l ∈ zs` → `Rep m' db (zs.erase l)`, `l`'s flag false;
  no node outside `zs` changes;
- `find_callAt`: returns `zs.find?` of the key, memory unchanged;
- reads `Rep.head` (`zs.head?`), `Rep.next` (`nextAfter zs`).

Budgets: insert at `d + 2`, remove at `d + 3`, find at any `d`. The size
must stay below the `u32` wrap (`zs.length + 2 < 2^32` for insert).

Printed C: the template prints the exchange's 22 side functions byte for
byte. The tree-removal call is spelled `t.f "tree_remove"` (same text).

Footprints (`Footprint.lean`): insert and remove also state
`Writes t.sideFp m m'` (the side's fields but the key, any block; it owns
no block) and the link frame (rows outside the list keep `next`, `prev`,
`inl`); `rep_reads`: `Rep` reads the parent's four fields and the listed
rows' eight (`repFp`); `keeps_twin`: a side operation keeps another side on
the same row fields whose rows are not its own.

Hypotheses: none.

## `HashIdx` (`Amcc.Containers.HashIdx`)

Open addressing on a `uint64_t` key, linear probing from `hash & mask`,
backward-shift removal (no tombstones), the table a heap block the parent
row points at. Model `Model.lean` and the rehash `Grow.lean` (moved from
the exchange / new); template `Template.lean`; C proofs `Proof.lean`
(find, insert, remove) and `GrowProof.lean` (grow, growing insert, init).

Operations: `<pfx>_find(db, k, hv)`, `<pfx>_slot(db, o)`,
`<pfx>_remove(db, o)`; presized `<pfx>_insert(db, o, hv)` (`funs`), or
growing (`growFuns`): `<pfx>_insert` tests and calls `<pfx>_grow`, then
`<pfx>_place` (the presized insert); `<pfx>_put`, `<pfx>_init`.

Facts (`Layout.*`/`HashIdx.*`, for a `Distinct` layout):
- `Rep hf m db S idx`: the parent points at a table of `S = 2^k` slots
  holding exactly `idx` (model `HashOK`: count, permutation, probe chains
  unbroken), each row's stored hash `hf` of its key;
- `find_spec`: keys distinct in `idx` → returns `idx.find?` of the key,
  memory unchanged;
- `insert_spec`: `o ∉ idx`, `|idx| + 1 < S` → `Rep m' db S (idx ++ [o])`;
  blocks other than `o`, the parent and the table read as before;
- `remove_spec`: `o ∈ idx` → `Rep m' db S (idx.erase o)`, `o`'s flag false,
  same frame;
- `grow_granted`: allocation granted → `Rep m' db (2 S) idx`, fresh; every
  other block below the counter that is not a table has the same heap
  value; every field other than `tab`, `mask` reads as before;
  `grow_refused`: refused → the call traps (`trapCode`, default 5);
- `insertGrow_spec`: `S ≥ 2`, `o ∉ idx` → `Rep m' db S' (idx ++ [o])`
  with `S' = 2 S` if `(S - 1)/2 < |idx|` (needs the grant, `2 S ≤ tabLen`,
  `2 S ≤ 2^31`), else `S' = S`; fresh; frame as insert;
- `init_spec`: allocation of 16 granted → `Rep m' db 16 []`, fresh; only
  the parent's `tab`, `mask`, `n` and the new block change.

Budgets: find, insert, init at any `d`; remove and grow at `d + 1`; the
growing insert at `d + 2`.

Printed C: `funs` prints the exchange's index functions byte for byte
(`Checks.orderIndex`, four goldens). Deliberate changes in `growFuns`
(decision 7): the presized insert is printed as `<pfx>_place`;
`<pfx>_insert` becomes the test-and-call; `<pfx>_put`, `<pfx>_grow`,
`<pfx>_init` are new.

Footprints (`Footprint.lean`): every operation writes inside `fp m db o`
(the parent's `tab`, `mask`, `n`; the row's `hash`, `inl`; the table the
parent points at in `m`, owned whole) and `Owns` it: `insert_writes`,
`remove_writes`, and the `Writes`/`Owns` clauses of `grow_granted`
(`parFp`), `insertGrow_spec` (`fp`), `init_spec` (`dbFp`, no whole block);
`rep_reads`: the index at table `tb` (`RepIn`, `Rep = ∃ tb, RepIn`) reads
the parent's three fields, the rows' `key`, `hash`, `inl`, and `tb`.

Hypotheses: none. Not yet stated: the growing insert when the grow is
refused (the grow's trap is `grow_refused`).

## The book (`Amcc.Containers.Book`)

Composition lemmas over footprints, each with a field-name hypothesis
decidable on a layout: `index_keeps_list`, `index_keeps_side`,
`list_keeps_index`, `list_keeps_side`, `list_keeps_list`,
`side_keeps_index`, `side_keeps_list`; `side_keeps_twin` (bids/asks share
row fields and are kept apart by rows). `book_names`, `twin_names`: the
exchange's layouts satisfy every name condition (`decide`). Example
`indexInsert_keeps_book`: an index insert keeps every queue, the stop list
and both sides.

Hypotheses: none.
