# AMCC — what a client may cite

`docs/METHODOLOGY.md` says how these facts are proved, `docs/RELEASE-1.1.md`
summarizes release 1.1.0, and `docs/GENERIC-STORE.md` describes the unified
32-operation store contract (`Amcc.View.GStore`) and start-state proofs
(`Amcc.View.Start`, `Codegen.CStart`). Every fact below is listed
with its Lean theorem name; a fact carried as a named hypothesis is marked so.

Axiom audit: every theorem below depends on `propext`, `Classical.choice`
and `Quot.sound` only.

## Program logic (`Amcc.Logic`)

Symbolic execution and the frame rule of AMCC's evaluator (namespaces
`Amcc.Logic`, `Amcc.Logic.Frame`), and footprints over any representation.

| Module | What | Cite |
| --- | --- | --- |
| `Amcc/Logic/Basic.lean` | symbolic execution: `rdB`/`wrB`/`rdG`/`wrG`, the `x_*` statement rules, `ev_*` expression rules, `forLoop_inv`/`forLoop_variant`, `callAt`, `x_call_*`, `execStmt_mono` | the rules by name |
| `Amcc/Logic/Frame.lean` | the frame rule of the evaluator: a run on fewer blocks runs the same on more, the extra blocks untouched | `callAt_frame`, `callAt_split`, `restrict` |
| `Amcc/Logic/Fresh.lean` | the counter is above every block, kept by every run | `Mem.Fresh`, `callAt_fresh`, `Mem.Fresh.lt` |
| `Amcc/Logic/Footprint.lean` | `Rep α` (an encoding reading only its footprint), `CallSpec`; a call is local to its footprint | `callAt_footprint`, `CallSpec.footprint`, `CallSpec.outside`, `disjoint_call`, `disjoint_call_mem` |

**With allocation**:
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

A program that allocates prints `#include "amcc_alloc.h"`. The client supplies
two things (normally in one translation unit): the region source
`void *amcc_region(void *ctx, size_t bytes)` and the single program-wide
definition of the allocator state `amcc_g` (selected by defining
`AMCC_STATE_IMPL` before `#include "amcc_alloc.h"` in exactly one translation
unit, so multi-TU programs share one heap and one set of pools).
`runtime/amcc_alloc.h` runs on the verified allocator (`runtime/valloc.h`,
matching `deps/verified-alloc/alloc.h`, `verified-alloc` at `v0.1.0`), routing
a row to the pool for its size and an array to the heap, as
`Amcc.Alloc.routeBySize` states; `runtime/amcc_region.c` supplies both a
`malloc`-backed `amcc_region` and the `AMCC_STATE_IMPL` definition of `amcc_g`.
A pointer to an array type is always an array block, anything else a row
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
  little (`Heap.grow_none`). `vmachine_free_alloc_heap`: freeing a freshly
  granted heap block restores `(Heap.view st.heap).live`, `pools`, and `place`
  to their state before the allocation.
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

Two indexes commute when their fields differ (two lists on one row), and two
instances of one index when their blocks differ (the lists of two parents).

Hypotheses: none.

## The generated functions (round 1)

For owner ctype `O`, field `f`, element ctype `E` (`<O> *parent` is absent
when `O` is the root, whose instance is the global `g_<O>`). The C names and
layouts are `docs/DIVERGENCE.md` §4.

| Reftype | Operations (`O_f_<Op>`) | Meant to do | Theorem |
| --- | --- | --- | --- |
| `Llist` (`zd`) | `Insert(parent,row)`, `Remove(parent,row)`, `First`, `Last`, `Next(row)`, `Prev(row)`, `RemoveFirst`, `InLlistQ(row)`, `N`, `EmptyQ` | the list of rows: insert at the tail, remove that row, walk in insertion order | proved: `Amcc.Gen.Llist.rep_*`, below |
| `Atree` | `Insert`, `Remove`, `First`, `Last`, `Next(row)`, `Prev(row)`, `Find(key)`, `FirstGe(key)`, `InTreeQ(row)`, `N`, `EmptyQ` | the rows sorted by the sort field: walks ascending (`First`/`Next`) and descending (`Last`/`Prev`) | lowered to `Rbtree` (`Gen.atreeAsRbtree`), proved via `Amcc.Gen.Rbtree.rep_*`, below |
| `Rbtree` | the same as `Atree` | the rows sorted by the sort field, equal keys in insertion order | proved: `Amcc.Gen.Rbtree.rep_*`, below |
| `Thash` | `InsertMaybe(row)` → `bool`, `Find(key)`, `Remove(row)`, `N`, `Reserve(n)`, `AbsReserve(n)`, `AbsReserveMaybe(n)` → `bool` *(AMCC addition)*, `Release` *(AMCC addition)*, `InHashQ(row)`, `Hash(key)` | a finite map from key to row; `false` when another row has the key; growth keeps the map; `AbsReserveMaybe` never traps; `Release` frees an empty table's buffer | proved: `Amcc.Gen.ThashC.Th.*` (chained) and `Amcc.Gen.OhashC.Oh.*` (`open:Y`), below |
| `Tpool` | `Alloc` (traps on refusal), `AllocMaybe` (`NULL` on refusal), `Delete(row)`, `Reserve(n)` | the set of live rows: a fresh row distinct from every live one, or `NULL`; `Delete` unxrefs and returns the row | proved: `Amcc.Gen.Tpool.*`, below |
| `Inlary` of a ctype | `Find(i)` (`NULL` past the bound), `qFind(i)`, `N` | the `i`-th element, inline in the owner | proved: `Amcc.Gen.Inlary.*` and `Amcc.Gen.InlaryVar.*`, below |
| `Smallstr` (`rpascal`) | `Init(row)`, `N(row)`, `Max()`, `Add(row, c)`, `Getary(row)`, `SetStrptr(row, s)`, `AddStrptr(row, s)` | the string of at most `N` bytes; `Add` appends when there is room; the copies clip at `N` | proved: `Amcc.Gen.Smallstr.*`, below |
| `Bheap` | `Insert`, `Remove`, `First`, `RemoveFirst`, `Reserve(n)`, `AbsReserveMaybe(n)` → `bool` *(AMCC addition)*, `Release` *(AMCC addition)*, `InBheapQ(row)`, `N`; `EmptyQ`, `RemoveAll`, `Reheap`, `ReheapFirst`, `Set`, `SetIfBetter`, `Dealloc`, `ElemLt`, `ElemLtval` (card `bheap-rest`) | the multiset with its minimum by the sort field; `AbsReserveMaybe` never traps; `Release` frees an empty heap's buffer | proved: `Amcc.Gen.BheapC.Bh.*`, below |
| `Tary` | `Alloc` (append), `N`, `qFind(i)`, `Find(i)`, `RemoveAll`, `Reserve(n)`, `AbsReserveMaybe(n)`, `Release` *(AMCC addition)* | the list of elements, in index order | proved: `Amcc.Gen.Tary.*`, below |
| `xref` | `E_XrefMaybe(row)` → `bool`, `E_Unxref(row)` | into every index whose `inscond` holds and none on failure; out of every index, `via`s cleared | proved: `Amcc.Gen.Xref.*`, below, for elements whose indexes are all `Llist`/`Rbtree`/`Bheap`/`Thash` (any key, either uniqueness) |

## `Llist` (`Amcc.Gen.Llist`, `Amcc/Gen/LlistProof.lean`)

Proved once, for every field (`c : FieldCtx`); a schema's Lean file states
each one for each of its `Llist` fields, as `Generated.<stem>.<O>_<f>_<Op>`,
with no proof beyond `rfl` lookups.

`Rep c m o qs` — memory `m` holds the list `qs` (row paths, head first) at
owner path `o`: the owner's `head`/`tail`/`n` and each row's `next`/`prev`/`in`
encode a chain, and the owner and rows are pairwise the same object or
disjoint. `o` may be the root global, a row, or an inline-array element.
`OwnerAt c o`: `parent` is `o` (under the root, `o` is `g_<Root>`).
`fp c o S`: the owner's three fields and the three link fields of the rows in `S`.

| Theorem | Call | Result | New state | Writes (with the owner's three fields) |
| --- | --- | --- | --- | --- |
| `rep_insert` | `Insert(o, q)`, `q ∉ qs`, `q.in = false`, `q` disjoint from `o` and `qs` | — | `Rep … (qs ++ [q])` | `q` and the old tail |
| `rep_remove` | `Remove(o, q)`, `q ∈ qs` | — | `Rep … (qs.erase q)`, `q` unlinked (`NULL`, `NULL`, `false`) | `q` and its two neighbours |
| `rep_removeFirst` | `RemoveFirst(o)` | `qs.head?` (`NULL` if empty) | `Rep … qs.tail`; the old head unlinked (`NULL`, `NULL`, `false`) | rows of `qs` |
| `rep_removeAll` | `RemoveAll(o)`, `|qs| < 2^32` | — | `Rep … []`; every row of `qs` unlinked (`NULL`, `NULL`, `false`) | rows of `qs` |
| `rep_first` / `rep_last` | `First(o)` / `Last(o)` | `qs.head?` / `qs.getLast?` | unchanged | nothing |
| `rep_qLast` | `qLast(o)` | `qs.getLast?` (`amc`'s reference, as a pointer) | unchanged | nothing |
| `rep_n` / `rep_emptyQ` | `N(o)` / `EmptyQ(o)` | `qs.length` (as `u32`) / `qs.isEmpty` | unchanged | nothing |
| `rep_next` / `rep_prev` | `Next(q)` / `Prev(q)`, `q ∈ qs` | the row after / before `q`, or `NULL` | unchanged | nothing |
| `rep_inQ` | `InLlistQ(q)`, `q ∈ qs` | `true` | unchanged | nothing |
| `rep_reads` | — | — | `Rep c · o qs` depends only on `fp c o (· ∈ qs)` | — |

Hypotheses: `Valid c` (always true, `valid c`), the program's function under
each name is the template's (`lookupFun`), `OwnerAt c o`, `Rep c m o qs`.
`PWrites F m m'`: `m'` differs from `m` only at the fields `F`; with
`rep_reads` this is the frame law: an operation on one field keeps every
other field's `Rep` whose footprint it does not touch.

## `Rbtree` (`Amcc.Gen.Rbtree`, `Amcc/Gen/RbtreeProof.lean`)

Proved once, for every field (`t : RbtreeC.Tr`: its `FieldCtx`, sort key
`t.key` and key type `t.kt`, `u8`/`u32`/`u64`); a schema's Lean file states
each one for each of its `Rbtree` fields, as `Generated.<stem>.<O>_<f>_<Op>`,
with no proof beyond `rfl` lookups and `decide` (`t.Valid`: the field's
twelve names are distinct, the sort key among them).

`t.Rep m o zs` — memory `m` holds the ordered list `zs` (row paths, ascending
by key, equal keys in insertion order) at owner path `o`: a red-black tree
of the rows (left, right, up, colour; `<f>_root`, `<f>_n`) whose in-order
list is `zs`, threaded by `next`/`prev` from `<f>_head` to `<f>_tail`, every
row's flag set, the owner and rows pairwise the same object or disjoint.
`keyOf (node t m) q`: row `q`'s key. `insertBy key true q zs`: `zs` with `q`
after every row of key at most `q`'s. `t.sideFp o S`: the owner's four fields
and the side's seven fields of the rows `S` (not the key).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `rep_insert` | `Insert(o, q)`, `q ∉ zs`, `q`'s flag clear, `q` separated, its node encoded | — | `Rep … (insertBy key true q zs)` | `sideFp o (q :: zs)` |
| `rep_remove` | `Remove(o, q)`, `q ∈ zs` | — | `Rep … (zs.erase q)`, `q`'s flag clear; `q` still a node (its tree links cleared), its list links `NULL` | `sideFp o zs` |
| `rep_first` / `rep_last` | `First(o)` / `Last(o)` | `zs.head?` / `zs.getLast?` | unchanged | nothing |
| `rep_n` / `rep_emptyQ` | `N(o)` / `EmptyQ(o)` | `zs.length` (as `u32`) / `zs.isEmpty` | unchanged | nothing |
| `rep_next` / `rep_prev` | `Next(q)` / `Prev(q)`, `q ∈ zs` | the row after / before `q`, or `NULL` | unchanged | nothing |
| `rep_inTreeQ` | `InTreeQ(q)`, `q ∈ zs` | `true` | unchanged | nothing |
| `rep_firstGe` | `FirstGe(o, kv)`, `kv` a key of value `k` | first row of key `≥ k`, or `NULL` | unchanged | nothing |
| `rep_find` | `Find(o, kv)` | first row of key `= k`, or `NULL` | unchanged | nothing |
| `rep_reads` | — | — | `Rep t · o zs` depends only on `repFp t o zs` | — |

Hypotheses: `t.Valid`; the program's functions under the field's names are
the generated ones (`lookupFun`, and `TreeNamesOk` for the nine internal
tree functions, `treeNamesOk` from their lookups); `OwnerAt t.c o`;
`t.Rep m o zs`; for `Insert`, `Remove`, `FirstGe`, `Find` the size stays
below `2^32 - 2`. Facts 1–4 of `docs/ROUND-1.md`: insert then find is
`rep_insert` then `rep_find` on `insertBy`; no phantom rows and walk order
are `Rep`'s list (`rep_first`, `rep_next`, `rep_last`, `rep_prev`); exact
effect is `insertBy`/`erase`. Fact 5 (frame) is `PWrites` with `rep_reads`
and `Llist.rep_reads`, as for `Llist`.

## `Tpool` (`Amcc.Gen.Tpool`, `Amcc/Gen/TpoolProof.lean`)

Proved once, for every field (`c : FieldCtx`, `structs` the program's
structs) and **any allocator** (`m.al`): which allocator runs decides only
when a request is refused; for the verified allocator (`Amcc.Alloc.ofValloc`)
only when the region source runs dry (`Amcc.Alloc.refuse_pool`, cited). A
schema's Lean files state each one for each `Tpool` field, with `decide`
for `ZOk` and `NextIn` and `rfl` lookups.

`PoolRep c structs m o F L` — at owner `o`, the free list `F` (heap blocks,
`rowP b`) is threaded from `<f>_free` through the rows' `$xfname_next`, every
free row is clearable, and the free rows and the live rows `L` (the rows the
client holds: a ghost list) are distinct blocks below the counter, none the
owner's own, in a fresh memory. `Cleared … m b`: every path the clearing
writes (`Zw`: every scalar and pointer of the row, through nested structs
and inline arrays) holds its zero.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `allocMaybe_pop` | `AllocMaybe(o)`, `F = b :: F'` | `b`, and `b ∉ L` | `PoolRep … F' (b :: L)`, `Cleared … b` | the owner's head, `b`'s cleared paths |
| `allocMaybe_new` | `AllocMaybe(o)`, `F = []`, the allocator grants | the block `m.next`, not in `L` | `PoolRep … [] (m.next :: L)`, `Cleared … m.next`; the grant recorded | nothing readable before |
| `allocMaybe_refused` | `AllocMaybe(o)`, `F = []`, the allocator refuses | `NULL` | `PoolRep … [] L`; only the refusal recorded | nothing |
| `alloc_ok` / `alloc_trap` | `Alloc(o)` | what `AllocMaybe` returns / a trap on its `NULL` | as `AllocMaybe` | as `AllocMaybe` |
| `delete_spec` | `Delete(o, b)`, `b ∈ L` clearable, no xrefs | — | `PoolRep … (b :: F) (L.erase b)` | `b`'s link, the owner's head |
| `delete_after` | `Delete(o, b)` with xrefs, from what its `Unxref` call left | — | the same, from there | the same, after `Unxref` |
| `reserve_spec` | `Reserve(o, n)` | `k ≤ n` | `PoolRep … (newRows m k ++ F) L`; `k < n` only after a refusal | the owner's head, new blocks |

Fact 7 of `docs/ROUND-1.md`: `Alloc` returns a fresh row distinct from every
live row (`b ∉ L`, or a new block), or fails as a value when the allocator
refuses (`allocMaybe_refused`); `Delete` returns the row to the free list.

## `Thash` (`Amcc.Gen.ThashC`, `Amcc/Gen/ThashC.lean` … `ThashInsert.lean`)

Proved once, for every field (`t : ThashC.Th`: its `FieldCtx`, key `t.key`
and key type `t.kt`); a schema's Lean file states each one for each of its
`Thash` fields, with `decide` for `t.Valid` (the field's seven names are
distinct) and `rfl` lookups.

`t.Rep m o rs` — memory `m` holds the set `rs` (a duplicate-free list whose
order means nothing) at owner `o`: `<f>_buckets_n` is `0` with no block and
no rows, or a power of two from 4 to `2^30` with the block `<f>_buckets_elems`
holding that many chain heads; the chains, linked through `$xfname_next`,
hold `rs` between them, each row on the chain its stored hash
(`$xfname_hashval`, the hash of its key) selects; every row's flag is set; no
two rows have one key; the count is `rs.length`; the owner, the rows and the
block are separate. `keyN m r`: row `r`'s key. `opW m o S`: the owner's three
fields, the link, hash and flag of the rows `S`, and the bucket block.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `hash_call` | `Hash(kv)` | `hashV kv` (`bswap32(hi32((k ^ (k >> 33)) · 0xBF58476D1CE4E5B9))`) | unchanged | nothing |
| `find_spec` | `Find(o, kv)`, `kv` a key of value `k` | the row of `rs` with key `k`, or `NULL` | unchanged | nothing |
| `insertMaybe_spec` | `InsertMaybe(o, q)`, `q ∉ rs` ready (flag clear, link and hash readable, key decodes) | `true` exactly when no row of `rs` has `q`'s key | `true`: `Rep … (q :: rs)`; `false`: `Rep … rs`; with `buckets_n ≥ |rs| + 1` before, `buckets_n` unchanged | `opW m o (q :: rs)`; or a trap when the growth it needs is refused, only when `buckets_n < |rs| + 1` |
| `insertMaybe_reserved` | `InsertMaybe(o, q)` as above, `buckets_n = nb` with `|rs| + 1 ≤ nb` (as after `Reserve`) | as `insertMaybe_spec` | as `insertMaybe_spec`; `buckets_n` unchanged | `opW m o (q :: rs)`; **never traps**, no allocation |
| `remove_spec` | `Remove(o, q)`, `q ∈ rs` | — | `Rep … (rs.erase q)`, `q`'s flag clear, its link `NULL`, its stored hash and key unchanged; `buckets_elems` and `buckets_n` unchanged | `opW m o rs` |
| `reserve_spec` / `absReserve_spec` | `Reserve(o, k)` / `AbsReserve(o, n)`, `≤ 2^30` | — | `Rep … rs` with at least `n + k` / `n` buckets; memory unchanged when there were already that many | `opW m o rs` (the new block is fresh); or a trap when the allocator refuses the array, only when there were fewer |
| `absReserveMaybe_spec` | `AbsReserveMaybe(o, n)`, `n ≤ 2^30` *(AMCC addition)* | `true` on room or grant, `false` on refusal | `true`: `Rep … rs` with at least `max(n, old)` buckets, unchanged when already enough; `false`: unchanged (only refusal in `ah`), `old < n` | `opW m o rs`; **never traps** (view rule: `Amcc.View.thash_absReserveMaybe_callAt`) |
| `release_spec` | `Release(o)`, `rs = []` *(AMCC addition)* | — | `Rep … []` with `buckets_elems = NULL`, `buckets_n = 0`, `n = 0` (frees bucket array if allocated, records `.free ob` on `ah`) | `opW m o []`; **never traps**, never allocates (view rule: `Amcc.View.thash_release_callAt`) |
| `n_spec` | `N(o)` | `rs.length` | unchanged | nothing |
| `inHashQ_spec` | `InHashQ(q)`, `q ∈ rs` | `true` | unchanged | nothing |

Hypotheses: `t.Valid`, the program's functions under the field's names are
the generated ones (`lookupFun`), `OwnerAt t.c o`, `t.Rep m o rs`; for the
operations that may allocate, `m.Fresh` (no block at or past the counter,
which every call keeps); for `InsertMaybe`, `q` separated from the owner and
the rows and room for three more rows below `2^29`. Facts 1–4 and 8 of
`docs/ROUND-1.md`: insert then find is `insertMaybe_spec` then `find_spec`;
the set is exact (`Rep`'s list); growth keeps it (`absReserve_spec`). The
frame (fact 5): `rep_frame` — `Rep` reads only `repFp` (the owner's three,
the rows' four, the block); with `PWrites` this is the frame law. A refused
allocation traps, as `amc`'s `FatalErrorExit` stops the process.

### `Thash` with a string key (`Amcc.Gen.ThashStr`, card `thash-strkey`)

The proofs above are stated once for any key (`t : ThashC.G`: a `FieldCtx`
and a key reader `KeyR` — the key's type, the fields it is read from, the
read and the hash); `ThashC.Th` is `G` at `scalarKey` (`Th.toG`), and its
statements above are unchanged. `ThashStr.strG c k` is `G` at the string key
`strKey k`: the bytes `k[0 .. n_k)` of an `rpascal` `Smallstr` field
(`strGet`), hashed by FNV-1a (`fnv`). A schema's Lean file states, for each
string-keyed field, `G.remove_spec`, `G.reserve_spec`, `G.absReserve_spec`,
`G.absReserveMaybe_spec`, `G.release_spec`, `G.insertMaybe_spec` and `G.insertMaybe_reserved` (with
`ThashStr.insertCode`: the row's key span hashed, the duplicate search by
`span_eq`), `G.n_spec`, `G.inHashQ_spec`, and:

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `ThashStr.hash_spec` | `Hash(s)`, `s` a span of an array holding bytes | `fnv` of the span's bytes | unchanged | nothing |
| `ThashStr.find_spec` | `Find(o, s)`, `s` a span holding the bytes `k` (`KA`) — any span: a fresh array or a row's own key field | the row of `rs` whose key bytes are `k`, or `NULL` | unchanged | nothing |

Requirement properties: `find_some`, `find_none` (on `Find`'s result),
`keys_distinct` (the indexed rows' key bytes are pairwise different). Its view
and generic-store integration live in `Amcc.View.IxStr` (`thashStrV`,
`thashStrNuV`, `thashStr_insert_noAF`, `thashStrNu_insert_noAF`, and `View.State.sval`). Its `IxSpec` (card
`thash-g-ixspec`) is below.

### `Thash` with `unique:N` (card `thash-nonunique`)

`ThashC.G` carries `uniq : Bool` (default `true`); `G.Rep`'s "no two rows
have one key" holds only when `uniq = true`. A `unique:N` field is stated
through `G` at `uniq = false`: at the scalar key `Th.toGU false`
(`findCodeU`, `hashCodeU`), or at the string key `ThashStr.strG c k false`
(`ThashStr.findCode`, `ThashStr.hashCode`). `InsertMaybe` has no duplicate
search (`amc`: `if (thash.unique)` guards it).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `G.find_spec_nu` | `Find(o, kv)`, `kv` standing for key `k` | `x` with `G.FindRel`: `x = NULL` exactly when no row of `rs` has key `k`; else `x ∈ rs` with key `k` — which one is not stated | unchanged | nothing |
| `G.insertMaybeNu_spec` | `InsertMaybe(o, q)`, `uniq = false`, `q ∉ rs` ready | `true` | `Rep … (q :: rs)` (keys may repeat); with `buckets_n ≥ |rs| + 1` before, `buckets_n` unchanged | `opW m o (q :: rs)`; or a trap when the growth it needs is refused, only when `buckets_n < |rs| + 1` |
| `G.insertMaybeNu_reserved` | as above, with `|rs| + 1 ≤ buckets_n` | `true` | as above; **never traps** | as above |

`remove_spec`, `reserve_spec`, `absReserve_spec`, `absReserveMaybe_spec`, `release_spec`, `n_spec`, `inHashQ_spec`
hold for either value of `uniq`. `G.find_spec` (the row `rs.find?` gives) is
`find_spec_nu` with `uniq = true`.

### `Thash` over any key as an xref index and in the view (card `thash-g-ixspec`)

- `Xref.thashGIx` (`Amcc/Gen/XrefIx.lean`): a unique `G` as an `IxSpec`; the
  key-dependent code is the field's `InsertCode` and `FindCode`. `XrefMaybe`
  gives `Find` `keyArg str key`: the key field, or (a string key,
  `XrefIx.uniqStr`) its span; `ThashStr.keyArg_ka` says that span stands for
  the row's key bytes.
- `Xref.thashNuIx`: a `unique:N` `G`; it stops no row (`Fit` is `True`,
  no `Find` before the insert).
- `View.thashNuV` (`Amcc/View/Ix.lean`): the view of a `unique:N` scalar hash;
  `View.thash_find_nu` (`Read.lean`): `Find(k)` is `NULL` exactly when no row
  of the view has key `k`, else a row of the view with it.
- Laws (`View/Laws.lean`): `FindNU`, `findNU_none_iff`, `findNU_ins_same`,
  `findNU_ins_other`, `count_ins`, `count_erase`.
- `Delete.DelOk` no longer asks a field an index only reads to be a scalar, so
  a pool of rows with a string key in an xref'd hash is covered.

- `Amcc.View.IxStr` (`thashStrV`, `thashStrNuV`) lifts both unique and non-unique
  string-keyed `Thash` fields into the database view (`View.State.sval`,
  `VSch.strFlds`) and the generic store (`IxMeta.thashStr`, `ixReserveMaybe`).

### `Thash`: `EmptyQ`, `FindX`, `FindRemove` (card `thash-rest`, `Amcc/Gen/ThashRest.lean`)

Over any key and either uniqueness (`ThashC.G`; `Th` wrappers for the scalar
key). `FindX` and `FindRemove` compose `find_spec_nu` and `remove_spec`.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `G.emptyQ_spec` | `EmptyQ(o)` | `rs.isEmpty` | unchanged | nothing |
| `G.findX_spec` | `FindX(o, kv)`, `kv` standing for `k` | `x` with `FindRel`; a row: `.ptr r` | unchanged | nothing; a trap exactly when no row has key `k` |
| `G.findRemove_spec` | `FindRemove(o, kv)` | `x` with `FindRel`: `NULL`, or the row `r` taken out | `NULL`: unchanged; `r`: `Rep … (rs.erase r)`, `r`'s flag clear | `opW m o rs` |

## `Thash open:Y` (`Amcc.Gen.OhashC`, `Amcc/Gen/OhashC.lean` … `OhashProof.lean`)

AMCC's open-addressing variant (`docs/DIVERGENCE.md` §4.13): the same
functions and the same view as the chained table, stored as one array of
slots, each a record of a row pointer and that row's cached hash; linear
probing; backward-shift delete. Proved once, for every field (`t :
OhashC.Oh`); a schema's Lean file states each one per `open:Y` field, with
`decide` for `t.Valid` and `t.SlotApart` (the field's names are not the
slot's two, `_row` and `_hash`), `rfl` for `t.SlotZero program` (the program
clears a slot to a `NULL` row and hash `0`) and the lookups. The algorithm is
the exchange's proved one, ported (`OhashModel`): `HashOK T n hv idx`, the
table `T` holds the rows `idx` with every probe path occupied.

`t.Rep m o rs` — memory `m` holds the set `rs` at owner `o`: `<f>_slots_n` is
`0` with no array and no rows, or a power of two `S` from 4 to `2^30` with
the array `<f>_slots` of `S` slot records (`Slots`) holding a table `T`
(`Tab`: each slot's row, and for a row its stored hash) on which `HashOK T
|rs|` holds; every row's flag set, key decodable and stored hash its key's;
no two rows have one key; the count is `|rs|`; the owner, the rows and the
array are separate. `opW m o S`: the owner's three fields, the stored hash
and flag of the rows `S`, and the slot array (whole).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `hash_call` (`ThashC`) | `Hash(kv)` | `hashV kv` | unchanged | nothing |
| `find_spec` | `Find(o, kv)`, `kv` a key of value `k` | the row of `rs` with key `k`, or `NULL` | unchanged | nothing |
| `insertMaybe_spec` | `InsertMaybe(o, q)`, `q ∉ rs` ready (flag clear, stored hash readable, key decodes) | `true` exactly when no row of `rs` has `q`'s key | `true`: `Rep … (q :: rs)`; `false`: `Rep … rs`; with `slots_n ≥ 2(|rs| + 1)` before, `slots_n` unchanged | `opW m o (q :: rs)` (a new array is fresh); a trap only when `slots_n < 2(|rs| + 1)` and the allocator refuses |
| `insertMaybe_reserved` | as above, with `slots_n ≥ 2(|rs| + 1)` (as after `Reserve`) | as above | as above; `slots_n` unchanged | **never traps**, no allocation |
| `remove_spec` | `Remove(o, q)`, `q ∈ rs` | — | `Rep … (rs.erase q)`, `q`'s flag clear, its stored hash and key unchanged; `slots` and `slots_n` unchanged | `opW m o rs` |
| `reserve_spec` / `absReserve_spec` | `Reserve(o, k)` / `AbsReserve(o, n)`, `≤ 2^29` | — | `Rep … rs` with at least `2(|rs| + k)` / `2n` slots; memory unchanged when there were already that many | `opW m o rs`; a trap only when there were fewer and the allocator refuses |
| `absReserveMaybe_spec` | `AbsReserveMaybe(o, n)`, `n ≤ 2^29` *(AMCC addition)* | `true` on room or grant, `false` on refusal | `true`: `Rep … rs` with at least `max(2n, old)` slots, unchanged when already enough; `false`: unchanged (only refusal in `ah`), `old < 2n` | `opW m o rs`; **never traps** (view rule: `Amcc.View.ohash_absReserveMaybe_callAt`) |
| `release_spec` | `Release(o)`, `rs = []` *(AMCC addition)* | — | `Rep … []` with `slots = NULL`, `slots_n = 0`, `n = 0` (frees slot array if allocated, records `.free ob` on `ah`) | `opW m o []`; **never traps**, never allocates (view rule: `Amcc.View.ohash_release_callAt`) |
| `n_spec` | `N(o)` | `|rs|` | unchanged | nothing |
| `inHashQ_spec` | `InHashQ(q)`, `q ∈ rs` | `true` | unchanged | nothing |
| `rep_frame` | — | — | `Rep` depends only on `repFp` (the owner's three, the rows' three, the slot array) | — |

Hypotheses as the chained table's. Growth keeps the load at most one half:
`AbsReserve(n)` allocates when the slots are fewer than `2n`. As an xref index
(`Xref.ohashIx`, `Amcc/Gen/XrefOhash.lean`) it is the chained table's, except
that its block holds records (`IxSpec.auxF` = the slot's two names): a field
of any other name is outside it (`fld_not_elemarr`), which the static check
of every xref (`staticOkB`) and delete (`DelOk`) decides. Zero is empty:
`Empty.Oh.rep_zero`.

## `Bheap` (`Amcc.Gen.BheapC`, `Amcc/Gen/BheapModel.lean` … `BheapProof.lean`)

Proved once, for every field (`t : BheapC.Bh`: its `FieldCtx`, sort key
`t.key` and key type `t.kt`); a schema's Lean file states each one for each
of its `Bheap` fields, with `decide` for `t.Valid` (the field's six names are
distinct) and `rfl` lookups.

`t.Rep m o rs` — memory `m` holds the set `rs` (a duplicate-free list whose
order means nothing) at owner `o`: an array `hs` of its rows, a permutation of
`rs`, in heap order by key (`BheapModel.Heap`: every row's key at least its
parent's, the parent of `i` being `(i - 1) / 2`); `<f>_n` is its length,
`<f>_max` the block's length (`0` with no block; a block is never empty),
`<f>_elems` the block, each slot below `n` pointing at its row and each row's
`$xfname_idx` its slot; every row's flag is set and its key decodes; the owner
and the rows are separate. `kf m r`: row `r`'s key as a number. `Ready m q`:
`q`'s flag clear, its `idx` readable, its key decodable. `opW m o S`: the
owner's three fields, the `idx` and flag of the rows `S`, and the block.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `insert_spec` | `Insert(o, q)`, `q ∉ rs` ready | — | `Rep … (q :: rs)`; with `max ≥ |rs| + 1` before, `max` unchanged | `opW m o (q :: rs)` (a new block is fresh); or a trap when the growth it needs is refused, only when `max < |rs| + 1` |
| `insert_reserved` | `Insert(o, q)` as above, `max = mx` with `|rs| + 1 ≤ mx` (as after `Reserve`) | — | `Rep … (q :: rs)`, `max` unchanged | `opW m o (q :: rs)`; **never traps**, no allocation |
| `remove_spec` | `Remove(o, q)`, `q ∈ rs` | — | `Rep … (rs.erase q)`; `q` ready again, its key unchanged | `opW m o rs`; the block stays |
| `first_spec` | `First(o)` | `NULL` when `rs = []`, else a row `q ∈ rs` with `kf m q ≤ kf m r` for every `r ∈ rs` | unchanged | nothing |
| `removeFirst_spec` | `RemoveFirst(o)` | as `First` | as `Remove` of that row (unchanged when empty) | as `Remove` |
| `reserve_spec` | `Reserve(o, r)`, `|rs| + r ≤ 2^29` | — | `Rep … rs`; `max` at least `|rs| + 1` when `r > 0`; memory unchanged when `max ≥ |rs| + r` before | `opW m o rs` (the new block is fresh); or a trap when the allocator refuses the array, only when `max < |rs| + r` |
| `absReserveMaybe_spec` | `AbsReserveMaybe(o, n)`, `n ≤ 2^29` *(AMCC addition)* | `true` on room or grant, `false` on refusal | `true`: `Rep … rs` with `max ≥ max(n, old)`, unchanged when already enough; `false`: unchanged (only refusal in `ah`), `old < n` | `opW m o rs`; **never traps** (view rule: `Amcc.View.bheap_absReserveMaybe_callAt`) |
| `release_spec` | `Release(o)`, `rs = []` *(AMCC addition)* | — | `Rep … []` with `elems = NULL`, `max = 0`, `n = 0` (frees backing array if allocated, records `.free ob` on `ah`) | `opW m o []`; **never traps**, never allocates (view rule: `Amcc.View.bheap_release_callAt`) |
| `n_spec` | `N(o)` | `rs.length` | unchanged | nothing |
| `inBheapQ_spec` | `InBheapQ(q)` | `q`'s flag (`true` for `q ∈ rs`, `false` for a ready row) | unchanged | nothing |

Hypotheses: `t.Valid`, the program's functions under the field's names are
the generated ones (`lookupFun`), `OwnerAt t.c o`, `t.Rep m o rs`; for
`Insert` and `Reserve`, `m.Fresh`; for `Insert`, `q` separated from the owner
and the rows and room for three more rows below `2^29`. `Upheap` and
`Downheap` are internal: `upheap_call` and `downheap_call` say they run as
`BheapModel.up` and `BheapModel.down` over the array, and `insert_heap`,
`remove_heap` that the result is a heap of the right rows. `Reserve` grows as
`amc`'s does, to `max(2·max, 4)` in one step, so a single call may not make
room for more than one row past `max`. The frame (fact 5): `rep_frame` —
`Rep` reads only `repFp` (the owner's three, the rows' key, `idx` and flag,
the block). As an xref index (`Xref.bheapIx`, `Amcc/Gen/XrefBheap.lean`) a
heap is not unique; its insert may trap.

### The rest of `Bheap` (card `bheap-rest`: `BheapReheap.lean`, `BheapClear.lean`, `BheapSet.lean`)

`keyW q`: the one path `q`'s key. A key change is `PWrites (t.keyW q) m₀ m`
from a memory `m₀` where `Rep` held. `Top m o q`: slot 0 of the owner's block
holds `q`. `t.cond`: the field's `inscond` on `row` (`true` without an
xref); `β` is its value on `q` after the key write (`Xref.condV`).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `upheap_spec`, `downheap_spec` | `Upheap(o, x, i)`, `Downheap(o, x, i)` | the final hole | `BheapModel.up`/`down`'s array (`Cons`) | the moved rows' `idx`, the block |
| `emptyQ_spec` | `EmptyQ(o)` | `decide (rs = [])` | unchanged | nothing |
| `elemLt_spec` | `ElemLt(a, b)` | `decide (kf m a < kf m b)` | unchanged | nothing |
| `elemLtval_spec` | `ElemLtval(a, v)`, `v` decoding to `n` | `decide (kf m a < n)` | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)` | — | `Rep … []`; every row of `rs` ready, its key unchanged | `opW m o rs`; the block stays |
| `reheap_in` | `Reheap(o, q)`, `q ∈ rs` whose key changed (`Rep m₀ o rs`, `PWrites (keyW q) m₀ m`) | its position | `Rep … rs` (heap order by the new keys) | `opW m o rs`; the block stays |
| `reheap_new` | `Reheap(o, q)`, `q ∉ rs` ready | its position | `Rep … (q :: rs)` | as `insert_spec` (may trap) |
| `first_top` | `First(o)`, `rs ≠ []` | `q ∈ rs`, `Top m o q`, a least key | unchanged | nothing |
| `reheapFirst_spec` | `ReheapFirst(o)`, `Top m₀ o q`, `q`'s key changed | its position | `Rep … rs` | `opW m o rs` |
| `reheapFirst_empty` | `ReheapFirst(o)`, `rs = []` | `0` | unchanged | nothing |
| `set_in` | `Set(o, q, v)`, `q ∈ rs` | — | `Rep … rs` when `β`, else `Rep … (rs.erase q)` and `q` ready; `q`'s key `v` | `opW m o rs`, `q`'s key |
| `set_new` | `Set(o, q, v)`, `q ∉ rs` ready | — | `Rep … (q :: rs)` when `β` (or a trap), else `Rep … rs` and `q` ready; `q`'s key `v` | `opW m o (q :: rs)`, `q`'s key |
| `setIfBetter_in` | `SetIfBetter(o, q, v)`, `q ∈ rs`, `v` decoding to `n` | — | nothing when `kf m q < n`, else `set_in` | as `set_in` |
| `setIfBetter_new` | `SetIfBetter(o, q, v)`, `q ∉ rs` ready | — | `set_new` | as `set_new` |
| `dealloc_spec` | `Dealloc(o)` | — | `Rep … []` with no block (`elems = NULL`, `max = 0`); every row of `rs` ready | `opW m o rs` (the block freed) |

`BheapModel.reheap_heap` (`BheapReheapModel.lean`): a heap under the old keys
with one position's key changed is a heap under the new ones after `Upheap`
from it and `Downheap` if that did not move it, of the same elements.
`Init` and `Uninit` are not generated (`docs/DIVERGENCE.md` §4.16).

## `Ptrary` (`Amcc.Gen.PtraryC`, `Amcc/Gen/PtraryC.lean` … `PtraryProof.lean`, card `ptrary`)

Proved once, for every field (`t : PtraryC.Pa`: its `FieldCtx` and whether it
is `unique:Y`, `t.uniq`); a schema's Lean file states each one for each of
its `Ptrary` fields, with `decide` for `t.Valid` (the flag's name and the
owner's three are distinct), `rfl` lookups, and `rfl` for `t.uniq`.

`t.Rep m o A` — memory `m` holds the rows `A`, **in order**, at owner `o`:
`<f>_n = |A|`, `<f>_max = mx ≤ 2^30`, `<f>_elems` `NULL` (`mx = 0`) or a block
of `mx` pointers whose first `|A|` are `A` (`Arr`); with `unique:Y`, `A` has
no duplicates, every row's `<xf>_in` is `true`, and the owner and the
rows are separate (`SepOn o A`). A `unique:N` array reads nothing of its
rows, and a row may be in it more than once. `opW m o S`: the owner's three
fields, the flags of the rows `S`, and the block.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `insert_spec` | `Insert(o, q)`; `unique:Y`: `q`'s flag `false`, `SepOn o (q :: A)` | — | `Rep … (A ++ [q])`; with `max ≥ |A| + 1` before, `max` unchanged | `opW m o (· = q)` (a new block is fresh); or a trap when the growth it needs is refused, only when `max < |A| + 1` |
| `insert_reserved` | as above, `max = mx`, `|A| + 1 ≤ mx` | — | `Rep … (A ++ [q])`, `max` unchanged | as above; **never traps** |
| `insert_in` | `Insert(o, q)`, `unique:Y`, `q`'s flag `true` | — | unchanged | nothing |
| `insertMaybe_spec` | `InsertMaybe(o, q)`, `unique:Y`, as `insert_spec` | `true` | as `Insert` | as `Insert`, or its trap |
| `insertMaybe_in` | `InsertMaybe(o, q)`, `q`'s flag `true` | `false` | unchanged | nothing |
| `scanInsertMaybe_spec` | `ScanInsertMaybe(o, q)`, `unique:N`, `q ∉ A` | `true` | as `Insert` | as `Insert`, or its trap |
| `scanInsertMaybe_in` | `ScanInsertMaybe(o, q)`, `q ∈ A` | `false` | unchanged | nothing |
| `remove_spec` | `Remove(o, q)`; `unique:Y`: `q ∈ A` | — | `Rep … (A.filter (· != q))`; `unique:Y`: `q`'s flag `false`; `elems`, `max` unchanged | `opW m o (· = q)`; never traps |
| `remove_erase` | `Remove(o, q)`, `unique:Y`, `q ∈ A` | — | `Rep … (A.erase q)`, `q`'s flag `false` | as above |
| `remove_out` | `Remove(o, q)`, `unique:Y`, `q`'s flag `false` | — | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)` | — | `Rep … []`; `unique:Y`: every row of `A` has its flag `false` | `opW m o (· ∈ A)` |
| `reserve_spec` | `Reserve(o, r)`, `|A| + r ≤ 2^29` | — | `Rep … A`; `max ≥ |A| + 1` when `r > 0`; memory unchanged when `max ≥ |A| + r` before | the owner's fields and the old block (a new block is fresh); or a trap when the allocator refuses, only when `max < |A| + r` |
| `find_spec` | `Find(o, i)` | `encPtr A[i]?` (`NULL` past the last) | unchanged | nothing |
| `qFind_spec` | `qFind(o, i)`, `i < |A|` | `A[i]` | unchanged | nothing |
| `qLast_spec` | `qLast(o)`, `A ≠ []` | `A.getLast` | unchanged | nothing |
| `n_spec`, `emptyQ_spec` | `N(o)`, `EmptyQ(o)` | `|A|`, `A.isEmpty` | unchanged | nothing |
| `inAryQ_spec` | `InAryQ(q)`, `unique:Y` | `q`'s flag | unchanged | nothing |
| `rep_zero` | — | — | the owner's zeros (`Empty.taryZ`) are `Rep … []`: a new row's array is empty | — |
| `rep_frame` | — | — | `Rep … A` depends only on `repFp`: the owner's three, the rows' flags, the block | — |

Hypotheses: `t.Valid`, the lookups, `OwnerAt t.c o`, `t.Rep m o A`; for
`Insert`, `InsertMaybe`, `ScanInsertMaybe` and `Reserve`, `m.Fresh` and room
below `2^29`. `Reserve` is `Bheap`'s code: one doubling, to `max(2·max, 4)`.
A `Ptrary` is not a view index: clients call it directly. Under an xref,
and heap-like: the next section (card `ptrary-rest`).

### `Ptrary` under an xref, and heap-like (card `ptrary-rest`)

**xref.** `Xref.ptraryIx t p hv (hu : t.uniq = true) hlkI hlkR hlkD :
IxSpec p t.c` (`Amcc/Gen/XrefIx.lean`): a `unique:Y` array as an xref
index. The view is the rows in order; `XrefMaybe` calls `Insert` (as
`amc`'s does), `ins v q = v ++ [q]`; `Unxref` calls `Remove`, `del v q =
v.erase q`; a ready row has its flag (`<xf>_in`) clear; every row fits;
`Ok o v q`: `SepOn o (q :: v)` and `|v| + 1 ≤ 2^29`. So `xrefMaybe_spec`,
`unxref_spec` and the pool's `Delete` cover an element with `Ptrary`
indexes. An xref over a `unique:N` array is rejected (no flag on the row).

**Heap-like** (`heaplike:Y`, `t : PtraryC.Ph`, `Amcc/Gen/PtraryHeap.lean`,
`PtraryH.lean`, `PtraryHRem.lean`, `PtraryHIns.lean`). The row keeps the
flag `<xf>_in` and its position `<xf>_idx : u32`. `t.Rep m o A`: `t.pa.Rep m
o A` (`unique:Y`'s, `t.pa = ⟨t.c, true⟩`) and every `A[i]`'s `idx` is `i`.
`t.opW m o S`: `Pa.opW` and the `idx` of the rows `S`. `hdel A q =
(A.set (A.idxOf q) A.getLast).dropLast`: the last row into `q`'s slot.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `insert_spec` | `Insert(o, q)`, `q`'s flag `false`, its `idx` readable, `SepOn o (q :: A)` | — | `Rep … (A ++ [q])` | `opW m o (· = q)`; or a trap, only when `max < |A| + 1` |
| `insert_in` | `Insert(o, q)`, flag `true` | — | unchanged | nothing |
| `insertMaybe_spec`, `insertMaybe_in` | `InsertMaybe(o, q)` | `true` / `false` | as `Insert` / unchanged | as `Insert` |
| `remove_spec` | `Remove(o, q)`, `q ∈ A` | — | `Rep … (hdel A q)`; `q`'s flag `false`, `idx` readable | `opW m o (· ∈ A)` (the count, the block, `q`'s flag, the moved row's `idx`) |
| `remove_out` | `Remove(o, q)`, flag `false` | — | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)` | — | `Rep … []`, every row's flag `false` | `opW m o (· ∈ A)` |
| `first_spec`, `last_spec` | `First(o)`, `Last(o)` | `encPtr A.head?`, `encPtr A.getLast?` | unchanged | nothing |
| `removeFirst_spec`, `removeLast_spec` | `RemoveFirst(o)`, `RemoveLast(o)` | `NULL` for `[]`; else `A.head?` / `A.getLast?`'s row | that row removed as `remove_spec` (`hdel_last`: the last is `A.dropLast`) | as `Remove` |
| `reserve_spec` | `Reserve(o, r)` | — | as `Pa.reserve_spec`, on `Ph.Rep` | `opW m o (fun _ => False)` |
| `rep_zero`, `rep_frame` | — | — | zeros are `Rep … []`; `Rep` reads `repFp` (`Pa.repFp` and the rows' `idx`) | — |

`Find`, `qFind`, `qLast`, `N`, `EmptyQ`, `InAryQ` are `unique:Y`'s, stated
at `t.pa` through `rep_pa`. `Xref.ptraryHIx`: the heap-like array as an xref
index (`del := hdel`, a ready row: flag clear, `idx` readable). Not
generated: `Getary` (an `aryptr` of pointers; CSubset's span is of bytes),
`Uninit` (no destructors); the cursors are card `cursors`'s, `Cascdel` card
`cascdel`'s.

## `Tary` (`Amcc.Gen.Tary`, `Amcc/Gen/TaryC.lean`, `TaryGrow.lean`, `TaryWrite.lean`)

Proved once, for every field (`c : FieldCtx`, `structs` the program's
structs); a schema's Lean file states each one for each of its `Tary` fields,
with `decide` for `Tpool.ZOk` (the element's clearing writes are disjoint and
agree with its zero) and `rfl` lookups.

A row is what it holds: `leaves m q`, the values at the element's leaf paths
(`Tpool.Zw`: every scalar and pointer, inline arrays unrolled), in order. That
is the view a client reads through the pointer `Find` returns, and what
growth preserves (it copies leaf by leaf). `RepB c structs m o B mx es` —
memory `m` holds the rows `es` at owner `o`: `<f>_n = |es|`, `<f>_max = mx ≤
2^30`, `<f>_elems` `NULL` (`B = none`, `mx = 0`) or block `b` (`B = some b`)
holding `mx` elements with readable leaves, element `i < |es|` being `es[i]`.
`atV B i`: element `i` of the block. `zrow`: a cleared row (every leaf zero).
`opW m o`: the owner's three fields, and the block it held (whole).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `alloc_spec` | `Alloc(o)`, `|es| < 2^29` | `atV B' |es|` (the new last row) | `RepB … B' mx' (es ++ [zrow])`, `mx ≤ mx'`; with room (`|es| < mx`) `B' = B`, `mx' = mx` | `opW m o` (a new block is fresh); a trap only when full (`mx ≤ |es|`) and the allocator refuses |
| `alloc_room` | `Alloc(o)`, `|es| < mx` | `atV B |es|` | `RepB … B mx (es ++ [zrow])` | `opW m o`; never traps |
| `reserve_spec` | `Reserve(o, k)`, `|es| + k ≤ 2^29` | — | `RepB … B' mx' es`, `|es| + k ≤ mx'`; nothing changes when it already fits | `opW m o`; a trap when growth is refused |
| `absReserve_spec` | `AbsReserve(o, n)`, `n ≤ 2^29` | — | as `Reserve`, with `n ≤ mx'` | as `Reserve` |
| `absReserveMaybe_spec` | `AbsReserveMaybe(o, n)`, `n ≤ 2^29` *(AMCC addition)* | `true` on room or grant, `false` on refusal | `true`: `RepB … B' mx' es`, `n ≤ mx'`; `false`: unchanged | `opW m o`; **never traps** |
| `release_spec` | `Release(o)` *(AMCC addition)* | — | `RepB … none 0 []` (frees the backing block when allocated) | `opW m o`; **never traps** |
| `find_spec` | `Find(o, i)` | `atV B i` when `i < |es|` (its row is `es[i]`: `RepB.atV_row`), else `NULL` | unchanged | nothing |
| `qFind_spec` | `qFind(o, i)`, `i < |es|` | `atV B i` | unchanged | nothing |
| `n_spec` | `N(o)` | `|es|` | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)` | — | `RepB … B mx []` (the block stays for reuse) | `<f>_n` only |
| `wrP_row` | a write of leaf field `f` of row `i < |es|` through `Find`'s pointer (`wrP m (elemP b i) f v`) | — | `RepB … (some b) mx (es.set i (setLeaf es[i] f v))`: row `i` with `f` set to `v`, every other row unchanged | that field alone |
| `rep_reads` | — | — | `RepB … B mx es` depends only on `repFp o B mx`: the owner's three fields, the `mx` elements and their leaves | — |
| `RepB.row_frame` | any change keeping the owner's fields and the other elements, row `i` still readable | — | `RepB … (es.set i (leaves m' (elemP b i)))` | — |

Hypotheses: `OwnerAt c o`, `RepB`, the lookups; for growth `m.Fresh` and
`ZOk`. Growth moves the elements (a pointer into a `Tary` does not survive an
`Alloc` that grows), as `amc`'s does; `AbsReserve` grows to `max(2·max, n,
4)` by allocate, copy, free.

### The rest of `Tary` (card `tary-rest`; `TaryRest.lean`, `TaryAllocN.lean`, `TaryShift.lean`, `TaryCopy.lean`)

Each built on the core's calls (`Reserve`, `Alloc` with room, `Find`) and
two steps: `copy_row` (an element's leaves copied from a source apart from
it: the row becomes what the source holds) and `zero_row` (the row becomes
`zrow`). `amc`'s `aryptr` results are the first inserted element's pointer;
the length is the argument. Trap 6 (`trapBadIndex`): a position past the end.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `emptyQ_spec` | `EmptyQ(o)` | `|es| = 0` | unchanged | nothing |
| `max_spec` | `Max(o)` | `mx` | unchanged | nothing |
| `last_spec` | `Last(o)` | `NULL` when empty, else `atV B (|es|-1)` | unchanged | nothing |
| `qLast_spec` | `qLast(o)`, `es ≠ []` | `atV B (|es|-1)` | unchanged | nothing |
| `removeLast_spec` | `RemoveLast(o)` | — | `RepB … B mx es.dropLast` | `<f>_n` only |
| `remove_spec` | `Remove(o, i)` | — | `RepB … B mx (es.eraseIdx i)` (unchanged when `i ≥ |es|`) | `opW m o` |
| `allocN_spec` | `AllocN(o, k)`, `|es| + k ≤ 2^29` | `NULL` when `k = 0`, else `atV B' |es|` | `RepB … B' mx' (es ++ replicate k zrow)` | `opW m o`, a new block fresh; a trap only when growth is needed and refused |
| `allocNVal_spec` | `AllocNVal(o, k, q)`, `q` readable, its root neither the owner's nor the block's | as `AllocN` | `es ++ replicate k (leaves m q)` | as `AllocN` |
| `allocNAt_spec` | `AllocNAt(o, k, at)` | `NULL` when `k = 0 ∧ at = |es|`, else `atV B' at` | `es.take at ++ replicate k zrow ++ es.drop at` | as `AllocN`; a trap also when `at > |es|` |
| `allocAt_spec` | `AllocAt(o, at)`, `|es| < 2^29` | `atV B' at` | `es.take at ++ [zrow] ++ es.drop at` | as `AllocNAt` |
| `setary_spec` | `Setary(o, r)`, row-owned, `RepB m r Br mxr esr`, `SepT o B r Br` (roots and blocks apart), `|esr| ≤ 2^29` | — | `RepB … B' mx' esr`; `r`'s array unchanged | `opW m o`; a trap only when growth is refused |
| `setary_self` | `Setary(o, o)`, row-owned | — | `RepB … B mx []` (`RemoveAll` runs first, as in `amc`) | `<f>_n` only |

Not generated: `Init` (zero is empty), `Uninit` (no destructors),
`RowidFind` (reflection), `AssignAryptr`, `CtorAryptr` (C++ members),
`rowid_Get` (pointer difference); `Getary`, `Addary`, `Insary`, `Setary2`
wait for a span of elements (card `elem-span`), `Eq`, `Cmp` for `dmmeta.ccmp`
(card `ccmp`), `Print`, `ReadStrptrMaybe` for the element's ssim functions
(card `tary-ssim`), `curs` for card `cursors`.

### Element spans (card `tier3-last`; `TarySpan.lean`)

`amc`'s `aryptr<E>` as two values: a pointer to an element array
(`E (*)[…]`, the type of `<f>_elems`) and a `u32` count. `Getary` returns
the owner's block; with `N()` it is a source for another array.
`Src m br esr`: block `br` holds the rows `esr` at its first positions;
`SrcV m o rv esr`: `rv` is `NULL` with `esr = []`, or such a block apart from
the owner `o` (`RepB.srcV`: another owner's array, by `Getary`). Each
function leaves the source as it was. Trap 8 (`trapAlias`): a non-empty
source that is the array's own block.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `getary_spec` | `Getary(o)` | `blkV B` (`NULL` before the first growth) | unchanged | nothing |
| `addary_spec` | `Addary(o, rv, |esr|)`, `SrcV m o rv esr`, `esr = [] ∨ rv ≠ blkV B`, `|es| + |esr| ≤ 2^29` | `NULL` when `esr = []`, else `atV B' |es|` | `RepB … B' mx' (es ++ esr)` | as `AllocN` |
| `addary_alias` | `Addary(o, blkV B, k)`, `k > 0` | trap | — | — |
| `insary_spec` | `Insary(o, rv, |esr|, at)`, as `Addary` | — | `es.take at ++ esr ++ es.drop at` | as `AllocNAt`; a trap also when `at > |es|` |
| `insary_alias` | `Insary(o, blkV B, k, at)`, `k > 0` | trap | — | — |
| `setary2_spec` | `Setary2(o, rv, |esr|)`, row-owned, as `Addary`, `|esr| ≤ 2^29` | — | `RepB … B' mx' esr` | `opW m o`; a trap only when growth is refused |
| `setary2_alias` | `Setary2(o, blkV B, k)`, row-owned, `k > 0` | trap | — | — |

Steps: `fill_loop` (the copy loop of `Addary` and `Insary`), `Src.keep`,
`Src.blk`, `Src.opW`. Not generated (card `tier3-last`): `Eq`, `Cmp`
(`dmmeta.ccmp`).

## `Lary` (`Amcc.Gen.Lary`, `Amcc/Gen/LaryC.lean`, `LaryRemove.lean`, `LaryAlloc.lean`; card `lary`)

`amc`'s pool with permanent pointers: level `k` is a block of `2^k`
elements, row `i` is element `off i = i + 1 - 2^(lev i)` of level
`lev i = log2 (i+1)`, and a level never moves. Proved once, for every field
(`c`, `structs`); a schema's Lean file states each for each of its `Lary`
fields (`decide` for `Tpool.ZOk`, `rfl` lookups).

A row is its leaves (`Tary.Row`, `Tary.leaves`), as for `Tary`.
`RepL c structs m o Ls es`: `Ls[k]` is level `k`'s block (`|Ls| ≤ 31`),
`<f>_lary[k]` reads it and `NULL` past `|Ls|`; each level holds `2^k`
elements with readable leaves, apart from the owner and from each other;
`<f>_n = |es| ≤ 2^31 - 1`; row `i` is `es[i]`. `atL Ls i`: row `i`'s address
(`RepL.atL_row`). `opW c o`: the owner's `n` and level pointers.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `n_spec` | `N(o)` | `|es|` | unchanged | nothing |
| `emptyQ_spec` | `EmptyQ(o)` | `|es| = 0` | unchanged | nothing |
| `qFind_spec` | `qFind(o, i)`, `i < |es|` | `atL Ls i` | unchanged | nothing |
| `find_spec` | `Find(o, i)` | `atL Ls i` when `i < |es|`, else `NULL` | unchanged | nothing |
| `last_spec` | `Last(o)` | `NULL` when empty, else `atL Ls (|es| - 1)` | unchanged | nothing |
| `allocMem_spec` | `AllocMem(o)`, `m.Fresh` | `AllocPost`: `NULL` only at `2^31 - 1` rows or when the new row's level had to be allocated and was refused; else `atL Ls' |es|` | `RepL … Ls' (es ++ [r])`, `r` what the slot held; `Ls' = Ls` or `Ls ++ [m.next]` (earlier rows keep their addresses) | `opW c o` |
| `allocMaybe_spec` | `AllocMaybe(o)` | as `AllocMem` (`AllocMaybePost`) | the new row is `zrow` | `opW c o` and the new row's leaves |
| `alloc_spec` | `Alloc(o)` | a trap exactly where `AllocMaybe` returns `NULL`; else as `AllocMaybe` | | |
| `removeLast_spec` | `RemoveLast(o)`, no xrefs | — | `RepL … Ls es.dropLast` | `<f>_n` only |
| `removeLast_after` | `RemoveLast(o)`, xrefs, `es` not empty | from whatever `<E>_Unxref(atL Ls (|es|-1))` left (`RepL m1 … es1`, `|es1| = |es|`) | `RepL … Ls es1.dropLast` | `<f>_n`, after the `Unxref` |
| `removeLast_empty` | `RemoveLast(o)`, xrefs, empty | — | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)`, no xrefs | — | `RepL … Ls []` (levels stay for reuse) | `<f>_n` only |
| `removeAll_after` | `RemoveAll(o)`, xrefs | given that `Unxref` on the last row of any non-empty array returns with as many rows | `RepL … Ls []` | — |
| `rep_reads` | — | — | `RepL` depends only on `<f>_n`, the level pointers and the level blocks | — |

Hypotheses: `OwnerAt c o`, `RepL`, the lookups; for `AllocMem` and the
others that allocate `m.Fresh` and `ZOk`. No view yet (card `lary-view`).

## `Inlary` of a ctype (`Amcc.Gen.Inlary`, `Amcc/Gen/InlaryProof.lean`)

Proved once, for every field (`min = max = N`). `elemP o f i`: element `i` of
the inline array `f` on the object at `o` (the owner's path with `.f[i]`).

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `n_spec` | `N()` | `N` | unchanged |
| `find_spec` | `Find(o, i)`, the array readable with `N` elements | `elemP o f i` when `i < N`, else `NULL` | unchanged |
| `qFind_spec` | `qFind(o, i)`, `i < N` | `elemP o f i` | unchanged |

**The elements are disjoint.** `elem_disj`: no path below element `i`
overlaps a path below element `j ≠ i`. An element is an ordinary owner, so an
index inside it has its call specifications at owner `elemP o f i` with no
change, and `frame_elems` is the frame law between elements, proved once over
any index's `Xref.IxSpec` from its footprint by name: a change of memory that
writes only what an operation of the index at element `i` writes keeps the
same index's `Rep` at element `j ≠ i`, when the rows written at `i` are apart
from element `j`'s, no row is inside the array, and the two own different
blocks. `insert_keeps`, `remove_keeps`: the index's insert and remove at
element `i` keep element `j`'s view. A schema's Lean file states these for
every index inside its `Inlary` elements (`<Owner>_<f>_<Index>_insertKeeps`,
`…_removeKeeps`), so a client treats `owner.arr[i].tree` as a field indexed
by `i` — two symmetric halves in an `Inlary` of 2 never disturb each other.

### `Inlary`: `Max`, and the counted form (`Amcc/Gen/InlaryVar.lean`, `InlaryVarProof.lean`; card `inlary-rest`)

`Max()` returns the room `max` for both forms (`max_spec`). With `min = 0 <
max` (`amc`'s pool form) the field is counted: the room `E f[max]` as above,
and `<f>_n` on the owner. The model is the count; the live elements are
`elemP o f i`, `i < n`, each an ordinary owner as above (`elem_disj` and the
inner indexes' laws are stated for it too). `0 < min < max` is rejected.

`RepN c bound m o n`: `<f>_n` reads `n`, `n ≤ max < 2^31`; it reads that field
only (`repN_reads`). `ArrOk c bound m o`: every element of the room is
readable — what taking an element's address needs, kept out of `RepN`.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `max_spec` | `Max()` | `max` | unchanged | nothing |
| `nV_spec` | `N(o)` | `n` | unchanged | nothing |
| `emptyQ_spec` | `EmptyQ(o)` | `n = 0` | unchanged | nothing |
| `findV_spec` | `Find(o, i)`, `ArrOk` | `elemP o f i` when `i < n`, else `NULL` | unchanged | nothing |
| `qFind_spec` | `qFind(o, i)`, `i < max` | `elemP o f i` | unchanged | nothing |
| `rowidGet_spec` | `rowid_Get(o, elemP o f k)`, `k < max`, `ArrOk` | `k` | unchanged | nothing |
| `allocMem_spec` | `AllocMem(o)`, `ArrOk` | `NULL` when `n = max`; else `elemP o f n` | `RepN … (n+1)`, `ArrOk` | `<f>_n` only |
| `allocMaybe_spec` | `AllocMaybe(o)`, `ArrOk`, element `n`'s leaves readable | as `AllocMem` (`AllocMaybePost`) | the new element's leaves are `Tary.zrow` | `<f>_n` and those leaves |
| `alloc_spec` | `Alloc(o)` | a trap exactly when `n = max`; else as `AllocMaybe` | | |
| `removeLast_spec` | `RemoveLast(o)`, no xrefs | — | `RepN … (n-1)` | `<f>_n` only |
| `removeLast_after` | `RemoveLast(o)`, xrefs, `n > 0`, `ArrOk` | from whatever `<E>_Unxref(elemP o f (n-1))` left (`RepN m1 … n`) | `RepN … (n-1)` | `<f>_n`, after the `Unxref` |
| `removeLast_empty` | `RemoveLast(o)`, xrefs, `n = 0` | — | unchanged | nothing |
| `removeAll_spec` | `RemoveAll(o)`, no xrefs | — | `RepN … 0` | `<f>_n` only |
| `removeAll_after` | `RemoveAll(o)`, xrefs | given that `Unxref` on the last element keeps `RepN` and `ArrOk` | `RepN … 0`, `ArrOk` | — |

Hypotheses: `OwnerAt c o`, `RepN`, the lookups; `ZOk` for `AllocMaybe` and
`Alloc`. No view (card `inlary-view`); a counted `Inlary`'s emptiness inside
a new `Tpool` row is not stated.

## `Ptr` (`Amcc.Gen.Ptr`, `Amcc/Gen/PtrProof.lean`)

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `get_spec` | `Get(o)` | the field's value | unchanged | nothing |
| `set_spec` | `Set(o, v)` | — | `wrP m o f v` | the field alone (`set_writes`) |
| `get_set` | `Get(o)` after `Set(o, v)` | `v` | unchanged | nothing |

No ownership and no xref, as `amc`'s `Ptr`.

### `Ptr` under an xref (card `tier3-small`, `Amcc/Gen/PtrIx.lean`)

A `Ptr` with a `dmmeta.xref` also gets `InsertMaybe(o, row)` and
`Remove(o, row)`, and the row a flag `$xfname_in`. `Rep c m o v`: the field
reads `NULL` for `v = []`, `q` for `v = [q]` (flag set, `Sep o q`).

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `insertMaybe_ok` | `InsertMaybe(o, q)`, the field `NULL` or `q`, `Sep o q` | `true` | the field `q`, `q`'s flag set (two `wrP`s) |
| `insertMaybe_full` | `InsertMaybe(o, q)`, the field `r ≠ q` | `false` | unchanged |
| `remove_hit` | `Remove(o, q)`, the field `q`, `Sep o q` | — | the field `NULL`, `q`'s flag clear |
| `remove_miss` | `Remove(o, q)`, the field `NULL` or `r ≠ q` | — | unchanged |
| `Xref.ptrIx` | the `IxSpec` (`Ok`: the view `[]` and `Sep o q`) | | |
| `Cascdel.ptr_after` | `Cascdel(o)` | — | from `Delete`'s answer on the row, `I m' []` |

`Valid c` (the flag is not the field) is decided per schema.

## `Bitfld` (`Amcc.Gen.Bitfld`, `Amcc/Gen/Bitfld.lean`, `BitfldProof.lean`; card `tier3-small`)

`w` bits at `off` inside an unsigned source field `src` of the owner (a
`Bf`: `c`, `src`, `st`, `ft`, `off`, `w`; `Valid` decided per field). On the
source's value `s < 2^bits`: `getN s = (s / 2^off) % 2^w`, `setN s r` the
bits of `s` outside the run and `r % 2^w` inside. `ofN t n` is the value of
type `t` for `n`; a bitfield value is `ofN ft r` with `r < 2^(fbits ft)`.

| Theorem | Statement |
| --- | --- |
| `get_spec` | the source reads `ofN st s` → `Get(o)` returns `ofN ft (getN s)`, memory unchanged |
| `set_spec` | → `Set(o, ofN ft r)` returns with `wrP m o src (ofN st (setN s r))` |
| `set_writes` | `Set`'s footprint is the source field |
| `get_set` | after `Set(o, r)`, `Get(o)` returns `ofN ft (r % 2^w)` |
| `getN_setN`, `setN_getN`, `setN_lt`, `getN_setN_apart` | the run reads back; writing what was read is the identity; the value stays in range; a run apart is unchanged |

## `Smallstr` (`Amcc.Gen.Smallstr`, `Amcc/Gen/SmallstrProof.lean`)

An `rpascal` field `f` of capacity `N` on ctype `C`: the array
`uint8_t f[N+1]` and the count byte `n_f`, both on the row. Proved once, for
every owner, field and `N ≤ 255`; a schema's Lean file states each theorem
for each `rpascal` field, as `Generated.<stem>.<C>_<f>_<Name>`. Padded
strings are storage only (`docs/DIVERGENCE.md` §3.8).

`Rep f N m o v` — the row at path `o` holds the string `v : List UInt8`: the
array is `N + 1` bytes `bs`, the count `k` is at most `N`, and
`v = bs.take k` (`absRpascal`, `RpascalInv` in `Templates/Smallstr.lean`).
`Foot o f`: the row's `f` and `n_f`. `addM N v c` is `v ++ [c]` when
`v.length < N`, else `v`.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `init_spec` | `Init(o)`, `n_f` readable | — | `wrP m o n_f 0` | `n_f` (`init_writes`) |
| `init_rep` | — | — | after `Init`, `Rep … []` from any `N + 1` bytes | — |
| `n_spec` | `N(o)` | `v.length` (as `u8`) | unchanged | nothing |
| `max_spec` | `Max()` | `N` (as `u32`) | unchanged | nothing |
| `add_room` | `Add(o, c)`, `v.length < N` | — | `Rep … (v ++ [c])` | `f`, `n_f` |
| `add_full` | `Add(o, c)`, `v.length = N` | — | memory unchanged | nothing |
| `add_spec` | `Add(o, c)` | — | `Rep … (addM N v c)` | `f`, `n_f` |

Laws and requirement properties (counts in `Nat`):

| Theorem | Says |
| --- | --- |
| `n_init` | `N` after `Init` returns 0 |
| `n_add` | `N` after `Add` below `N` returns `v.length + 1` |
| `n_le_max` | `N` returns `v.length`, `Max` returns `N`, and `v.length ≤ N` |
| `add_full` | `Add` on a full string changes nothing |
| `add_keeps_prefix` | `Add` leaves the first `v.length` bytes of the array as they were, room or full |

Hypotheses: the program's function under each name is the template's
(`lookupFun`), `N < 256` (the checker's ceiling; the schema file discharges
it by `decide`), and `Rep f N m o v`. There is no view-level rule: the
database view models scalar fields only.

### `Smallstr` span functions (`Amcc/Gen/SmallstrStrptr.lean`, card `smallstr-strptr`)

`Getary(row)` returns `amcc_span`; `SetStrptr(row, s)` and `AddStrptr(row, s)`
take one (`csubset-bytespan`). `SpanRep m P off len s`: the span
`.span P off len` reads the bytes `s` in `m` (the `u8` array at `P` holds
`src`, `off + len ≤ |src|`, `len < 2^32`, `s = (src.drop off).take len`).
`setM N s = s.take N`, `addStrM N v s = (v ++ s).take N`.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `getary_spec` | `Getary(o)` | `.span (fldPath o f) 0 v.length` | unchanged | nothing |
| `getary_rep` | — | — | that span reads `v` (`SpanRep`) | — |
| `setStrptr_spec` | `SetStrptr(o, s)`, any source | — | `Rep … (setM N s)` | `f`, `n_f` |
| `addStrptr_spec` | `AddStrptr(o, s)`, a source in the row's `f` within or past the value | — | `Rep … (addStrM N v s)` | `f`, `n_f` |

Requirement properties (lengths in `Nat`) and the aliasing cases:

| Theorem | Says |
| --- | --- |
| `getary_value` | `Getary` returns a span of length `v.length` whose byte `i` is `v[i]` |
| `setStrptr_value` | after `SetStrptr(s)` the value is a prefix of `s` of length `min s.length N` |
| `addStrptr_value` | after `AddStrptr(s)` the value extends `v`, is a prefix of `v ++ s`, length `min (v.length + s.length) N` |
| `setStrptr_src` | a source apart from the row's `f` reads the same bytes after `SetStrptr` |
| `addStrptr_src` | the source reads the same bytes after `AddStrptr`, the row's own value included |
| `addStrptr_keeps_prefix` | `AddStrptr` leaves the first `v.length` bytes of the array as they were |
| `setStrptr_self` | `SetStrptr` from bytes `a … a + b - 1` of its own value makes the value `(v.drop a).take b` |
| `setStrptr_getary` | `SetStrptr(Getary())` leaves the value `v` |
| `addStrptr_self` | `AddStrptr` from a part of its own value appends it, clipped, and the part reads as before |

Hypotheses: as for the four above (`lookupFun`, `N < 256`, `Rep f N m o v`),
and `SpanRep` for the source. `AddStrptr` from its own array straddling the
count is not specified (`docs/DIVERGENCE.md` §3.9).

## `Varlen` (`Amcc.Gen.Varlen`, `Amcc/Gen/VarlenProof.lean`, card `varlen`)

A byte tail `f` of capacity `K` on `C`: `uint8_t f[K]` and `uint32_t n_f` on
the row (`docs/DIVERGENCE.md` §3.11). `Rep f K m o v`: the array is `K`
bytes, the count is `|v| ≤ K`, the first `|v|` bytes are `v`.
`readM K v s = if |s| ≤ K then s else v`. `SpanRep` is `Smallstr`'s.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `init_spec`, `init_rep` | `Init(o)` | — | `Rep … []` (any `K` bytes, a readable count) | `n_f` (`init_writes`) |
| `n_spec` | `N(o)` | `.u32 v.length` | unchanged | nothing |
| `addr_spec` | `Addr(o)`, `0 < K` | `.ptr (elemP o f 0)` | unchanged | nothing |
| `getary_spec`, `getary_rep` | `Getary(o)` | `.span (fldPath o f) 0 v.length`, reading `v` | unchanged | nothing |
| `readStrptr_spec` | `ReadStrptrMaybe(o, s)`, any source | `.bool (decide (s.length ≤ K))` | `Rep … (readM K v s)` | `f`, `n_f` |

Laws and requirement properties:

| Theorem | Says |
| --- | --- |
| `n_init` | `N` after `Init` is 0 |
| `rep_length_le` | `v.length ≤ K` |
| `readStrptr_getary` | after a successful `ReadStrptrMaybe(s)`, `Getary` returns a span reading `s` |
| `readStrptr_ok` | `s.length ≤ K`: returns `true`, the tail is `s` |
| `readStrptr_long` | `K < s.length`: returns `false`, memory unchanged |
| `readStrptr_src` | a source apart from the row's `f` reads the same bytes after the call |
| `readStrptr_self` | from bytes `a … a + b - 1` of its own tail: the tail becomes `(v.drop a).take b` |

Hypotheses: the function's `lookupFun`, `K < 2^32` (by `decide` per field),
`Rep f K m o v`, and `SpanRep` for the source.

## `Fbuf` (`Amcc.Gen.Fbuf`, `Amcc/Gen/FbufProof.lean`, card `fbuf`)

A buffer `f` of capacity `K` and kind `k` (`Bytebuf`, `Linebuf`) is six
fields on its row (`docs/DIVERGENCE.md` §3.12). `Rep f K k m o v`, with
`v : FB = {bytes, eof, msg}`: the valid bytes `elems[start, end)`, the
end-of-input flag, the current message's length; `MsgOk`: a `Bytebuf`'s
message is a prefix of the bytes, a `Linebuf`'s is the bytes before the
first `'\n'` (`findByte 10`). Every call writes only the six fields (`Foot`).

| Theorem | Call | Result | New value |
| --- | --- | --- | --- |
| `init_spec` | `Init(o)`, any readable state | — | `{[], false, none}` |
| `max_spec` | `Max()` | `.u32 K` | — |
| `n_spec` | `N(o)` | `.u32 bytes.length` | unchanged |
| `removeAll_spec` | `RemoveAll(o)` | — | `{[], eof, none}` |
| `shift_spec` | `Shift(o)` (internal) | — | unchanged, `start = 0` |
| `skipBytes_spec` | `SkipBytes(o, n)` | — | `skipBytesM v n` (`bytes.drop n`, no message) |
| `skipMsg_spec` | `SkipMsg(o)` | — | `skipMsgM k v` (past the message and a line's `'\n'`) |
| `writeAll_spec` | `WriteAll(o, s)`, `s` apart from `f_elems` | `.bool (bytes.length + s.length ≤ K)` | `writeM K v s` |
| `scanMsg_spec` | `ScanMsg(o)` (internal) | — | `scanM k K v` |
| `getMsg_spec` | `GetMsg(o)` | `.bool (getM k K v).msg.isSome` | `getM k K v` |
| `msg_spec` | `Msg(o)` | a span reading `bytes.take (msg.getD 0)` | unchanged |

Laws and requirement properties: `n_le_max`, `rep_msgOk`, `writeAll_n` (after
a write that fits, `N` is the sum), `writeAll_fits` (`true` iff it fits, then
the bytes are `bytes ++ s`, else unchanged), `getMsg_msg` (`Msg` after
`GetMsg` reads the message), and for a `Linebuf`: `getMsg_line` (`true`: the
message has no `'\n'` and one follows it), `getMsg_none_line` (`false`: no
`'\n'` in the bytes), `skipMsg_line` (`GetMsg` then `SkipMsg` leaves the
bytes after the `'\n'`).

Hypotheses: the functions' `lookupFun`s (`WriteAll` needs `Shift`'s, a
`Linebuf`'s `ScanMsg` `span_find_byte`'s), `K < 2^32`, `Rep`, and
`SpanRep` for a source. `WriteAll` is stated at depth `d + 1`, `GetMsg` at
`d + 2` (their callees).

## `xref` (`Amcc.Gen.Xref`, `Amcc/Gen/XrefProof.lean`, `Amcc/Gen/XrefIx.lean`)

Proved once, for every element ctype and any list of indexes over it. An
index enters as an `IxSpec`: its view, `Rep`, what its insert and remove do,
the names it owns (`on`, on the owner), writes (`wn`) and reads (`rn`) on
rows, and `aux`, the blocks it owns besides (a hash's bucket array). A unique
index also offers its `Find`, and `Fit` (no other row has the key). Each
reftype gives its own from its call specifications: `llistIx` (the list of
rows), `rbtreeIx key` (the rows in key order), `thashIx` (the set of rows; a
unique index), `bheapIx` (the set of rows; its block the heap array). A call's index is an `Ix`: the spec with the call's owner
`o`, view `v`, condition value `b` (for `Unxref`, the row's flag) and `via`
value `pv`. A schema's Lean file lists an element's indexes as `<E>_ix` over
those values, proves `staticOkB … = true` by `rfl`, and states both
theorems as `Generated.<stem>.<E>_XrefMaybe` / `<E>_Unxref`.

`staticOkB is D` (decided): the fields are distinct; where two of their
fields can be on one object their names differ (two owners of one ctype, an
owner of the element's ctype and a row, two rows); each insert is the one
the generator calls; call depths fit in `D`; the unique key is the spec's;
every non-root index has a `via`; no index reads or writes a `via`'s name.
`Ix.Live`: under the root or with its `via` set. `Blocked is`: a reachable
condition holds while its `via` is `NULL`. `Dup is m q`: a unique index whose
condition holds has another row with `q`'s key.

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `xrefMaybe_spec` | `E_XrefMaybe(q)`, each condition evaluating to `b`, each `via` reading `pv` | `false` if `Blocked` or `Dup`; else `true`, or a trap when an index's growth is refused | `false`: memory unchanged. `true`: every reachable index's view is `ins v q` where its condition held, `v` elsewhere | the inserts' footprints (`insW`), blocks included |
| `unxref_spec` | `E_Unxref(q)`, each flag `b`, a set flag meaning `q ∈ v` | — | every reachable index's view is `del v q` where the flag was set, `v` elsewhere; every flag clear; every `via` `NULL`; `q` ready to go back into each index it left | the removals' footprints and the `via`s |

Hypotheses beyond the static check: the owners, `q` and the indexes' rows
pairwise the same object or disjoint (`Objs`); objects of different ctypes
are different objects (`Typed`); the indexes' blocks are pairwise distinct
(`AuxApart`); `OwnerAt` and `Rep` for reachable indexes; for `XrefMaybe` a
row ready for each index whose condition holds (`Ready`: for a list, links
readable and flag clear; for a tree, also a decodable node with key
`key q`; for a hash, link and stored hash readable, key decodable; for a
heap, flag clear, `idx` readable, key decodable) with
room (`Ok`), and `m.Fresh`. A readable field is never inside a block of
pointers, so names and blocks never collide; only blocks against blocks need
`AuxApart`, which the inserts keep (a grown block is fresh). All or nothing
is `docs/DIVERGENCE.md` §1. Fact 6 of `docs/ROUND-1.md`; the caller sets the
`via`, as accepted in phase 1.

An index's `remove` leaves the row ready to go in again (`IxSpec.remove`'s
`Ready`): for a list its links `NULL`; for a tree a decodable node, links
`NULL`, key unchanged; for a hash link `NULL`, stored hash and key unchanged;
for a heap `idx` readable, key unchanged; every flag clear.

## `Delete` (`Amcc.Gen.Delete`, `Amcc/Gen/DeleteProof.lean`)

`<Pool>_Delete(row)` is the element's `Unxref`, then the row back on the free
list. `delete_spec` composes the two, once, for every element whose indexes
all have an `IxSpec`; a schema's Lean file states it per pool as
`<Pool>_DeleteX`, with `DelOk` decided (`<Pool>_delOk`: the pool's names are
none of the indexes' or `via`s', and no leaf of the row lies below a field an
index or a `via` writes).

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `delete_spec` | `Delete(o, q)`, `q = rowP b` live in the pool (`b ∈ L`), each flag `b_i` | — | every reachable index's view is `del v q` (the row leaves every index it was in); every flag clear; every `via` `NULL`; `PoolRep … (b :: F) (L.erase b)` (no longer live) | the removals' footprints, the `via`s, `q`'s free link, the pool's head |

Hypotheses: `Unxref`'s; `PoolRep` with `b ∈ L` and the row clearable
(`Tpool.Clearable`: its leaves can be read); the pool's owner the same object
as, or disjoint from, each of the call's objects; no free row is one of the
call's objects. The row stays clearable through `Unxref` because each index
leaves it ready, and `DelOk` says nothing below a written field is lost.

## Zero is empty (`Amcc.Gen.Empty`, `Amcc/Gen/EmptyProof.lean`)

An owner whose index fields hold zero (pointers `NULL`, counts `0`; `ZeroOn
m o fs`, with `fs` the reftype's owner fields and their zeros) represents the
empty index. A pool row is cleared when `AllocMaybe` returns it
(`Tpool.Cleared`, from `allocMaybe_pop` / `allocMaybe_new`), so a new owner
row starts with every index empty, with nothing to prove about
representations.

| Theorem | From | Gives |
| --- | --- | --- |
| `Llist.rep_zero` | `ZeroOn m o (llistZ c)`: `head`, `tail` `NULL`, `n = 0` | `Llist.Rep c m o []` |
| `Tr.rep_zero` | `ZeroOn m o (rbtreeZ t)`: `root`, `head`, `tail` `NULL`, `n = 0` | `t.Rep m o []` (`Rbtree`) |
| `Th.rep_zero` | `ZeroOn m o (thashZ t)`: `buckets_elems` `NULL`, `buckets_n = n = 0` | `t.Rep m o []` (`Thash`) |
| `Bh.rep_zero` | `ZeroOn m o (bheapZ t)`: `elems` `NULL`, `n = max = 0` | `t.Rep m o []` (`Bheap`) |
| `Tary.rep_zero` | `ZeroOn m o (taryZ c)`: `elems` `NULL`, `n = max = 0` | `Tary.RepB c structs m o none 0 []` |
| `cleared_zeroOn` | `Tpool.Cleared c structs m b`, and `ZeroLeaves structs c.elem s fs` (the clearing writes those zeros at steps `s` below the row; decidable) | `ZeroOn m (pathApp (rowP b) s) fs` |

A schema's Lean file states, per pool and per index its row owns,
`<Pool>_new_<Index>`: `Cleared … b` gives that index empty at `rowP b`; and
per `Inlary` of the row and index inside its element,
`<Pool>_new_<Inlary>_<Index>`: empty at `Inlary.elemP (rowP b) g i` for
every `i` below the bound. The `ZeroLeaves` side conditions are decided.

## The span library (`Amcc.Gen.SpanLib`, `Amcc/View/SpanLib.lean`)

Fixed CSubset functions over read-only byte spans (card `span-lib`), in
`SpanLib.defs`; `SpanLib.withLib p` puts the ones `p` calls in front of
`p`'s functions, so the printer prints them. No writes, no allocation, no
calls; every loop is a `forN` over the span's length. Proved once, for any
view `V` and any program `q` holding the function (`lookupFun q "<name>" =
.ok <def>`).

| function (C) | `FunDef` | returns |
| --- | --- | --- |
| `bool span_eq(amcc_span a, amcc_span b)` | `eqDef` | same length and bytes |
| `uint32_t span_find_byte(amcc_span s, uint8_t c)` | `findByteDef` | index of the first `c`, or the length |
| `bool span_parse_u64_ok(amcc_span s)` | `parseU64OkDef` | one or more digits, value < 2^64 |
| `uint64_t span_parse_u64(amcc_span s)` | `parseU64Def` | that value, `0` if not |
| `bool span_parse_i64_ok(amcc_span s)` | `parseI64OkDef` | optional `-`, one or more digits, value in [-2^63, 2^63) |
| `uint64_t span_parse_i64(amcc_span s)` | `parseI64Def` | that value (two's complement), `0` if not |

A parser is two functions because CSubset returns scalars only and every
`u64` is a valid result, so there is no sentinel; a caller writes
`if (span_parse_u64_ok(s)) { v = span_parse_u64(s); … }`.

Call specifications (`Amcc.View.SpanLib`). Hypotheses for a span
`(P, o, n)`: `V.VBytes s P bs` (the array at `P` holds `bs`), `o + n ≤
bs.length`, `n < 2^32`, and `V.Abs m s`. `win bs o n` is the window
`(bs.drop o).take n`. Each call returns memory `m` unchanged.

| Theorem | Call | Result |
| --- | --- | --- |
| `eq_spec` | `span_eq(.span P o n, .span P' o' n')` | `.bool (decide (win bs o n = win bs' o' n'))` |
| `findByte_spec` | `span_find_byte(.span P o n, .u8 c)` | `.u32 (findByte c (win bs o n))` |
| `parseU64Ok_spec` | `span_parse_u64_ok(.span P o n)` | `.bool (parseU64 (win bs o n)).isSome` |
| `parseU64_spec` | `span_parse_u64(.span P o n)` | `.u64 ((parseU64 (win bs o n)).getD 0)` |
| `parseI64Ok_spec` | `span_parse_i64_ok(.span P o n)` | `.bool (parseI64 (win bs o n)).isSome` |
| `parseI64_spec` | `span_parse_i64(.span P o n)` | `.u64 ((parseI64 (win bs o n)).getD 0)` |

The block lemmas behind them (`eq_body`, `findByte_body`, `digitsLoop_body`,
`signDigits_body`) are `V.VExR` judgements, for a client that inlines the
loop.

Requirement properties (`Amcc.Gen.SpanLib`), in `Nat` and `Int`:
`isDigit c` is `48 ≤ c ≤ 57`, `decVal w` the decimal value of `w` in `Nat`,
`toInt64 v` a `u64` read as two's complement.

| Theorem | Says |
| --- | --- |
| `eq_iff` | `span_eq` is true iff same length and `a[i]? = b[i]?` at every index |
| `findByte_le`, `findByte_getElem`, `findByte_first`, `findByte_eq_length` | the index is at most the length; the byte there is `c`; no earlier byte is `c`; it is the length iff `c` is absent |
| `parseU64_eq` | `parseU64 w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c) ∧ decVal w < 2^64 then some (ofNat (decVal w)) else none` |
| `parseU64_some`, `parseU64_none` | on success `v.toNat = decVal w`; failure iff empty, a non-digit, or `2^64 ≤ decVal w` |
| `parseI64_eq` | `(parseI64 w).map toInt64 = i64Req w`: an optional `-` and one or more digits, the signed value in `[-2^63, 2^63)` in `Int` |
| `digits_eq` | the shared loop with limit `L ≥ 9`: one or more digits of value `≤ L` |

## ssim lines (`cfmt`, card `ssim-read`)

A ctype with `dmmeta.cfmt cfmt:<C>.String printfmt:Tuple read:Y print:Y` is
read from and printed as one ssim line `C  f:v  g:w …`. Readable fields:
`Val`/`Pkey` of `u8`, `u32`, `u64`, `i64` (a builtin stored as its two's
complement `u64`), `bool`, and `rpascal` `Smallstr`; other data fields reject
the schema, index and pool fields are skipped. Generated
(`Templates/Ssim.lean`):

| function (C) | does |
| --- | --- |
| `bool C_f_ReadStrptrMaybe(C *row, amcc_span s)` | the value into field `f`; `false`, nothing written, when it is not one of the field's kind |
| `bool C_ReadFieldMaybe(C *row, amcc_span name, amcc_span val)` | the field named `name` reads `val`; `false` for an unknown name |
| `bool C_ReadStrptrMaybe(C *row, amcc_span line)` | the tag, then every field reset to its default, then the attributes in order, stopping at the first that fails |
| `uint32_t C_Print(C *row, uint8_t (*out)[1024])` | the row as one line from `(*out)[0]`, its length returned; `0` (nothing written) when a string holds a byte `amc` would quote |

Library (`Gen/SsimLib.lean`, printed in by `SsimLib.withLib`):
`ssim_skip_ws`, `ssim_find_ws`, `ssim_find_unsafe` (scans of a span),
`ssim_put_u64`, `ssim_put_i64`, `ssim_put_str` (writes into the line).

**The model** (`Gen/SsimModel.lean`): an abstract row is one `Val` per
readable field (`num`, `int`, `bool`, `str`); `readLine tag fs line r` and
`printLine tag fs r` are what the C computes.

**Call specifications**, on memory (no view: the line is a caller's array
anywhere). A row is `RowRep fs m o r` (each field holds its value; a string
by `Smallstr.Rep`); a span `(P, a, n)` reads `win bs a n` with
`readMem m P = some (.arr (bs.map .u8))`, `a + n ≤ bs.length`, `n < 2^32`.

| Theorem | Says |
| --- | --- |
| `SsimProof.readStrptr_spec` | `C_ReadStrptrMaybe(row, line)` returns `(readLine tag fs w r).1`; the row then holds `(readLine …).2`; only the readable fields written (`RowFoot`); the line apart from the row |
| `SsimProof.readFieldMaybe_spec` | `C_ReadFieldMaybe` returns and writes as `attrSet` |
| `SsimProof.readField_spec` | each field reader returns `(readVal k w).isSome`; the field then holds the value, else nothing is written |
| `SsimPrint.print_spec'` | with `maxLine tag fs ≤ |out|`: `C_Print` returns `|l|` and writes `l` from `0` when `printLine tag fs r = some l`, else returns `0`; only the line written |
| `SpanLibMem.*_mspec`, `SsimLibProof.*_mspec`, `SsimPrint.put*_spec` | the library functions on memory |

**Requirement properties** (`Gen/SsimReq.lean`, on the abstract row, in
`Nat`/`Int`), instantiated for every `cfmt` ctype of a schema:

| Theorem | Says |
| --- | --- |
| `read_print` | a valid row printed reads back as itself, whatever the row held before |
| `readVal_num`, `readVal_i64`, `readVal_bool`, `readVal_str` | what a field accepts: one or more digits of value `< 2^w`; an optional `-` and digits in `[-2^63, 2^63)`; `Y N 1 0`; at most `N` quote-safe bytes |
| `readLine_eq`, `tokF_eq` | the line is its whitespace-separated tokens (`tokens`, defined byte by byte): the tag, then `name:value` attributes |
| `read_reject`, `attrOf_none`, `readAttrs_fail` | an attribute without `:`, with an unknown name or a rejected value returns `false`, leaving the defaults and the attributes before it |
| `read_badtag` | a wrong or missing tag returns `false`, row untouched |
| `read_perm` | attributes with distinct names read the same in any order |
| `read_missing` | a field no attribute names holds its default |
| `print_none_iff`, `printLine_len` | the printer refuses exactly the rows with an unsafe string byte; a printed line is at most `maxLine` bytes |

### ssim lines: byte arrays (card `ssim-arrays`)

Two more readable field kinds (`Templates.Ssim.Kind`), both a string in the
line, `f:<bytes>` (`""` when empty), the value `.str w` in the model:

| field | kind | reads | prints |
| --- | --- | --- | --- |
| `Varlen` of `u8`/`char`, capacity `K` | `tail K` | at most `K` quote-safe bytes, by `bool C_f_ReadSsimMaybe(C *row, amcc_span s)` (the tail's `C_f_ReadStrptrMaybe` is `Varlen`'s unchecked setter) | the tail |
| `Inlary` of `u8`/`char`, `min = max = N` | `fixed N` | at most `N` quote-safe bytes, the rest of the array zero, by `C_a_ReadStrptrMaybe` | all `N` bytes |

A tail is `Varlen.Rep` in `RowRep`; a fixed array is its `N` bytes
(`N < 2^32`). The call specifications and requirement properties of `ssim
lines` above are stated for every format and so cover these kinds; new:
`SsimModel.readVal_tail` (as `readVal_str`), `SsimModel.readVal_fixed` (at
most `N` safe bytes, zero-padded to `N`). Rejected in a `cfmt` ctype: an
`Inlary` of other elements, a counted byte `Inlary`, a `Tary` whose element
has a `cfmt` (`docs/DIVERGENCE.md` §4.23).

## `Cascdel` and `Thash.GetOrCreate` (`Amcc.Gen.Cascdel`, `Amcc/Gen/CascdelProof.lean`, card `cascdel`)

`<O>_<f>_Cascdel(parent)` is emitted for an index with a `dmmeta.cascdel`
record (a `Llist`, a chained `Thash`; a `unique:Y` `Ptrary` once an xref over
a `Ptrary` is accepted): every row of the index goes to the element's root
`Tpool`'s `Delete`. What `Delete` does to the rest of the database is
`delete_spec`'s and depends on every index of the element, so each theorem
takes it as a hypothesis on an invariant `I` the client picks (`I m xs`: at
least, the index holds `xs`); a schema's Lean file states it per field as
`<f>_Cascdel`.

| Theorem | Hypothesis on `Delete` (`del`) | Result |
| --- | --- | --- |
| `llist_after` | from `I m (q :: qs)`, `del(q)` returns with `I m' qs` | `Cascdel` returns with `I m' []` (`qs.length < 2^32`) |
| `ptrary_after` | from `I m A`, `A ≠ []`, `del(A.getLast)` returns with `I m' A.dropLast` | `I m' []` |
| `thash_after` | from `I m rs`, `q ∈ rs`, `del(q)` returns with `I m' (rs.erase q)`; and `I` keeps the bucket count, the bucket pointer and the rows' stored hashes as at the call | `I m' []` |

`<O>_<f>_GetOrCreate(key)` is emitted for a chained root `Thash` with a
scalar key, an xref over it, and a root `Tpool` of its element (no `Varlen`
tail), as `amc` emits it whenever the pool and the xref exist. Each case is
stated from its callees' answers, which their own theorems give
(`ThashC.G.find_spec_nu`, `Tpool.alloc_ok`/`alloc_trap`, `Xref.xrefMaybe_spec`,
`Delete.delete_spec`); a schema states the four per field as
`<f>_GetOrCreateFound`, `…Created`, `…Refused`, `…NoMem`.

| Theorem | When | Result |
| --- | --- | --- |
| `getOrCreate_found` | `Find(key)` answers `r` | returns `r`, memory unchanged |
| `getOrCreate_created` | `Find` answers `NULL`, `Alloc` row `q` (its key readable), `XrefMaybe(q)` with the key written returns `true` at `m3` | returns `q` at `m3` |
| `getOrCreate_refused` | as above, `XrefMaybe` returns `false`, then `Delete(q)` | traps, code 7 (`amc`: `vrfy`, `create_error`) |
| `getOrCreate_noMem` | `Find` answers `NULL`, `Alloc` traps | traps with `Alloc`'s code |

### `Bheap.Cascdel` (card `tier3-last`, `Amcc/Gen/CascdelBheap.lean`)

A `Bheap` with a `dmmeta.cascdel` record (and an xref that `Unxref`
reaches) gets `Cascdel`: `n` rounds of `First`, then the pool's `Delete`.

| Theorem | Hypothesis on `Delete` (`del`) | Result |
| --- | --- | --- |
| `bheap_after` | from `I m rs`, `q ∈ rs`, `del(q)` returns with `I m' (rs.erase q)` | `I m' []` |

## Cursors (`Amcc.Gen.Curs`, `Amcc/Gen/CursA.lean`, `CursAI.lean`, `CursL.lean`, `CursT.lean`; card `cursors`)

Every `Llist`, chained `Thash`, `Ptrary`, `Lary`, `Tary`, `Inlary` (of a
ctype) and `Bheap` field gets a cursor struct `<O>_<f>_<k>` and
`<O>_<f>_<k>_Reset(curs, parent)` (no `parent` under the root), `_ValidQ`,
`_Access`, `_Next`, all on a cursor passed by pointer: `k` is `curs`
(and `delcurs` for a `Llist`, `unordcurs` for a `Bheap`). A cursor stands for
the rest of the walk, a list `rest`: `Reset` makes it the whole view,
`ValidQ` is `rest ≠ []`, `Access` its head, `Next` drops the head. The
writing functions state their writes as `CW cp fs m m'`: only the cursor's
fields `fs` changed; the structure is kept when they are apart from what it
reads (`…keeps`). A schema states each per field as `<f>_<k>_<Op>`.

| Cursor | Meaning | Theorems |
| --- | --- | --- |
| array (`Ptrary`, `Lary`, `Tary`, `Inlary`, `Bheap.unordcurs`) | `ACur m cp o v rest`: the owner `o`, an index `i ≤ |v|`, `rest = v.drop i`; `v` the rows (`Ptrary`; `Bheap`: the heap array, a permutation of the set, `Bh.bheap_arr`), the row values (`Lary`, `Tary`: `Access` returns a row whose leaves are the head), the element addresses (`Inlary`, `In.elems`) | generic `aReset_spec`, `aValidQ_spec`, `aValidQ0_spec`, `aAccess_spec`, `aNext_spec`; `Ptr.*`, `PtrH.*`, `Bh.*`, `La.*`, `Ta.*`, `In.*` (`reset`, `validQ`, `access`, `next`, `keeps`) |
| `Llist.curs` | `LCur m cp v rest`: `rest` a suffix of the list, `row` its head | `lReset_spec`, `lValidQ_spec`, `lAccess_spec`, `lNext_spec`, `lkeeps` |
| `Llist.delcurs` | `DCur m cp v rest`: `rest = x :: r`, `r` a suffix of the list, `x ∉ r`, `row = x`, `next = r`'s head (or empty, `row = NULL`); the body may `Remove` the current row (`dcur_erase`: the cursor stands for the same rest on `v.erase x`) | `dReset_spec`, `dValidQ_spec`, `dAccess_spec`, `dNext_spec`, `dcur_erase` |
| `Thash.curs` (`ThashC.G`) | `TCur m cp o rs chs rest`: the chains `chs` (`chs.flatten` a permutation of the set `rs`), a bucket `i`, `rest` a non-empty suffix of chain `i` then the chains after `i`; after `Reset` it is `chs.flatten`. `Next` needs the cursor apart from what the hash reads (`TSep`), which `tkeeps` keeps | `G.tScan_spec` (internal), `G.tReset_spec`, `G.tValidQ_spec`, `G.tAccess_spec`, `G.tNext_spec`, `G.tkeeps` |

## `Atree` as `Rbtree`, the rest of the tree's API, `Charset` (card `tier4`; `Amcc/Gen/RbtreeRest.lean`, `CharsetProof.lean`)

An `Atree` field is generated as an `Rbtree` (`Gen.atreeAsRbtree`,
`docs/DIVERGENCE.md` §4.26): its functions, fields and theorems are the
`Rbtree`'s, and the "not proved" `Atree` row of the round-1 table above is
superseded. Every `Rbtree` (so every `Atree`) also gets these, on
`t.Rep m o zs` as in the `Rbtree` section:

| Theorem | Call | Result | New state | Writes |
| --- | --- | --- | --- | --- |
| `rep_elemLt` | `ElemLt(a, b)`, `a, b ∈ zs` | `keyOf a < keyOf b` | unchanged | nothing |
| `rep_removeFirst` | `RemoveFirst(o)` | `zs.head?` | `Rep … zs.tail`; the head's flag clear, still a node, its list links `NULL` | `sideFp o zs` |
| `rep_lastLt` | `LastLt(o, kv)`, `kv` a key of value `k` | the last row of key `< k` (`(zs.filter (key · < k)).getLast?`), or `NULL` | unchanged | nothing |
| `rep_removeAll` | `RemoveAll(o)` | — | `Rep … []`, every row of `zs` reads as not in | `sideFp o zs` |
| `rReset_spec`, `rNext_spec`, `Curs.lValidQ_spec`, `Curs.lAccess_spec`, `rkeeps` | the cursor `<O>_<f>_curs` (`Curs.llistFuns "curs"`) | `Curs.LCur m cp zs rest`, as `Llist.curs` | | `CW cp ["row"]` |
| `Cascdel.rbtree_after` | `Cascdel(o)` (with `dmmeta.cascdel`) | — | the client's invariant `I m' []`, as `llist_after` | |

`prevB_lastLt` is the list fact behind `LastLt`: on a sorted list, the row
before the first of key `≥ k` is the last of key `< k`.

A `Charset` field (`dmmeta.charset field expr charrange calc`) generates
`bool <O>_<f>_Match(u32 ch)`. `Dmmeta.charsetRuns expr charrange` reads the
expression into runs `(lo, hi)` (`amc`'s `Charset_ReadStrptrMaybe` with
`charrange:Y`, each character with `charrange:N`); `Charset.Has rs x`: `x`
is in one of them. A schema states `<f>_runs` (the runs are what the
expression names, by `decide`), `<f>_fits` and `<f>_Match`:

| Theorem | Call | Result |
| --- | --- | --- |
| `Charset.match_spec` | `Match(ch)`, the runs' ends below `2^32` (`Fits`) | `decide (Has rs ch.toNat)`, memory unchanged |

## `Bitset` over one word, and `Pmask` (`Amcc.Gen.Bitset`, `Amcc.Gen.Pmask`, `Amcc/Gen/Bitset.lean`, `BitsetProof.lean`; card `tier5-triage`)

A `dmmeta.fbitset` (or `dmmeta.pmaskfld`) record on an integer `Val` field
of type `t` (`u8`, `u32`, `u64`; width `W`) makes it a bit set (a `Bs`: `c`,
`t`; `Valid`: `t ≠ bool`, decided per field). On the word's value
`s < 2^W`, bit `i` is `getN s i = s.testBit (i % W)`; `setN`, `clrN`,
`putN … v`, `orvN … v` set, clear, make `v`, or or-in bit `i % W`;
`cnt s W` counts the bits set; `supN s W` is one past the highest. `ofN t n`
is `Bitfld`'s scalar of type `t` for `n`. Every call takes the owner
(`OwnerAt`, `argsV`, as every field function) except `N` and `Nbits`.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `n_spec`, `nbits_spec` | `N()`, `Nbits()` | `1`, `W` | unchanged |
| `qGetBit_spec` | `qGetBit(o, i)` | `getN s i` | unchanged |
| `getBit_spec` | `GetBit(o, i)` | `i < W && s.testBit i` | unchanged |
| `qSetBit_spec`, `qClearBit_spec` | `qSetBit(o, i)`, `qClearBit(o, i)` | — | the word `setN s i`, `clrN s i` |
| `setBit_spec`, `clearBit_spec` | `SetBit(o, i)`, `ClearBit(o, i)` | — | as the `q` forms when `i < W`; unchanged otherwise |
| `qSetBitVal_spec`, `qOrBitVal_spec` | `(o, i, v)` | — | the word `putN s i v`, `orvN s i v` |
| `bitsEmptyQ_spec` | `BitsEmptyQ(o)` | `s == 0` | unchanged |
| `clearBitsAll_spec` | `ClearBitsAll(o)` | — | the word `0` |
| `orBits_spec`, `clearBits_spec` | `(o, rhs)`, off the root | — | the word `s ||| r`, `s &&& ~r` (`rhs`'s word `r`) |
| `sum1s_spec` | `Sum1s(o)` | `cnt s W` (as `u64`) | unchanged |
| `sup_spec` | `Sup(o)` | `supN s W` (as `u32`) | unchanged |
| `word_writes` | — | — | the writers' footprint is the word |

Laws: `getN_setN`, `getN_clrN`, `getN_putN`, `getN_orvN` (bit `j` after
each write, in terms of bit `j` before and `i % W = j % W`); `cnt_le`
(`cnt s k ≤ k`); `supN_above` (no bit at or above `supN s k`, below `k`, is
set), `supN_top` (bit `supN s k - 1` is set when `supN s k > 0`);
`setN_lt`, `clrN_lt`, `putN_lt`, `orvN_lt` (the word stays below `2^W`).

A presence mask (`dmmeta.pmaskfld`) is such a bit set; member `k` of its
ctype's fields (all but a `Base` and the masks, in order) owns bit `k` (a
`Pm`: `b`, `m`, `bit`, `nm`; `Valid`: `b.Valid ∧ bit < W`). `nm` is
`Present` for a mask named `pmask`, else the mask's name in camel case.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `Pmask.presentQ_spec` | `<O>_<m>_<nm>Q(o)` | `s.testBit bit` | unchanged |
| `Pmask.setPresent_spec` | `<O>_<m>_Set<nm>(o)` | — | the mask `s ||| 2^bit` |
| `Pmask.getBit_spec` | `<O>_<m>_<nm>_GetBit()` | `bit` (as `u32`) | unchanged |

## A ctype's comparison and hash; sorting a `Ptrary` (`Amcc.Gen.Ccmp`, `Amcc.Gen.Sort`; `Amcc/Gen/CcmpProof.lean`, `SortModel.lean`, `SortProof.lean`; card `t5c`)

A `dmmeta.ccmp` record on a ctype whose fields are all scalar `Val`s
(`u8`, `u32`, `u64`, `bool`; not `i64`) gives it `Cmp` and `Eq`; with
`order:Y` also `Lt` and `Update`; with `minmax:Y` also `Min`, `Max`,
`UpdateMin`, `UpdateMax`; a `dmmeta.chash hashtype:CRC32` record adds
`Hash` (a `Cc`: `name`, `fs`, `order`, `minmax`, `hash`; `Valid`: the field
names distinct, decided per ctype). Row `q` holds the numbers `xs`, one per
field, when `At m q fs xs`. Every call takes the two rows by pointer.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `cmp_spec` | `C_Cmp(a, b)` | `cmpL xs ys` (as `u8`: `0` below, `1` equal, `2` above) | unchanged |
| `eq_spec` | `C_Eq(a, b)` | `xs = ys` | unchanged |
| `lt_spec` | `C_Lt(a, b)` | `ltL xs ys` | unchanged |
| `min_spec`, `max_spec` | `C_Min(a, b)`, `C_Max(a, b)` | `a` if `ltL xs ys` else `b`; `a` if `ltL ys xs` else `b` | unchanged |
| `update_spec` | `C_Update(a, b)`, `Sep a b` | `xs ≠ ys` | `wrAll m a fs ys` when `xs ≠ ys` |
| `updateMin_spec`, `updateMax_spec` | `(a, b)`, `Sep a b` | `ltL ys xs`, `ltL xs ys` | `wrAll m a fs ys` when the result is `true` |
| `hash_spec` | `C_Hash(h, b)` | `hashL h ys` | unchanged |

Laws: `cmpL_one` (`1` iff equal, lists of one length), `cmpL_zero` (`0` iff
`ltL xs ys`), `cmpL_two` (`2` iff `ltL ys xs`), `cmpL_le`; `ltL_irrefl`,
`ltL_trans`, `ltL_total`, `ltL_asymm` (a strict total order). The copy:
`at_wrAll` (`a` holds `ys`), `at_wrAll_sep` (a row `Sep` from `a` keeps its
fields), `wrAll_frame` (nothing but `a`'s fields is written).

A `dmmeta.fsort` record on a `Ptrary` (not heap-like) names a scalar field
of the element, the key (a `Sort.St`: `c`, `key`, `kt`, `sorttype`).
`Keys s κ m A`: every row `r` of `A` reads `κ r` there. With the array's
`Rep m o A` (`PtraryC.Pa`, `unique` `u`):

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `Sort.lt_spec` | `<O>_<f>_Lt(a, b)` | `x < y` (the keys) | unchanged |
| `Sort.sortedQ_spec` | `SortedQ(o)` | `Sorted κ A` | unchanged |
| `Sort.sort_spec` | `InsertionSort(o)`, `HeapSort(o)`, `QuickSort(o)` | — | `Rep m' o (sortL κ A)`; only the block written |
| `Sort.intInsertionSort_spec` | `IntInsertionSort(elems, n)` on a block holding `A` | — | the block holds `sortL κ A`; only the block written |
| `Sort.swap_spec` | `Swap(o, i, j)`, `i, j < |A|` | — | `Rep m' o ((A.set i A[j]).set j A[i])` |
| `Sort.rotleft_spec` | `Rotleft(o, i, j, k)`, distinct, in range | — | `Rep m' o (((A.set i A[j]).set j A[k]).set k A[i])` |

Laws (`Gen/SortModel.lean`): `sortL_perm` (`sortL κ A` is a permutation of
`A`), `sortL_sorted` (it is `Sorted κ`: every key at most every later one).

## `Fconst`: the named values of a field (`Amcc.Gen.Fconst`, `Amcc/Gen/Fconst.lean`, `FconstProof.lean`; card `t5a`)

`dmmeta.fconst fconst:<ctype>.<field>/<name> value:<n>` on an integer `Val`
or `Pkey` field (`u8`, `u32`, `u64`; width `W`) names the value `n`. The
names become `static const T <Owner>_<field>_<name> = n;` in the header
(`Program.consts`), and the field gets seven functions over a row pointer
(`row`; under the root, the root's address). An `Fc` holds the owner, the
field, its type and the constants `cs` (name bytes, value) in file order;
`Valid` (by `decide` per field): an integer type, every value below `2^W`,
every name not empty. The field of the row at `o` holds `enc ty v`.

Model: `nameOf cs v` is the first name of `v`, `valOf cs w` the value of the
first constant named `w`, `printM cs v` the name or `decStr v`,
`readM f w` the name's value or the decimal number within `W` bits.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `getEnum_spec` | `GetEnum(row)` | the field | unchanged |
| `setEnum_spec` | `SetEnum(row, v)` | — | the field `v` |
| `setStrptrMaybe_spec` | `SetStrptrMaybe(row, s)` | `true` when `valOf cs s = some k` | the field `enc ty k`; unchanged and `false` otherwise |
| `setStrptr_spec` | `SetStrptr(row, s, dflt)` | — | the field `enc ty k`, or `dflt` |
| `readStrptrMaybe_spec` | `<Owner>_<field>_ReadStrptrMaybe(row, s)` | `true` when `readM f s = some k` | as `SetStrptrMaybe` with `readM` |
| `toCstr_spec` | `ToCstr(row, out, pos)` | `pos + len` of `(nameOf cs v).getD []` | the line `wr bs pos name`; nothing written without a name |
| `print_spec` | `Print(row, out, pos)` | `pos + len` of `printM cs v` | the line `wr bs pos (printM cs v)` |

`s` is the bytes `a … a + n - 1` of an array at `P` (`win bs a n`); the line
`out` is a `u8` array at `Q`, `pos` plus what is written within it; only the
line is written by `ToCstr` and `Print`.

## `fdec`, `numstr`, `substr` (`Amcc.Gen.T5b`, `Amcc/Gen/T5b.lean`, `T5bProof.lean`; card `t5b`)

Memory-level call specifications; each schema states them per field in its
`t5b` modules (`t5fd_k`, `t5ns_k`, `t5sb_k`, with `Valid` by `decide` and
the lookups by `rfl`). Every function takes the row.

| function | theorem | says |
|---|---|---|
| `O_f_GetScale()` | `T5b.getScale_spec` | `10^nplace` |
| `O_f_GetInt(row)` | `T5b.getInt_spec` | `intPart q s`: `s / S`, toward zero for `i64` |
| `O_f_Print(row, out, pos)` | `T5b.print_spec` | the line holds `wr bs pos (decText q s)`, `pos + |decText q s|` returned, only the line written |
| `O_f_ReadOk(in)`, `O_f_ReadVal(in)` | `T5b.readOk_spec`, `readVal_spec` | `readOk q w`, `readVal q w` (the scan `rscan`); memory unchanged |
| `O_f_ReadStrptrMaybe(row, in)` | `T5b.readStrptr_spec` | when `readOk`, the field holds `readVal` and `true` is returned; otherwise nothing written, `false` |
| `O_f_Getnum(row)`, `O_f_GetnumOk(row)` | `T5b.getnum_spec`, `getnumOk_spec` | `numV z w` (the parse, `0` when it fails), `numOk z w` (empty, or a number of the type) |
| `O_f_Geti64(row)`, `O_f_GetnumDflt(row, d)` | `T5b.geti64_spec`, `getnumDflt_spec` | `Getnum` widened; `numOk ? numV : d` |
| `O_f_Get2(s)`, `O_f_Get(row)` | `T5b.get2_spec`, `get_spec` | the span `(st, en - st)` of `pcomp w steps` (`amc`'s `Pathcomp` on indices; `pcomp_le`: a window of `w`) |

`decText`/`fracText`/`padDec` (and `decStr_pow_add`: `10^k + f` prints as
`1` and `f`'s `k` digits), `rscan`/`readOk`/`readVal`, `numV`/`numOk`,
`scan`/`step1`/`pcomp` are the models; `#guard`s in `T5bProof.lean` pin
them to `amc`'s examples. `Numstr.SetnumMaybe` is emitted (fuzzed) without
a call specification yet.

## `Alias`, `Delptr`, `Ctype.Init`, `Bitset.bitcurs` (card `t6a`; `Amcc/Gen/AliasProof.lean`, `DelptrProof.lean`, `InitProof.lean`, `BitcursProof.lean`)

**`Alias`** (`Amcc.Gen.Alias`): `dmmeta.falias field:<C>.<a> srcfield:<C>.<s>`
names a scalar `Val` `s` of the same ctype and type (`u8`, `u32`, `u64`,
`bool`). An `Al` holds the owner context, the source's C name and the type;
the owner `o` holds `w` at `s` (`rdP m o s = some w`).

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `get_spec` | `<C>_<a>_Get(parent)` | `w` | unchanged |
| `set_spec` | `<C>_<a>_Set(parent, v)` | — | `wrP m o s v` |
| `get_set` | `Get` after `Set(v)` | `v` | — |
| `set_writes` | — | — | `Set` writes `fldPath o s` alone |
| `readStrptrMaybe_spec` | `<C>_<a>_ReadStrptrMaybe(row, s)` at depth `d + 1` | what `<C>_<s>_ReadStrptrMaybe(row, s)` returns at `d` | what it leaves |

The reader exists when `C` has a `cfmt` and `s` is one of its line's fields.

**`Delptr`** (`Amcc.Gen.Delptr`): the owner's `T *f` (`T` a scalar or a
record) is `NULL` or a heap block `b` (`Tpool.encR`).

| Theorem | Call | When | Result | New state |
| --- | --- | --- | --- | --- |
| `access_some` | `Access(parent)` | `f = b` | `b` | unchanged |
| `access_new` | `Access(parent)` | `f = NULL`, granted, `m.Fresh` | `m.next` | `wrP (allocM m z ⟨T, none⟩) o f m.next` (`z` the zero of `T`) |
| `access_refused` | `Access(parent)` | `f = NULL`, refused | trap `trapNoMem` | — |
| `delete_none` | `Delete(parent)` | `f = NULL` | — | unchanged |
| `delete_some` | `Delete(parent)` | `f = b`, `b` live, not the owner's block | — | `wrP (freeM m b) o f NULL` |

**`Ctype.Init`** (`Amcc.Gen.Init`): an `In` holds the ctype's context and
its non-zero defaults `fs` (field, type, value) in declaration order;
`Valid` (by `decide`): some default, each field once. `litV t n` is the
value of the literal.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `init_spec` | `<C>_Init(parent)`, every field of `fs` readable | — | `wrAll m o fs` |
| `reads` (`init_reads`) | — | — | each field of `fs` reads `litV t n` in `wrAll m o fs` |
| `writes` (`init_writes`) | — | — | only the fields of `fs` are written |

**`Bitset.bitcurs`** (`Amcc.Gen.Bitcurs`), on a one-word bit set `bs` whose
word is `s` (`rdP m o f = some (ofN t s)`, `s < 2^W`); the cursor at `cp`
has the fields `parent`, `bit`. `nextB s k W`: the first bit at or above
`k` set, `W` when none (`nextB_le`, `nextB_set`, `nextB_least`).

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `reset_spec` | `Reset(cp, parent)` | — | `cp.parent = o`, `cp.bit = nextB s 0 W` |
| `next_spec` | `Next(cp)`, `cp.parent = o`, `cp.bit = j ≤ W` | — | `cp.bit = nextB s (j + 1) W` |
| `validQ_spec` | `ValidQ(cp)`, `cp.bit = j ≤ W` | `j < W` | unchanged |
| `access_spec` | `Access(cp)` | `cp.bit` | unchanged |

## Length-framed messages, the `Opt` tail, the Kafka codec (`Amcc.Gen.Msgs`, `Amcc.Gen.Kafka`; `Amcc/Gen/Msgs.lean`, `MsgsProof.lean`, `Kafka.lean`, `KafkaProof.lean`; card `t6c`)

`dmmeta.lenfld field:<ctype>.<f> extra:E scale:S` on a `u8` or `u32` field
makes the ctype a message of length `T n = n * S - E` (`n` the field's
value). An `Mg` holds the owner, its packed size `hdr`, the length field
(`Lf`) and its `Opt` (`Op`: the field, the record's struct, its packed size,
its own length field, whether it has a `cfmt`); `Valid` (by `decide` per
message) bounds the sizes so the tests do not overflow. The record is inline
(`C f` on the owner). `Lf.Holds l m q n`: the length field of the object at
`q` holds `n`, within its width. `present g op n k`: `hdr + size ≤ T n`, and
for a record with a length field (value `k`) also `size ≤ Tc k` and
`hdr + Tc k ≤ T n`, as integers.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `Msgs.len_spec` | `<P>_GetMsgLength(row)` | `.u32 (len32 n)`: `T n` mod `2^32` | unchanged |
| `Msgs.get_spec` | `<P>_<f>_Get(row)` | `&row->f` when `present`, else `NULL` | unchanged |
| `Msgs.print_spec` | `<P>_<f>_Print(row, out)` | the record's line length when `present`, else `0` | the line `wr bs 0 line` when `present`; only `out` written |
| `Msgs.read_spec` | `<P>_<f>_ReadStrptrMaybe(row, s)` | `(readLine tag fs s r).1` | the record `RowRep … (readLine …).2`; on success the length field `cover (hdr + size)`; only the record's fields and the length field written |

`Msgs.read_present`: the length `ReadStrptrMaybe` sets makes the record
present. `Msgs.ev_present`: the emitted test evaluates to `present`.

`dmmeta.ckafka ctype:C valid_versions:V` with `dmmeta.fkafka` records on
`u8`, `bool`, `u32`, `u64` or `i64` fields: a `Kc` holds the struct, the
valid versions and the wire fields (`Kf`: C name, type, `lo`, `hi`) in
declaration order; `Valid` by `decide`. `KRep m o ps`: field `f` of the row
at `o` holds `x` for each `(f, x)`, within its type. Model: `be w x` (`w`
bytes, most significant first), `encM v ps` (the version's bytes),
`encLen v fs`, `decM v ps bs` (values read back; a field the version lacks
keeps its own), `mix v fs r0 r`.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `Kafka.encode_spec` | `<C>_KafkaEncode(row, out, pos, v)` | `pos + encLen` when `encOk` (version valid, fits the line), else `pos` | the line `wr bs pos (encM v ps)` when `encOk`; only `out` written |
| `Kafka.decode_spec` | `<C>_KafkaDecode(row, s, v)` | `decOk` (version valid, `encLen ≤ s.n`) | the row `decM v ps s` when `decOk`, else unchanged; only the wire fields written |
| `Kafka.roundtrip` | `Encode` from `o`, then `Decode` of the bytes written into `o'` | `pos + encLen`, `true` | `o'` holds `mix v fs r0 r` (`o`'s values for the version's fields; `mix_self`) |

Laws: `Kafka.decM_encM` (decoding an encoding gives the values back),
`decM_encM2` (into a row holding others), `foldBE_be`.

## A ssim line into a new row (`Amcc.Gen.SsimLoad`, `Amcc/Gen/SsimLoad.lean`, `SsimLoadProof.lean`; card `t6b`)

Each `cfmt` ctype `E` with a root `Tpool` is a table a line can go into (an
`Ld`: the element, its tag, the pool's `Alloc` and `Delete`, `E_XrefMaybe`
when `E` has cross-references). Every theorem takes its callees' results as
hypotheses (as `Cascdel.getOrCreate_*`): discharge them with
`Tpool.alloc_ok`/`alloc_trap`, `SsimProof.readStrptr_spec`,
`Xref.xrefMaybe_spec` and `Delete.delete_spec` from the memory in hand.
`XrefRes p d l m r b m'`: with no `XrefMaybe`, `b = true` and `m' = m`;
else `XrefMaybe(r)` answers `b` in `m'`.

| Theorem | Call | Hypotheses (callees) | Result | New state |
| --- | --- | --- | --- | --- |
| `insertStrptr_kept` | `E_InsertStrptrMaybe(s)` | `Alloc` → `r` in `m1`; `ReadStrptrMaybe(r, s)` → `true` in `m2`; `XrefRes … m2 r true m3` | `r` | `m3` |
| `insertStrptr_unread` | same | `Alloc` → `r`; the reader → `false` in `m2`; `Delete(r)` from `m2` → `m4` | `NULL` | `m4` |
| `insertStrptr_refused` | same | the reader → `true`; `XrefRes … false m3`; `Delete(r)` from `m3` → `m4` | `NULL` | `m4` |
| `insertStrptr_noMem` | same | `Alloc` traps `k` | traps `k` | — |
| `insertMaybe_kept` | `E_InsertMaybe(rhs)` (scalar fields `fs`, names distinct) | `Alloc` → `r` in `m1`, `Sep r rhs`, `Ccmp.At m1 r fs xs`, `Ccmp.At m1 rhs fs ys`; `XrefRes … (wrAll m1 r fs ys) r true m3` | `r` | `m3` |
| `insertMaybe_refused` | same | as kept with `false`; `Delete(r)` → `m4` | `NULL` | `m4` |
| `insertMaybe_noMem` | same | `Alloc` traps `k` | traps `k` | — |
| `dispatch_hit` | `<Root>_InsertStrptrMaybe(s)`, tables `pre ++ l :: post` | `headW (win bs a n) = l.tag`, no table of `pre` has that tag; `l`'s `InsertStrptrMaybe(s)` → `v` (a row or `NULL`) in `m'` | `isRow v` | `m'` |
| `dispatch_miss` | same | no table's tag is `headW (win bs a n)` | `false` | unchanged |

`headW w` is the line's first word: leading blanks skipped, up to the next
blank (what `readLine` compares with the tag). The line is a window of a
`u8` array (`readMem m P`, `a + n ≤ |bs|`, `n < 2^32`).

## String fields compared (`Amcc.Gen.Fcmp`, `Amcc.Gen.CcmpS`; `Amcc/Gen/FcmpProof.lean`, `CcmpSProof.lean`; card `t6b`)

Model (`Gen/Fcmp.lean`): `cmpW a b` is `0`, `1` or `2`, the first byte that
differs deciding, a proper prefix below; `foldB ci` maps `A`…`Z` to
`a`…`z` when `ci`; `cmpF ci a b = cmpW (a.map (foldB ci)) (b.map (foldB ci))`.
Laws: `cmpW_le`, `cmpW_one` (`1` iff equal), `cmpW_two` (`2` iff the other
way round is `0`), `cmpW_irrefl`, `cmpW_trans`, `cmpW_total`.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `Fcmp.cmp_mspec` | `span_cmp(a, b, ci)` on windows `wa`, `wb` | `cmpF ci wa wb` (`u8`) | unchanged |
| `Fcmp.fcmp_spec` | `C_f_Cmp(a, b)`, `Smallstr.Rep f N m a v`, `Rep f N' m b w` | `cmpF ci v w` | unchanged |
| `Fcmp.flt_spec` | `C_f_Lt(a, b)` | `cmpF ci v w = 0` | unchanged |

A `ccmp` ctype with `rpascal` string fields is a `CcmpS.Cs` (`fs`: each
field a scalar `val t` or a string `str ci`; `Valid`: the string fields'
names distinct, by `decide`). Row `q` holds the keys `ks` (`.n x` per scalar
as `Ccmp.At`, `.s w` per string, `Smallstr.Rep`) when `CcmpS.At m q fs ks`;
`cmpK fs xs ys` is the first field's verdict that is not `1` (a string's by
`cmpF ci`). Laws: `cmpK_le`, `cmpK_refl`, `cmpK_swap` (`2` iff the other way
round is `0`), `cmpK_trans` (`0` is transitive on keys of the fields' kinds,
`Typed`; `At.typed` gives them): a strict weak order.

| Theorem | Call | Result | New state |
| --- | --- | --- | --- |
| `CcmpS.cmp_spec` | `C_Cmp(a, b)` | `cmpK fs xs ys` (`u8`) | unchanged |
| `CcmpS.eq_spec` | `C_Eq(a, b)` | `cmpK … = 1` | unchanged |
| `CcmpS.lt_spec` | `C_Lt(a, b)` (`order:Y`) | `cmpK … = 0` | unchanged |
| `CcmpS.min_spec`, `max_spec` | `C_Min`, `C_Max` (`minmax:Y`) | `a` if `cmpK … = 0` else `b`; `a` if `cmpK … = 2` else `b` | unchanged |

## Bit library (`Amcc.Gen.BitLib`, `Amcc/Gen/BitLib.lean`, `BitLibProof.lean`; card `csubset-shl`)

Fixed loop-free CSubset helpers emitted once into any program that calls them
(`BitLib.withLib`). No memory accesses, no allocations, no traps.

Models: `ctzN x` (index of lowest set bit of `x % 2^64`, `64` when zero),
`Bitset.supN x 64` (one past highest set bit, `0` when zero), `maskHiN n = 2^64 - 2^(64 - n)`.
Laws: `ctzN_zero`, `ctzN_lt`, `testBit_ctzN`, `ctzN_least`, `Bitset.supN_above`,
`Bitset.supN_top`, `testBit_maskHiN`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `BitLib.ctz64_spec` | `amcc_ctz64(x)` | — | `ctzN x.toNat` (`u32`) | unchanged |
| `BitLib.fls64_spec` | `amcc_fls64(x)` | — | `Bitset.supN x.toNat 64` (`u32`) | unchanged |
| `BitLib.pow2_spec` | `amcc_pow2_64(k)` | `k.toNat < 64` | `2 ^ k.toNat` (`u64`) | unchanged |
| `BitLib.maskHi_spec` | `amcc_mask_hi64(n)` | `n.toNat ≤ 64` | `maskHiN n.toNat` (`u64`) | unchanged |

## LRU recency and age discipline (`amcc.lru`; `Amcc.Gen.Lru`, `LruProof.lean`; card `lru`)

Record: `amcc.lru  field:<O>.<f>  [agefld:<E>.<af>]  [max:<O>.<mf>]` on a doubly-linked `Llist`.
Models: `touchL qs q = qs.erase q ++ [q]`, `makeRoomL qs max`, `expireL age cutoff qs`, `Aged age qs`.
Laws: `touch_aged`, `expire_exact`, `makeRoom_len`, `runOps_aged`, `first_oldest`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `Lru.touch_spec` | `O_f_Touch(o?, q)` (no `agefld`) | `Llist.Rep c m o qs`, `q ∈ qs` | `—` | `Llist.Rep c m' o (touchL qs q)` |
| `Lru.touch_age_spec` | `O_f_Touch(o?, q, now)` (with `agefld`) | `Llist.Rep c m o qs`, `q ∈ qs` | `—` | `Llist.Rep c m' o (touchL qs q)`, `q.af = now` |
| `Lru.touch_age_aged` | same | `Aged age qs`, `∀ x ≠ q, age x ≤ now` | `—` | `Aged` preserved in memory |
| `Lru.makeRoom_after` | `O_f_MakeRoom(o?)` (with `max`) | `I m qs`, `Delete` steps `I m (q::qs) → I m' qs` | `makeRoomCount qs.length max` (`u32`) | `I m' (makeRoomL qs max)` |
| `Lru.expire_after` | `O_f_Expire(o?, cutoff)` (with `agefld`) | `I m qs`, `hAge`, `Delete` steps `I` | `expireCount age cutoff qs` (`u32`) | `I m' (expireL age cutoff qs)` |

## Sliding-window min/max queue (`amcc.winmm`; `Amcc.Gen.Winmm`, `WinmmProof.lean`; card `winmm`)

Record: `amcc.winmm  field:<O>.<f>  monofld:<O>.<mf>  valfld:<E>.<vf>  op:<max|min>` over two `Llist`s of one owner.
Models: `mono isMax val qs` (elements strictly beating every later element), `WRep cfg m o val qs`.
Laws: `mono_append`, `mono_tail`, `best_none_iff`, `best_max`, `best_min`, frame law `wrep_reads`, View rule `View.winmm_best`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `Winmm.best_spec` | `O_f_Best(o?)` | `WRep cfg m o val qs` | `(mono cfg.isMax val qs).head?` | unchanged |
| `Winmm.pop_spec` | `O_f_Pop(o?)` | `WRep cfg m o val qs` | `qs.head?` | `WRep cfg m' o val qs.tail` |
| `Winmm.push_spec` | `O_f_Push(o?, q)` | `WRep cfg m o val qs`, `q ∉ qs`, ready in both lists | `—` | `WRep cfg m' o val (qs ++ [q])` |

## Stage-A timing wheel (`amcc.wheel`; `Amcc.Gen.Wheel`, `WheelProof.lean`; card `wheel`)

Record: `amcc.wheel  field:<O>.<f>  listfld:<S>.<lf>  duefld:<T>.<df>  nowfld:<O>.<nf>  cntfld:<O>.<cf>` over a fixed `Inlary` of `S` slot structs, each owning an `Llist` of timers.
Models: `WRep cfg m o due now v` (window `now ≤ due q < now + S`, slot `j` holds `v.filter (due · % S = j)`), `minDue due v`, `stepWheel`, `runWheel`.
Laws: `minDue_le`, `minDue_mem`, `mod_eq_window`, `stepWheel_winInv`, `none_early`, `fires_in_order`, `fires_at_due`, frame law `wrep_reads`, View rules `View.wheel_nextDue`, `View.wheel_pendingN`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `Wheel.add_ok` | `O_f_Add(o?, q)` | `WRep`, `q ∉ v`, ready, `now ≤ due q < now + S` | `true` | `WRep` on `v ++ [q]` |
| `Wheel.add_refused` | `O_f_Add(o?, q)` | `WRep`, `due q < now ∨ now + S ≤ due q` | `false` | unchanged |
| `Wheel.cancel_spec` | `O_f_Cancel(o?, q)` | `WRep`, `q ∈ v` | `—` | `WRep` on `v.erase q` |
| `Wheel.popDue_some` | `O_f_PopDue(o?)` | `WRep`, `v.filter (due · = now) = q :: rest` | `q` | `WRep` on `v.erase q` |
| `Wheel.popDue_none` | `O_f_PopDue(o?)` | `WRep`, `v.filter (due · = now) = []` | `NULL` | unchanged |
| `Wheel.tick_ok` | `O_f_Tick(o?)` | `WRep`, no timer at `now`, `now + 1 < 2^64` | `true` | `WRep` at `now + 1` |
| `Wheel.tick_refused` | `O_f_Tick(o?)` | `WRep`, some timer at `now` | `false` | unchanged |
| `Wheel.nextDue_spec` | `O_f_NextDue(o?)` | `WRep` | `minDue due v` (`u64`) | unchanged |
| `Wheel.n_spec` | `O_f_PendingN(o?)` | `WRep` | `v.length` (`u32`) | unchanged |

## Disjoint interval map (`amcc.rangemap`; `Amcc.Gen.Rangemap`, `RangemapProof.lean`; card `rangemap`)

Record: `amcc.rangemap  field:<O>.<f>  lofld:<E>.<lo>  hifld:<E>.<hi>` over an `Rbtree` sorted by `lofld` (`u8`, `u32`, or `u64`). Works with `dmmeta.xref` via the backing `Rbtree` (`Xref.rbtreeIx`); `InsertMerge` deletes absorbed intervals through the element's `Tpool` `Delete`.
Models: half-open intervals `[lo r, hi r)`, `covers lo hi x r`, `meets lo hi a b r`, `Disj lo hi zs`, `Maximal lo hi zs`, `RRep cfg m o lo hi zs`.
Laws: `cover_unique`, `cover_insert`, `disj_insert`, `cover_merge`, `disj_merge`, `maximal_merge`, View rules `View.range_findCover`, `View.range_firstOverlap`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `Rangemap.findCover_spec` | `O_f_FindCover(o?, x)` | `RRep cfg m o lo hi zs` | `zs.find? (covers lo hi x)` | unchanged |
| `Rangemap.firstOverlap_spec` | `O_f_FirstOverlap(o?, a, b)` | `RRep cfg m o lo hi zs` | `zs.find? (meets lo hi a b)` | unchanged |
| `Rangemap.insertMaybe_ok` | `O_f_InsertMaybe(o?, q)` | `RRep`, `q` ready, `lo q < hi q`, no overlap | `true` | `RRep` on `insertByLo lo q zs` |
| `Rangemap.insertMaybe_refused` | `O_f_InsertMaybe(o?, q)` | `RRep`, `hi q ≤ lo q` or overlaps some row | `false` | unchanged |
| `Rangemap.insertMerge_after` | `O_f_InsertMerge(o?, q)` | `RRep` + `Maximal`, `lo q < hi q`, `Delete` steps absorbed rows | `—` | `RRep` + `Maximal` on merged intervals |

## Union-find over rows (`reftype:Ufind`; `Amcc.Gen.Ufind`, `UfindProof.lean`; card `ufind`)

> **Member-lifetime obligation (not an xref index):** `Ufind` is **monotone** — classes only merge, and rows cannot be removed or split out of a class. `dmmeta.xref` on a `Ufind` field is rejected by `Dmmeta.check`, and `Unxref`/`Delete` do not know about `Ufind` fields. Deleting a member row while a partition is live breaks `Rep` by the frame law; keeping member rows alive for the partition's lifetime is the client's proof obligation.

Record: `dmmeta.field  field:<O>.<f>  arg:<E>  reftype:Ufind` (union by rank with single-pass path halving). Multiple `Ufind` fields may partition the same rows independently, and a `Tpool` row owning a `Ufind` starts empty (`Empty.Ufind.rep_zero`).
Models: `v : List (List Path)` (non-empty pairwise-disjoint classes, `PartOk v`), `members v = v.flatten`, `InSameClass v a b`, `mergePart v A B`, `rootOf c m q`, `Rep c m o v`.
Laws: `sum_sizes_eq_members`, `partOk_class_unique`, `same_refl`, `same_symm`, `same_trans`, `same_equiv`, `partOk_insert`, `partOk_merge`, `same_union`, `nclass_union`, `n_union`, `root_iff`, frame law `rep_reads`, View rules `View.ufind_root`, `View.ufind_n`, `View.ufind_nclass`.

| Theorem | Call | Precondition | Result | New state |
| --- | --- | --- | --- | --- |
| `Ufind.insert_spec` | `O_f_Insert(o?, q)` | `Rep c m o v`, `q ∉ members v`, ready, separated | `—` | `Rep c m' o ([q] :: v)` |
| `Ufind.root_spec` | `O_f_Root(o?, q)` | `Rep c m o v`, `q ∈ members v` | `rootOf c m q` | unchanged |
| `Ufind.find_spec` | `O_f_Find(o?, q)` | `Rep c m o v`, `q ∈ members v` | `rootOf c m q` | `Rep c m' o v`, all `rootOf` preserved; writes only `up` on `q`'s class |
| `Ufind.union_merged` | `O_f_Union(o?, a, b)` | `Rep`, `a ∈ A`, `b ∈ B`, `A ≠ B` | `true` | `Rep` on `mergePart v A B` (or `B A`) |
| `Ufind.union_same` | `O_f_Union(o?, a, b)` | `Rep`, `InSameClass v a b` | `false` | `Rep c m' o v`, all `rootOf` preserved |
| `Ufind.sameQ_spec` | `O_f_SameQ(o?, a, b)` | `Rep`, `a, b ∈ members v` | `decide (InSameClass v a b)` | `Rep c m' o v`, all `rootOf` preserved |
| `Ufind.classN_spec` | `O_f_ClassN(o?, q)` | `Rep`, `q ∈ C ∈ v` | `C.length` (`u32`) | `Rep c m' o v`, all `rootOf` preserved |
| `Ufind.n_spec` | `O_f_N(o?)` | `Rep c m o v` | `(members v).length` (`u32`) | unchanged |
| `Ufind.nclass_spec` | `O_f_NClass(o?)` | `Rep c m o v` | `v.length` (`u32`) | unchanged |

## Capability & theorem manifest (`Amcc.Gen.Manifest`, `docs/CAPABILITIES.tsv`; card `manifest`)

Machine-readable catalog (`Amcc.Gen.Manifest.manifest : List Entry`, exported via `amcc --manifest` to `docs/CAPABILITIES.tsv` and drift-checked by `scripts/statements.sh`) listing every public operation across AMCC's core reftypes and extensions with its `ModelKind`, `Kind`, declared `Cost` (declared, not proved), schema requirement, trap condition, `xref : Bool`, `callSpec`, and `viewRule`.
Checked invariants: `Manifest.manifest_unique` (no duplicate `(construct, op)`), `Manifest.manifest_complete` (every public op in `Statements.lean`'s op tables is covered, by `decide`), and `#check_manifest_theorems` / `Manifest.manifest_specs_exist` (every `callSpec` and `viewRule` exists in the Lean environment specifically as a proved `.thmInfo`).

## Generic store (`Amcc.View.GStore`, `docs/GENERIC-STORE.md`)

For any generated schema, `<Stem>View.lean` and `<Stem>Store.lean` instantiate the 31-operation generic store (`GOp`, `StoreCfg`, `StoreProofs`, `storeProg`, `op_shim_callAt`, `c17Ok_storeProg`, `store_coverage_complete`) and start-state base case (`view_startOk`, `store_start_gAbs`, `storeProg_start_gAbs`, `storeStart`, `storeStart_gAbs`, `storeStart_empty`) across pools (`Tpool`, root-owned or row-owned), `Tary` arrays, scalar and pool-row pointer fields on all six `Own` targets (root, pool row, embedded `Val` struct chains, and inline array elements), `rpascal` `Smallstr` fields (`strClear`, `strPush`, `strLen`, `strGetByte`, `strEq`, clipping silently at capacity `N`, plus direct CSubset span theorems `strSetSpan_callAt` and `hashFindStr_span_callAt` in `Amcc/View/GStoreStr.lean`), and all 6 `VIx` index kinds (`Llist`, `Rbtree`/`Atree`, `Ohash`, unique/non-unique scalar and string-keyed `Thash` with probe-row `hashFind`, `Bheap`), including embedded `Val` struct and inline-array owners. `store_coverage_complete` checks both containers (`storeDeclaredPools`, `storeDeclaredIxs`, `storeDeclaredTarys`) and plain fields (`storeDeclaredFields`) against `storeExclusions`. See `docs/GENERIC-STORE.md` for the complete operation table and `docs/RELEASE-1.1.md` for release 1.1.0 guarantees, porting notes, and limits.
