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
