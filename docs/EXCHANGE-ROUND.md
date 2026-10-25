# Round: the containers the exchange needs (started 2026-10-25)

`docs/GOALS.md` stays canonical for AMCC's long-term goal: OpenACR's `amc`
with proofs, complete. This round is driven by one consumer, the
multi-asset exchange (`~/universal/multi-asset-exchange`). It builds and
proves only what that consumer needs, in a form that later grows into the
full goal. Reaching `amc`'s full vocabulary is a later, multi-month effort
and is not part of this round.

## The rule

- **Every data structure the exchange uses is an AMCC container, with its
  facts here.** That covers the book and every auxiliary structure. The
  exchange proves nothing about data structures; it cites what this repo
  states.
- **The facts are the simple ones a client needs.** For example:
  - insert under a key, and find returns it;
  - never inserted, or removed, and find returns nothing;
  - walking returns the elements in the container's order (price, then
    time; insertion order);
  - an operation on one container leaves every other container's fields
    alone, so one row can sit in several containers at once.
- **The exchange's matcher is a client.** It creates an order row, pushes it
  into containers, then walks, collects and removes, using AMCC the way a
  program uses a relational database. Auxiliary lists replace hand-made link
  tricks: the orders a fill-or-kill dry run would touch, the self-trade
  candidates, a batch of triggered stops, the cascade's pending levels.
- **The two sides are symmetrical.** There is no code or proof of the form
  "if buy, use container A; else use container B". One side container type
  is parameterized by the side: the side gives the ordering through one
  comparator, better price being higher for a buy and lower for a sell. The
  book holds the two sides as a pair indexed by side (`side[s]`, `opp s`),
  and every operation, law and template is stated once for any side. The
  same rule applies to auxiliary containers, such as a stop-trigger index
  per side.
- **The matcher is never compromised to fit what AMCC has.** If the
  exchange needs a container AMCC lacks:
  1. generate its API with AMCC;
  2. use it at once, with its unproved laws carried as named hypotheses,
     never `axiom`s;
  3. prove only the facts the exchange uses.

## Decisions already taken (user, 2026-10-25)

1. **AMCC is standalone**, this repository. The exchange will require it by
   path, then by tag, instead of vendoring it.
2. **Allocation enters CSubset as `Stmt.alloc` / `Stmt.free`.** They are
   built on the existing `Store.allocBlock`/`freeBlock`, and success is
   decided by an allocator oracle. The oracle's laws are instantiated from
   the verified allocator (`~/verified-alloc`, `Valloc.Contract`: `Heap`,
   `Pool`) and cited, not re-proved. There is no bridge between Valloc's own
   C semantics and CSubset.
3. **Allocation inside an entry call is allowed**, because the verified pool
   costs nanoseconds. A refusal is a value. The exchange traps on it
   (fail-stop), and its deterministic admission cap stays.
4. **Unproved container laws are named hypotheses**, listed in a document
   and tested differentially. AMCC's axiom audit stays at the standard
   three.

## What moves here from the exchange

The measurement is in the exchange's `docs/PLAN-amcc-foundation.md` §1. In
short, the exchange imports only AMCC's CSubset and codegen modules and none
of its templates, and proves its containers itself in `spec/Store/C/`:

| Exchange files | What | Lines |
| --- | --- | ---: |
| `Store/C/Logic.lean`, `Frame.lean`, the generic part of `Footprint.lean` | CSubset program logic (`callAt`, frame rules, loop invariants) | 1,700 |
| `Store/C/Hash.lean`, `HashC.lean` | open-addressing hash index, model and C | 1,500 |
| `Store/C/List.lean`, `ListC.lean`, `ListBridge.lean` | intrusive doubly linked list, one per parent | 2,000 |
| `Store/C/Tree.lean`, `TreeC.lean`, `Side.lean`, the generic part of `SideC.lean` | red-black tree threaded by a sorted list (price levels) | 6,200 |
| `Store/C/Pool.lean`, `Partition.lean`, `Reclaim.lean` | row pools (replaced by `Stmt.alloc` on the verified pool) | 2,300 |
| `Store/C/Scr*.lean`, `Store/Select.lean`, `Store/Scratch.lean` | scratch words, selection, radix | 2,000 |
| `gen/DataLayer.lean` | the CSubset templates of all of the above, written out | 829 |

The exchange's glue (`Instance`, `Coupled`, `SideC`, `Adapter`, about 7k
lines) and the per-call compiler lemmas (about 5k) shrink once it states its
book as instances of these containers. That work happens in the exchange
repository, not here.

Each container here has four parts:
- a model and its laws;
- a CSubset template over a layout;
- a proof, over a lens, that the template meets the model;
- its footprint.

One generic frame rule (`frame_disjoint`) composes containers whose fields
differ.

## Containers, in order of need

| # | Container | Exchange use |
| --- | --- | --- |
| 1 | `IList`, intrusive doubly linked list (parent by lvalue) | each level's FIFO queue, the dormant stops, auxiliary candidate and batch lists |
| 2 | `OrdList`, ordered tree threaded by a sorted list | bids and asks by price; later the stop-trigger and expiry indexes |
| 3 | `HashIdx`, open addressing with growth inside the call | order id → row; later accounts and holds |
| 4 | `Stmt.alloc`/`free` and `Amcc.Alloc` (oracle from `Valloc`) | every row, table and per-call vector |
| 5 | `Vec`, a run-time-sized array (`get`/`set`/`push`/`pop`, length) | per-call scratch: pro-rata shares, radix counters, the cascade's frame stack, the auction volume curve |
| 6 | Composition: `frame_disjoint` and instance declarations | one order row in a queue, the index and the stop list at once |

Items 1–4 and 6 make up the book. Item 5 and the indexes are what the
matcher needs next. Ship each one with a short entry in
`docs/EXCHANGE-API.md`: its operations, the facts the exchange may cite, and
any fact still a hypothesis.

## Constraints

- **Toolchain:** `leanprover/lean4:v4.26.0`, the same as the exchange and
  `~/verified-alloc`.
- **Templates:** keep the printed C of a moved template byte-identical to
  what the exchange's `gen/DataLayer.lean` prints today. Change it only on
  purpose, say so, and list the change.
- **No dependency on the exchange.** Nothing here imports `Mae.*`.
  `~/verified-alloc` is the only new dependency, and only for
  `Valloc.Contract` and `Valloc.Instances`.
- **Keep the build lean:** the exchange imports only what it uses.

## Decisions taken during the round

Minor decisions, recorded as taken (newest last).

1. **Namespaces.** The program logic is `Amcc.Logic` (`Amcc/Logic/`); the
   exchange's `Mae.Store.C.Logic`/`Frame` map one to one. The `db_simp`
   attribute keeps its name (`Amcc/Logic/DbSimp.lean`), so the exchange's
   tagged lemmas need no change.
2. **Allocation state in `Mem`.** The allocator is a field `al : Alloc` (a
   function of the history), with the history `ah : List AllocEv` (granted,
   refused, freed; newest first), as the host and the trace are. Block
   identities stay the counter's.
3. **A granted block is zeroed** (C's `calloc`): the cleared row
   `EXCHANGE-NEEDS.md` §7 asks of `alloc`. A refusal is recorded too, since a
   failed attempt to grow may change the allocator.
4. **Printed form (user, 2026-10-25): size-keyed hooks**, `amcc_alloc`,
   `amcc_alloc_n`, `amcc_free`, `amcc_free_n`, from `amcc_alloc.h`, included
   only by a program that allocates. A pointer to an array type is always a
   counted array, anything else a row, so `free` knows which (it carries the
   pointee type for `sizeof`).
5. **Smoke goldens refreshed** (`ee1ae15`): they predated the vendored copy's
   printer changes; the printed output itself is unchanged.
6. **Generality (user question, 2026-10-25).** The container proofs are
   generic in their layout (struct and field names, parent, direction,
   optional back pointer and sum); the exchange's lists and sides are
   instances. Still to do after the book: (a) the bridge from an ssim
   `dmmeta.field` (reftype `Llist`, `Thash`, ...) to a `Layout`, with
   `Valid` discharged by the schema checker, so each law holds for every
   accepted schema; (b) amc's other flavours (singly linked, circular,
   chained hash); (c) merge with AMCC's existing `Templates/Llist`/`Thash`
   so there is one proof per structure.
7. **Index growth (user, 2026-10-25): double at load 1/2.** The insert grows
   the table when `n > mask >> 1` (so after the insert the load is at most
   1/2, as the exchange's presized table guarantees today); the first table
   has 16 slots (`<pfx>_init`); a refused allocation traps (fail-stop).
   `find`, `slot` and `remove` are unchanged; `insert` gains one
   test-and-call; `<pfx>_grow` and `<pfx>_init` are new.
