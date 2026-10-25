# Exchange needs: what the matcher requires of AMCC containers

Spec for building and proving AMCC containers against the multi-asset
exchange (`~/universal/multi-asset-exchange`, read at its working tree on
2026-10-25). It is self-contained. Context: `docs/EXCHANGE-ROUND.md`.

Citations are `file:line` in the exchange, abbreviated as follows:

| Abbrev | File |
| --- | --- |
| `Ct` | `spec/Store/Contract.lean` (the view `Db`, `Db.WF`, operations, preconditions, `class Store`) |
| `Lw` | `spec/Store/Laws.lean` (each operation preserves `WF`) |
| `Rd` | `spec/Store/Reads.lean` (`StoreReads`: the navigation reads) |
| `Sc` / `Se` | `spec/Store/Scratch.lean` / `spec/Store/Select.lean` (scratch reads, radix selection) |
| `To` | `spec/Store/Total.lean` (per-level visible total) |
| `Cp` | `spec/Store/Capacity.lean` (`BStore`: capacity and machine fit) |
| `Pj` | `spec/Store/Proj.lean` (per-operation, per-field frame `simp` lemmas) |
| `Ln` | `spec/Matcher/Lang.lean` (`Ext`, `runExt`: the store calls and their run-time checks) |
| `Pg` / `PR` / `Au` | `spec/Matcher/Program.lean` / `ProRata.lean` / `Auction.lean` |
| `Iv` | `spec/Refine/Inv.lean` (the matcher's book invariant `Inv`) |
| `DL` | `gen/DataLayer.lean` (the CSubset templates and row layout) |
| `In` | `spec/Store/C/Instance.lean` (`CStore.*_law`, the C side of each law) |

## 0. Design rules

1. **The two sides are symmetrical.** There must be no code or proof of the form
   "if side = buy, use container A or do X; else use container B or do Y".
   - There is one side container type, parameterized by the side `s`. Its order
     comes from one comparator, `ahead s p q` (`Ct:119`): for `buy` it is `q < p`
     (higher is better), for `sell` it is `p < q` (lower is better).
   - The book holds the sides as a pair indexed by side: `side[s]`, with the
     contra side `side[opp s]`.
   - Every operation, law and template is stated once, for any `s`. Bids and
     asks are the same instance at `s = buy` and at `s = sell`.
   - The same rule applies to the auxiliary containers (§6). The stop-trigger
     index, for example, is one instance per side.
   - §1 lists where the exchange splits by side today, and what replaces each split.
2. **The matcher sees only the abstract view.** Each law says that, under its
   precondition, the view after the call is a fixed function of the view before.
   A call outside its precondition is undefined. The matcher language checks the
   precondition first and raises `.contract` (`Ln:504-655`).
3. **Container laws belong to AMCC; coupling stays in the exchange.** Facts about
   one container (find, walk order, frame) are AMCC's. Invariants that relate
   containers ("every queued order is indexed") stay in the exchange's
   `Db.WF`/`Inv`, which it proves from AMCC's laws and `frame_disjoint`.
4. **Unproved laws are named hypotheses**, never `axiom`s (round decision 4).

## 1. Side symmetry: what the exchange splits today, and what replaces it

| Where | Split today | Symmetric form |
| --- | --- | --- |
| `spec/Step.lean:97-99` | The `Book` has separate `bids` and `asks` fields | `side : Side → List Level`. Step is the spec: a bridge `insertSide .buy = insertDesc` by `rfl` (PLAN-methodology D7) keeps `Step.lean` unchanged |
| `spec/Step.lean:214,225,244-250,284` | `insertAsc` / `insertDesc`; `match side` in `insertOrder`, contra and `setContra` | `insertSide s` ordered by `ahead s`; contra is `opp s` |
| `Ct:83,119,177` | Already symmetric: `side : Side → List LevelH`, `insertBy db sd` by `ahead sd` | Keep. `ahead` is the only place where the two sides differ |
| `Ln:158-166` | Already symmetric: `sideFirst/Next/Find/Insert/Remove` take the side as an argument | Keep |
| `DL:151-158` | `me_db` has separate `bids_{head,tail,n,root}` and `asks_*` fields | A side record per `s`. In print it may stay as two named field groups (see §5) |
| `DL:589-626,821-826` | `sideFns "bids" false ++ sideFns "asks" true`: 2 × 11 printed twins. The flag `wantSucc` picks predecessor or successor insertion | One template over `s`. The names and `wantSucc := (s = sell)` are computed from `s`, not chosen by a branch. It is proved once, for all `s` |
| `spec/Store/C/SideC.lean:60,1117,1121` | `SideD nm ws`, and twin lemmas `bids_find_spec` / `asks_find_spec` | One `SideD s` and one `find_spec s` |
| `spec/Store/C/Instance.lean:74,78`, `spec/Store/C/Coupled.lean:101` | `sideInsFn` / `sideRemFn : Side → Ident` map a side to a function name | A function of `s` inside the instance; the laws are stated for any `s` |
| `Pg:256` (`can_match`), `Pg:396` (`trigger`), `Pg:374` (`would_cross`), `Pg:387` (`mtl_lock`) | `ifte (side == buy) … …` with `>=` versus `<=`, or `sideFirst cSell` versus `cBuy` | `can_match` is `¬ ahead s rp p`; a stop triggers when `¬ ahead s stop tp`; both read `sideFirst (opp s)`. This needs the comparator as an expression or a store read (`ahead s a b`) |
| `Au:67,77,120,176` | `mktPxE sd` picks `2^63-1` or `0`; `u_vol` has `ifte sd == 0`; `scanSide`/`batchSide` are instantiated per literal side | The market price is "best possible for `s`", taken from the comparator. `u_vol(s, p)` admits a level when `¬ ahead s p lp` |
| PLAN-methodology D7 (`docs/PLAN-methodology.md:90`) | 53 pairs of bid/ask twin proofs, 1,417 lines (`prClass_passB/passA`, `sideOk_insertDesc/Asc`, `bidsSorted_iff/asksSorted_iff`, …) | Replaced by one lemma each, over `s` (estimated −650 lines) |

## 2. Instances the book needs

| Instance | Element | Owned fields (`DL:136-158`) | Parent | Order | Container |
| --- | --- | --- | --- | --- | --- |
| `orders` (pool) | order row `me_ord`: an `Order` payload (`DL:124`) | `live`, `free_next` (go away with `Stmt.alloc`) | db | none (handles) | `Stmt.alloc` / `free` |
| `levels` (pool) | level row `me_lvl`: `price` | `live`, `free_next` | db | none | `Stmt.alloc` / `free` |
| `queue[l]` | order handle | `q_next`, `q_prev`, `q_in`, `q_lvl`; on the parent: `q_head`, `q_tail`, `q_n`, `total` | level `l` (parent by pointer) | FIFO, arrival order; a reloaded iceberg goes to the tail (`Pg:272-273`) | `IList` |
| `side[s]`, `s ∈ {buy, sell}` | level handle | `side_next`, `side_prev`, `side_in`, `t_left`, `t_right`, `t_parent`, `t_red`; on db: `{s}_head`, `{s}_tail`, `{s}_n`, `{s}_root` | db | strictly by `ahead s` on `price` (best first): buy descending, sell ascending; unique price per side | `OrdList` (red-black tree threaded by a sorted list) |
| `index` | order handle, key `id` | `ix_hash`, `h_in`; on db: `ix_tab`, `ix_mask`, `index_n` | db | unordered; unique key | `HashIdx` (linear probing, backward-shift delete) |
| `stops` | order handle | `s_next`, `s_prev`, `s_in`; on db: `stops_head`, `stops_tail`, `stops_n` | db | arrival order | `IList` |
| `link` | `Option OrderH` per order | `link` | — | — | a scratch field today; replaced by the batch list (§6) |
| scalars | `ltp`, `ltp_has`, `clock`, `now` | db fields | db | — | plain fields |
| `scr` | `Nat → Int` words | `scr`, `scr_cap` | db | index | replaced by `Vec` (§6) |

## 3. Operations: signature, precondition, effect, law

Effects are on the view `Db` (`Ct:78-101`), and each law has the form
`view (op s …) = (view s).op …` under `pre…`. Laws are fields of `class Store`
(`Ct:311-356`); each has a C-side proof `CStore.*_law` (`In:1825-2054`), so they
are discharged today. `BStore` adds capacity and machine-fit guards to each
(`Cp:50`). Navigation reads are `StoreReads` (`Rd:53-78`), each on `WF ∧ Fits`.

### 3.1 Mutations

| `Ext` (`Ln` line) | Precondition (`Ct:263-280`) | Effect (`Ct:185-220`) | Law (`Ct`), C law (`In`) |
| --- | --- | --- | --- |
| `orderNew` (505) | `WF`; `BStore`: `count < cap` | a fresh `h`, dead before, now live with `blankOrder`, `link h := none`; nothing else changes | `orderAlloc_fresh` :312, `orderAlloc_law` :1952 |
| `levelNew p` (508) | `WF`; checked: `levelsUsed < count` | a fresh `l` with price `p`, empty queue, live | `levelAlloc_fresh` :317, `levelAlloc_law` :1977 |
| `orderFree h` (514) | live, not queued, not indexed, not a stop | `orders h := none`, erase from `oLive`, raise `oSeen` | `freeOrder_view` :322, :1921 |
| `levelFree l` (519) | live, empty queue, on no side | `levels l := none`, erase from `lLive`, `queue l := []` | `freeLevel_view` :324, :1925 |
| `setO f h v` (524) | live; if indexed, the id is unchanged | `orders h := some o'` | `writeOrder_view` :326, :1906. `visibleQty` goes through `db_o_set_visible`, which updates the level's `total` |
| `setLink h n` (533) | `h` live | `link h := n` | `setLink_view` :344, :1862 |
| `qInsertTail l h` (546) | `l` live, `h` live, `h` not queued, not a stop | `queue l := queue l ++ [h]` | `qInsertTail_view` :328, :1881 |
| `qRemove l h` (552) | `h ∈ queue l` | `queue l := (queue l).erase h` | `qRemove_view` :330, :1886 |
| `indexInsert h` (561) | live, not indexed, no indexed row has its id | `index := index ++ [h]` | `indexInsert_view` :332, :2048 |
| `indexRemove h` (567) | `h ∈ index` | `index := index.erase h` | `indexRemove_view` :334, :2054 |
| `sideInsert s l` (584) | live, on no side, no level on `s` at its price | `side s := insertBy s l (side s)` | `sideInsert_view` :336, :2036 (takes `SideInsSpec`, discharged) |
| `sideRemove s l` (591) | `l ∈ side s` | `side s := (side s).erase l` | `sideRemove_view` :338, :2042 (`SideRemSpec`) |
| `stopInsertTail h` (602) | live, not a stop, not queued | `stops := stops ++ [h]` | `stopInsertTail_view` :340, :1891 |
| `stopRemove h` (607) | `h ∈ stops` | `stops := stops.erase h` | `stopRemove_view` :342, :1896 |
| `setLtp`, `setClock`, `setNow` (611-618) | none (the clock and time are `≥ 0`) | set the scalar | :345-347; :1849, :1839, :1844 |
| `scrSet i x`, `stkSet i x` (621, 632) | `i < scrRoom` (resp. `frmRoom`), `WordFits x` | `scr i := x` | `scrSet_view` :349, :1825 |

### 3.2 Reads

| `Ext` / `Expr` | Precondition | Returns | Law (`Rd`) |
| --- | --- | --- | --- |
| `qFirst l` / `qNext l h` | `l` live / `h ∈ queue l` | `(queue l).head?` / `nextAfter (queue l) h` | `qFirst_view` :57, `qNext_view` :59 |
| `sideFirst s` / `sideNext s l` | — / `l ∈ side s` | `(side s).head?` / `nextAfter (side s) l` | :61, :63 |
| `sideFind s p` | `0 ≤ p < 2^64` | `(side s).find? (priceOf · == p)` | `sideFind_view` :55 |
| `indexFind id` | `id < 2^64` (`id < 0` returns none, `Ln:559`) | `index.find? (idOf · == id)` | `indexFind_view` :53 |
| `stopFirst` / `stopNext h` | — / `h ∈ stops` | `stops.head?` / `nextAfter stops h` | :65, :66 |
| `getO h f`, `link h`, `levelPrice l` | live | the row's field / link / price | `order_view` :68, `link_view` :70, `levelPrice_view` :71 |
| `levelQty l` | live | `levelTotal` = the visible sum of the queue (O(1) field) | `levelTotal_view` `Ct:356`, `In:2002`; how each operation changes it: `To:96-151` |
| `nOrders`, `nLevels`, `nStops` | — | `count`, `levelsUsed`, `stops.length` | :76-78 |
| `scrGet`, `stkGet`, `scrAbove n t`, `scrSelect n R` | `i < room`; `n ≤ scrRoom` | word; `countP (t < ·)`; `kthLargest` of the non-negative words | `Sc:66-110` (`kthLargest_mem/cut/eq/out`, `cut_unique`); C: `Se:382` `select_cut` |

`nextAfter` is defined at `Ct:172`. It walks to the element and returns the one after it.

## 4. Facts the matcher's proofs cite

**C** = a container law (it belongs in AMCC). **B** = a coupling invariant of the
book (it stays in the exchange's `Db.WF` or `Inv`, proved from the C laws plus
frame laws).

| Fact | Where stated today | Kind |
| --- | --- | --- |
| find after insert: a member of a list with distinct keys is what `find?` on its key returns (`find_key`); a level on a side is found by its price (`sideFind_of_mem`) | `Iv:67,80` | C (OrdList, HashIdx) |
| find result: `sideFind = some l → l ∈ side s ∧ price l = p`; `indexFind = some h → h ∈ index ∧ idOf h = id` | `spec/Refine/Insert.lean:172`, `Iv:86` | C |
| not found: `sideFind = none → ∀ x ∈ side s, price x ≠ p` (the index has the analogue `find?_eq_none`) | `spec/Refine/Insert.lean:177`, `spec/Refine/CancelAbs.lean:389` | C |
| after a remove it is not a member: `qRemove`, then not queued anywhere (`not_queued_qRemove`) | `Iv:97` | C (erase on a nodup list) + B (`queue_unique`) |
| walk order: `nextAfter (pre ++ x :: rest) x = rest.head?` on a nodup list; `nextAfter = some b → b ∈ xs` | `spec/Refine/Walks.lean:45,56`, `spec/Refine/Available.lean:82`, `spec/Refine/Fits.lean:1199` | C (IList, OrdList) |
| the walk lemmas `runs_walkQ`, `runs_walkLevels`, `runs_walkStops`, `runs_walkBatch`: a first/next loop visits exactly the list, in order | `spec/Refine/Walks.lean:239-373` | C (cursor law) + matcher IR |
| side sorted, side nodup: `Pairwise (ahead s)` on prices | `Ct:136`, `Iv:93` | C (OrdList invariant) |
| `insertBy` sorted / membership | `Lw:164,172` | C |
| list nodup: `queue_nodup`, `stops_nodup`, `index_nodup` | `Ct:130,133,139` | C |
| ids distinct in the index (`index_ids`) | `Ct:134` | C (unique-key HashIdx) |
| frame: each operation leaves every other field of `Db` alone (`(db.qRemove l h).levels = db.levels`, …) | `Pj` (one `simp` lemma per operation and field) | C (`frame_disjoint` across instances) |
| `levelTotal` maintenance per operation | `To:96-213` | C (an aggregate field kept by the IList operations) + B (`writeOrder` through `q_lvl`) |
| each operation keeps `WF` | `Lw:38-388` | B (from C plus frame) |
| members are live: `queue_live`, `index_live`, `side_live`, `stops_live` | `Ct:129,132,135,138` | B |
| one queue per order (`queue_unique`); sides disjoint (`side_disjoint`); stops are not queued (`stops_unqueued`) | `Ct:131,137,140` | B |
| live sets: `orders_live ↔ oLive`, `levels_live ↔ lLive`, nodup | `Ct:141-144` | C (allocator: live handle set) |
| index = queued (`index_queued`); a queued order sits at its own price and side (`queued_level`); no empty level on a side; every live level is on a side | `Iv:24-32` | B |
| lengths: `queue_len_le'`, `side_len_le`, `stops_len_le` (loop bounds) | `spec/Refine/Walks.lean:60,63`, `spec/Refine/Cascade.lean:145` | B (sub-list of a live set) |
| fresh alloc: the handle was dead; the new row is in `oLive`; nothing else changes | `Ct:312-321`, `Lw:357,388` | C (allocator) |
| scratch: `setScr` writes one word; the reads cover only `[0, n)` (`scr*_congr`) | `Sc:125-147` | C (Vec) |

## 5. Complexity and printed-C constraints

### 5.1 Complexity (no regression)

| Operation | Today | Required |
| --- | --- | --- |
| `qInsertTail`, `qRemove`, `qFirst/qNext`, `stop*`, `setO`, `setLink`, scalars | O(1) | O(1) |
| `sideInsert`/`Remove`/`Find` | O(log L) red-black | O(log L) |
| `sideFirst/Next` | O(1) through the threaded list | O(1) |
| `indexFind`/`Insert`/`Remove` | O(1) expected; probe ≤ `index_n + 1` | O(1) expected; growth inside the call amortized O(1) (A5; report p99/p99.9 of the rehash spike) |
| `orderNew`/`levelNew`/`free` | O(1) free-list pop | O(1) `pool_alloc` (at most 2,682 steps including growth; `pool_free` 15) |
| `scrSelect`/`scrAbove` | O(n) radix, 8 digit passes | O(n) |
| `levelQty` | O(1) field | O(1) |

- **Row size.** `store_db.c:21` asserts `sizeof(me_ord) == 224` (the payload
  figure in GATE-7f is 216 B), `me_lvl` 112, `me_db` 176. The user accepted
  GATE-7f's 5% FIFO cost of the last row growth, with no packing. Treat 224/112
  as ceilings: a new link pair (for example `exp_next`/`exp_prev`) costs +16 B
  and must be measured.
- **Gate G-P.** `scripts/gate6b-bench.sh` and `kernel-bench.sh` ns/op must stay
  within +5% (submit, cancel, cross) on both hosts.
- **Loops.** Every loop is `forN` over a count the structure keeps (the tree's
  `n`, `index_n`). There is no fixed-size container and no budget constant.

### 5.2 Printed C that must stay byte-identical (`engine/store_gen.h`)

Struct field order is that of `DL:136-158`. The function prototypes are:

| Group (`DL`) | Prototypes |
| --- | --- |
| pools (:180-282; donate/reclaim/init go at A4, on purpose) | `void db_init(struct me_db *db)`; `void db_order_donate(struct me_db *db, struct me_ord *o)`; `void db_level_donate(struct me_db *db, struct me_lvl *l)`; `struct me_ord *db_order_alloc(struct me_db *db)`; `void db_order_free(struct me_db *db, struct me_ord *o)`; `struct me_lvl *db_level_alloc(struct me_db *db, uint64_t price)`; `void db_level_free(struct me_db *db, struct me_lvl *l)`; `struct me_ord *db_order_reclaim(struct me_db *db)`; `struct me_lvl *db_level_reclaim(struct me_db *db)` |
| `IList` (:287-336) | `void db_q_insert_tail(struct me_lvl *l, struct me_ord *o)`; `void db_q_remove(struct me_lvl *l, struct me_ord *o)`; `void db_o_set_visible(struct me_ord *o, uint64_t v)`; `void db_stop_insert_tail(struct me_db *db, struct me_ord *o)`; `void db_stop_remove(struct me_db *db, struct me_ord *o)`. These come from the generic `listInsertTail`/`listRemove` (parent by lvalue) plus the `total` update |
| `OrdList`, `{s} ∈ {bids, asks}` (:354-626) | `void db_{s}_rot_left/rot_right(struct me_db *db, struct me_lvl *x)`; `void db_{s}_ins_fix(…, struct me_lvl *z)`; `struct me_lvl *db_{s}_place(…, struct me_lvl *x)`; `void db_{s}_transplant(…, struct me_lvl *u, struct me_lvl *v)`; `struct me_lvl *db_{s}_min(…, struct me_lvl *x)`; `struct me_lvl *db_{s}_del_fix(…, struct me_lvl *x, struct me_lvl *xp)`; `void db_{s}_tree_remove(…, struct me_lvl *z)`; `struct me_lvl *db_{s}_find(…, uint64_t k)`; `void db_{s}_insert(…, struct me_lvl *l)`; `void db_{s}_remove(…, struct me_lvl *l)` |
| `HashIdx` (:642-694) | `struct me_ord *db_index_find(struct me_db *db, uint64_t k, uint32_t hv)`; `uint32_t db_index_slot(struct me_db *db, struct me_ord *o)`; `void db_index_insert(struct me_db *db, struct me_ord *o, uint32_t hv)`; `void db_index_remove(struct me_db *db, struct me_ord *o)` |
| scratch (:720-818; goes with `Vec`, on purpose) | `void db_scr_set(struct me_db *db, uint64_t i, uint64_t x)`; `uint64_t db_scr_get(…, uint64_t i)`; `uint64_t db_scr_above(…, uint64_t n, uint64_t t)`; `uint64_t db_scr_select(…, uint64_t n, uint64_t r)` |

- **The side twins under rule 0.1.** Stage 1 is one `OrdList` template taking
  `s`, which computes the names `db_{s}_*`, the fields `{s}_*` and
  `wantSucc = (s = sell)` from `s`. It prints the same 22 functions byte for
  byte and is proved once. Stage 2 (optional, an intended and listed change) is
  a single `db_side_*(db, s, …)` over `side[2]`.
- **Not templates.** The navigation reads and field accessors are
  `store_adapter.c`'s `st_*` (`engine/store.h`). They read the link fields
  directly, and their names stay.

## 6. Auxiliary containers the matcher needs

The direction: the matcher uses AMCC like a relational database. It collects
rows into lists, then walks, removes or cancels them, with no link tricks. Each
item below gets a `Db` field with functional and frame laws in the contract
(proved against at once), a CSubset template, and a C-side law carried as a
named hypothesis until it is proved. Ranks are from PLAN-amcc-foundation §3.

| # | Container | Replaces today | Operations | Facts needed | Priority |
| --- | --- | --- | --- | --- | --- |
| X1 | **`Vec`**: a run-time-sized array allocated per call | `scr`, `scrRoom`, `frmRoom`, `oSeen` (`Ct:98-101,233-239`); the 3·cap scratch block; `scr*`/`stk*` (`Ln:621-655`) | `new n`, `get i`, `set i x`, `push x`, `pop`, `len`, `free`; on a `Vec Int`, `above n t` and `select n R` | `get_set_same/other`; `len_push`, `pop_push`; `get` out of range is a precondition; frame (no other container changes); `select` is a cut (`Sc:72-106`, `Se:382`) | **1** (B1) |
| X2 | **Cascade frame stack**: `Vec (Nat × Nat)` used as a stack | frames `(i, e)` written into scratch words from `base = count` (`Pg:490-543`) and the `oSeen` high-water mark | `push`, `pop`, `top`, `isEmpty` | LIFO laws; depth ≤ #stops; frame | **1** (B1) |
| X3 | **Pending / triggered-stop batch**: an `IList` of order rows, one per cascade level (or one list plus a level tag in X2) | the `link` chain (`setLink`, `Pg:518-528`) and **the `timestamp` overwritten as a level marker** (`curPend`, `Pg:483`) | `insertTail`, `first`, `popFront`, `next`, `remove`, `isEmpty` | arrival order is kept (stop-list order); a member is not in `stops` or any `queue` (B); membership frame: other lists' fields are untouched, so the row can also be in `stops` at once | **1** (with B1; removes leaks §1.3) |
| X4 | **Auction leftover batch**: the same `IList` type as X3 | the `link` chain of market orders taken off the market levels (`Au:174-196`) | as X3 | as X3; order = side then FIFO | 1 (comes with X3) |
| X5 | **FOK dry-run / STP candidate list**: an `IList` of rows collected during a walk | `fok_fill` sums on the fly and can only stop (`Pg:339-369`); STP resolves at the head, one interaction per iteration (`Pg:289-294`) | `insertTail` during a `qFirst/qNext` walk; `walk`; `remove` each (cancel/free); `clear` | after the walk, contents = the filter of the walked orders, in walk order; removing from the candidates leaves `queue`, `index` and `side` alone; cancelling a member is then `qRemove` + `indexRemove` + `free` under the book's laws | new (user direction); ranked after X1, alongside rank 6 |
| X6 | **Stop-trigger index, per side**: `stopIdx[s]`, an `OrdList` on `stopPrice` ordered by `ahead (opp s)` (first to trigger first), with an `IList` per price | scanning the whole stop list per trade (`Pg:512-522`, `spec/Refine/StopFind.lean`) | `insert`, `remove`, `popTriggered s tp` (the prefix with `¬ ahead s stop tp`), and an arrival sequence key | the triggered set = `stops.filter (trigger tp)`, in **arrival** order (merge by sequence key: X1 plus a sort); symmetric in `s`; coupling (B): `stops = ⋃ s stopIdx[s]` | **2** (B2); GATE-7 S12/S13 is the regression case |
| X7 | **Expiry index**: an `OrdList` on `expireTime` with an `IList` per time, plus a list of DAY orders; a second link pair `exp_next`/`exp_prev` on the row | the full book walk in `me_time` (`Pg:729-757`) and in mass cancel | `insert`, `remove`, `popUpTo t`, `drainDay` | expired set = the book's orders with `expSel` (`Pg:722`); **report order** is book order (bids, asks, stops), so the expired set must be re-ordered (X1 sort) or the spec must change; frame with the queue links (composition of two link pairs on one row) | **3** (B3) |
| X8 | **Pro-rata per-level aggregates**: fields on the level row, kept like `total` | two queue walks per class (`PR:13-31`, walk 1: `V`, top, `cnt`) | kept by `qInsertTail`/`qRemove`/`setO` | a `To`-style law per field and per operation | **4** (B4) |
| X9 | **Auction volume curve**: `Vec` of `(price, cumBuy, cumSell)` built in one pass | `u_vol` re-walks both sides for every candidate in each of 4 `u_scan` passes (`Au:69-125`) | `build` (one walk of `side[buy]`, `side[sell]`), `get`, `len` | `curve[i]` = `(c_i, u_vol buy c_i, u_vol sell c_i)`; candidates in price order; symmetric in `s` | **5** (B5) |
| X10 | Dry-run prefix sums over levels (FOK, min qty, MTL) | the walk stops when filled | `prefix(s, p)` | sum law | 6, only if profiling shows a need |

## 7. Allocation needs

All allocation is `Stmt.alloc x T` / `Stmt.free p` inside entry calls. An
allocator oracle decides success, instantiated from `Valloc.Pool`/`Heap` (round
decisions 2-3).

| What | Allocated when | Freed when | On refusal |
| --- | --- | --- | --- |
| order row `me_ord` | `orderNew` (submit, auction submit; `Pg:610`, `Au:302`) | `orderFree` (fill, cancel, expiry, kill, mass cancel) | `NULL` → `me_trap(ME_TRAP_MEMORY)` (`EarlyStop`) |
| level row `me_lvl` | `levelNew` in `insert_order` (`Pg:247`) | `levelFree` when the queue empties (`drop_resting`, `unbook`) | trap |
| index table | first insert, and on growth inside `indexInsert` (A5: allocate, rehash, free the old one) | on growth; at release | trap. `me_reserve`/`ix_cap` go |
| per-call `Vec`s (X1, X2, X9) and candidate/batch lists (X3-X5) | at the start of the call or function that uses them | before the call returns (frame: nothing else changes) | trap |
| index rows of X6/X7 (`OrdList` nodes per key) | on the first order at a new key | when the key's list empties | trap |

- **Refusal.** The oracle refuses only when the region source gave nothing
  (`grow_none` / `Pool.alloc_none`). The C engine then traps, fail-stop; it never
  rejects.
- **Determinism.** It rests on the logical admission cap, `BStore.cap`
  (`Cp:50`, ≤ `2^32 - 2`), which stays as the quota.
- **What the laws must state.** `alloc` returns a dead handle that becomes live,
  with a cleared row and cleared container links (as `Ct:312-316` clears
  `link`), and changes nothing else. `free` erases only that handle. In
  CSubset, a fresh block extends the footprint (`allocBlock_frame`).
