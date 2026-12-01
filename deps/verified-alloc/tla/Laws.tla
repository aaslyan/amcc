-------------------------------- MODULE Laws --------------------------------
(***************************************************************************)
(* The invariants and action properties TLC checks of Valloc.  Each is    *)
(* named after what it mirrors:                                            *)
(*   Inv_*   a field of Valloc.Model.Inv (Valloc/Model/Inv.lean)           *)
(*   Repr_*  the C's bitmaps against the model's lists (Valloc.Refine)     *)
(*   ViewWF_*    a field of View.WF (Valloc/Contract.lean)                     *)
(*   PInv_*  a field of Valloc.Model.PInv (Valloc/Model/Pool.lean)         *)
(*   Heap_*  a Heap law, Pool_* a Pool law (Valloc/Contract.lean)          *)
(* docs/TLA.md has the table.                                              *)
(***************************************************************************)
EXTENDS Valloc

ASSUME ROWS > 0 => (IsPow2(ROWALIGN) /\ ROWSIZE > 0 /\ ROWSIZE % ROWALIGN = 0)

(* Facts about the mapping that the good-fit proof uses (Params.lean),
   checked over every size the configuration can produce. *)
ASSUME \A s \in 1..MAXREG :
          ClassLow(InsertClass(s)) <= s /\ s < ClassLow(InsertClass(s) + 1)
ASSUME \A t \in {x \in 16..MAXREG : x % 4 = 0} :
          t <= ClassLow(SearchClass(t)) /\ ClassLow(SearchClass(t)) <= t + t \div SL
ASSUME ClassLow(CLASSES) = MAXREG

(* Heap.slack_le: n + n / 2^slBits + 2 al + 5 overhead.  The law's
   constants hold for slBits = 5 only; see Slack.tla. *)
Heap_SlackLe ==
    \A n \in 1..MAXREQ, al \in {2^k : k \in 0..(FLC + FLSHIFT)} :
        Slack(n, al) <= n + n \div SL + 2 * al + 5 * HDR
ASSUME SLL = 5 => Heap_SlackLe

-----------------------------------------------------------------------------
(* Inv: each region is tiled, blocks are well sized, lists are exact. *)

Regs == DOMAIN h.regions
Blocks == AllBlocks(h)
Span(b) == Blk(b.addr, HDR + b.size)

Chain(R) ==
    LET bs == R.blocks IN
    /\ bs[1].addr = RStart(R)
    /\ \A k \in 1..(Len(bs) - 1) : bs[k + 1].addr = Stop(bs[k])
    /\ Stop(bs[Len(bs)]) = Sentinel(R)

Inv_LenPos    == \A i \in Regs : 0 < h.regions[i].len
Inv_LenLe     == \A i \in Regs : h.regions[i].len <= MAXREG
Inv_Shape     == \A i \in Regs : Big(h.regions[i]) =>
                    h.regions[i].blocks # <<>> /\ Chain(h.regions[i])
Inv_Small     == \A i \in Regs : ~Big(h.regions[i]) => h.regions[i].blocks = <<>>
Inv_Sizes     == \A b \in Blocks : BMIN <= b.size /\ b.size % 8 = 0
Inv_Granule   == \A b \in Blocks : b.addr % 8 = 0
Inv_NoAdjFree == \A i \in Regs : LET bs == h.regions[i].blocks IN
                    \A k \in 1..(Len(bs) - 1) : ~(bs[k].free /\ bs[k + 1].free)
Inv_Disjoint  == \A i, k \in Regs : i # k => Disjoint(RBlk(h.regions[i]), RBlk(h.regions[k]))
Inv_Spans     == \A x, y \in Blocks : x # y => Disjoint(Span(x), Span(y))
Inv_ClassLt   == \A b \in Blocks : InsertClass(b.size) < CLASSES
Inv_Lists     == \A c \in 0..(CLASSES - 1) :
                    Range(h.lists[c]) = {b.addr : b \in {x \in Blocks : x.free /\ InsertClass(x.size) = c}}
Inv_Nodup     == \A c \in 0..(CLASSES - 1) : Len(h.lists[c]) = Cardinality(Range(h.lists[c]))
Inv_Live      == h.live = {Payload(b) : b \in {x \in Blocks : ~x.free}}

(* The C's bitmaps: a bit is set exactly when its list (or level) is
   non-empty, and the bitmap search finds the class the model's scan finds. *)
Repr_Bitmaps ==
    /\ \A c \in 0..(CLASSES - 1) : ((c % SL) \in h.slbm[c \div SL]) <=> h.lists[c] # <<>>
    /\ \A f \in 0..(FLC - 1) : (f \in h.flbm) <=> h.slbm[f] # {}
Repr_Search == \A ci \in 0..(CLASSES - 1) : Search(h, ci) = ModelSearch(h, ci)

-----------------------------------------------------------------------------
(* View.WF: what the caller sees. *)

ViewWF_RegionsDisjoint == Inv_Disjoint
ViewWF_LiveDisjoint    == \A a, b \in h.live : a # b => Disjoint(a, b)
ViewWF_LiveWithin      == \A b \in h.live : \E r \in ViewRegions(h) : Within(b, r)
ViewWF_LivePos         == \A b \in h.live : b.size > 0

(* Every live block is owned once: by the user or as a pool chunk. *)
ChunkAddrs == {c.addr : c \in Range(pool.chunks)}
Live_Owned ==
    /\ {b.addr : b \in h.live} = user \cup ChunkAddrs
    /\ user \cap ChunkAddrs = {}

-----------------------------------------------------------------------------
(* PInv and the pool's state laws. *)

Row(a) == Blk(a, ROWSIZE)
AllSlots == UNION {Range(Slots(c.addr)) : c \in Range(pool.chunks)}

PInv_ChunkOk  == \A c \in Range(pool.chunks) : c.addr % ROWALIGN = 0 /\ ChunkBytes <= c.size
PInv_Disjoint == /\ Len(pool.chunks) = Cardinality(Range(pool.chunks))
                 /\ \A c, d \in Range(pool.chunks) : c # d => Disjoint(c, d)
PInv_CurOk    == pool.cur # NONE =>
                    pool.next <= ROWS /\ \E c \in Range(pool.chunks) : c.addr = pool.cur
(* live ++ free ++ fresh is a permutation of the chunks' rows. *)
PInv_Perm ==
    /\ Cardinality(pool.live) + Len(pool.free) + Len(Fresh(pool)) = ROWS * Len(pool.chunks)
    /\ pool.live \cup Range(pool.free) \cup Range(Fresh(pool)) = AllSlots

Pool_ChunksLive   == Range(pool.chunks) \subseteq h.live           \* Linked
Pool_RowsInChunks == \A a \in pool.live : \E c \in Range(pool.chunks) :
                        Within(Row(a), c) /\ (a - c.addr) % ROWSIZE = 0
Pool_RowAligned   == \A a \in pool.live : a % ROWALIGN = 0
Pool_RowsNodup    == \A a, b \in pool.live : a # b => Disjoint(Row(a), Row(b))
(* alloc_avail: with a row available, alloc succeeds and leaves the heap. *)
Pool_AllocAvail   == Avail(pool) > 0 =>
                        \A o \in PoolAllocOutcomes(pool, h) : o.res # NONE /\ o.H = h

HeapInvariants ==
    /\ Inv_LenPos /\ Inv_LenLe /\ Inv_Shape /\ Inv_Small /\ Inv_Sizes /\ Inv_Granule
    /\ Inv_NoAdjFree /\ Inv_Disjoint /\ Inv_Spans /\ Inv_ClassLt /\ Inv_Lists
    /\ Inv_Nodup /\ Inv_Live /\ Repr_Bitmaps /\ Repr_Search
    /\ ViewWF_RegionsDisjoint /\ ViewWF_LiveDisjoint /\ ViewWF_LiveWithin /\ ViewWF_LivePos /\ Live_Owned

-----------------------------------------------------------------------------
(* Action properties: the laws that relate a step's before and after.
   Each is checked on every transition TLC generates. *)

LiveIn(H, R)  == {b \in H.live : Within(b, R)}
Starts(H, R)  == {R.addr} \cup {BStop(b) : b \in LiveIn(H, R)}
ExtEnd(H, R, x) == Min({BStop(R)} \cup {b.addr : b \in {y \in LiveIn(H, R) : y.addr >= x}})
(* The largest free extent of the view: inside a region, avoiding live blocks. *)
MaxFree(H) == Max({0} \cup UNION {{ExtEnd(H, R, x) - x : x \in Starts(H, R)} : R \in ViewRegions(H)})
ViewFree(H, e) == (\E r \in ViewRegions(H) : Within(e, r)) /\ \A b \in H.live : Disjoint(e, b)

E == ev'

Heap_AddRegionView ==
    E.op = "add" =>
        IF FreshR(h, E.r)
        THEN ViewRegions(h') = ViewRegions(h) \cup {E.r} /\ h'.live = h.live
        ELSE h' = h

(* alloc_some: aligned, at least n bytes, the only change (the region the
   source gave, if it grew, is the other). *)
Heap_AllocSome ==
    E.op = "alloc" /\ E.res # NONE =>
        /\ E.res % E.al = 0
        /\ \E b \in h'.live :
              /\ b.addr = E.res /\ E.n <= b.size /\ b \notin h.live
              /\ h'.live = h.live \cup {b}
        /\ ViewRegions(h') = ViewRegions(h) \cup E.grew

(* alloc_none, good fit: the attempt over the current regions fails only if
   no free extent has slack n al bytes. *)
Heap_AllocNone ==
    E.op = "alloc" /\ E.n > 0 /\ IsPow2(E.al) /\ ~E.fit1 => MaxFree(h) < Slack(E.n, E.al)

(* alloc_addRegion: after adding a fresh region of growSize bytes, the
   request succeeds. *)
Heap_AllocAddRegion ==
    E.op = "alloc" /\ E.grew # {} /\
    (\A r \in E.grew : GrowSize(E.n, E.al) <= r.size /\ r.size <= MAXREG)
        => E.res # NONE

(* tlsf_alloc fails only if no block fits and growth failed. *)
Heap_AllocGrowNone ==
    E.op = "alloc" /\ E.res = NONE /\ Valid(E.n, E.al) =>
        ~E.fit1 /\ (~HAS_SRC \/ E.srcFail \/ GrowSize(E.n, E.al) > MAXREG)

(* free_view: freeing a live block removes exactly it ... *)
Heap_FreeView ==
    E.op = "free" =>
        E.b \in h.live /\ h'.live = h.live \ {E.b} /\ ViewRegions(h') = ViewRegions(h)

(* ... and its bytes are a free extent again. *)
Heap_FreeRestores == E.op = "free" => ViewFree(h', E.b)

Pool_AllocSome ==
    E.op = "palloc" /\ E.res # NONE =>
        /\ E.res \notin pool.live
        /\ pool'.live = pool.live \cup {E.res}
        /\ \/ h' = h /\ pool'.chunks = pool.chunks /\ Avail(pool') + 1 = Avail(pool)
           \/ /\ Avail(pool) = 0 /\ Avail(pool') + 1 = ROWS
              /\ \E c \in h'.live :
                    /\ c.addr = E.res /\ c \notin h.live
                    /\ h'.live = h.live \cup {c}
                    /\ pool'.chunks = <<c>> \o pool.chunks

Pool_AllocNone ==
    E.op = "palloc" /\ E.res = NONE =>
        Avail(pool) = 0 /\ ~Fit(h, ChunkBytes, ROWALIGN).ok

Pool_FreeView ==
    E.op = "pfree" =>
        /\ E.a \in pool.live
        /\ pool'.live = pool.live \ {E.a} /\ pool'.chunks = pool.chunks
        /\ Avail(pool') = Avail(pool) + 1

Pool_ReserveView ==
    E.op = "reserve" =>
        LET m == Len(pool'.chunks) - Len(pool.chunks)
            cs == SubSeq(pool'.chunks, 1, m)
        IN /\ pool'.live = pool.live
           /\ m >= 0
           /\ SubSeq(pool'.chunks, m + 1, Len(pool'.chunks)) = pool.chunks
           /\ Range(cs) \cap h.live = {}
           /\ h'.live = h.live \cup Range(cs)

Pool_ReserveOk   == E.op = "reserve" /\ E.ok => E.k <= Avail(pool')
Pool_ReserveFail == E.op = "reserve" /\ ~E.ok => ~Fit(h', ChunkBytes, ROWALIGN).ok

Pool_DestroyView ==
    E.op = "destroy" =>
        /\ pool' = EmptyPool /\ Avail(pool') = 0
        /\ h'.live = h.live \ Range(pool.chunks)

(* One temporal property per law, so TLC names the one that fails. *)
Prop_Heap_AddRegionView == [][Heap_AddRegionView]_vars
Prop_Heap_AllocSome == [][Heap_AllocSome]_vars
Prop_Heap_AllocNone == [][Heap_AllocNone]_vars
Prop_Heap_AllocAddRegion == [][Heap_AllocAddRegion]_vars
Prop_Heap_AllocGrowNone == [][Heap_AllocGrowNone]_vars
Prop_Heap_FreeView == [][Heap_FreeView]_vars
Prop_Heap_FreeRestores == [][Heap_FreeRestores]_vars
Prop_Pool_AllocSome == [][Pool_AllocSome]_vars
Prop_Pool_AllocNone == [][Pool_AllocNone]_vars
Prop_Pool_FreeView == [][Pool_FreeView]_vars
Prop_Pool_ReserveView == [][Pool_ReserveView]_vars
Prop_Pool_ReserveOk == [][Pool_ReserveOk]_vars
Prop_Pool_ReserveFail == [][Pool_ReserveFail]_vars
Prop_Pool_DestroyView == [][Pool_DestroyView]_vars

=============================================================================
