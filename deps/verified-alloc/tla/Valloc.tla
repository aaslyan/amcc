------------------------------- MODULE Valloc -------------------------------
(***************************************************************************)
(* The TLSF heap and the fixed-size pool of alloc.h, with the region      *)
(* protocol, at small scale.  It follows the Lean model                   *)
(* (Valloc/Model/Heap.lean, Pool.lean) step for step and adds what the    *)
(* Lean model leaves to the refinement: the two bitmaps and the C's       *)
(* bitmap search.                                                          *)
(*                                                                         *)
(* Byte-level constants are the C's (header 16, granule 8, minimum block   *)
(* 16, the alignment gap 32 + ..., need = adjust + al + 24).  The class    *)
(* mapping is the C's with SL_INDEX_COUNT_LOG2 = SLL and FL_INDEX_COUNT =  *)
(* FLC as parameters (C: 5 and 24), so small regions use several first-   *)
(* and second-level classes.  SMALL_BLOCK_SIZE = 4 * 2^SLL and the        *)
(* largest region is 2^(FLC + SLL + 1) (C: 128 and 2^30).                 *)
(*                                                                         *)
(* The laws are checked in two forms: state invariants (Inv, View.WF,     *)
(* PInv, the pool's state laws) and action properties over the event      *)
(* variable ev (alloc_some, alloc_none, free_view, ...).  ev is a history *)
(* variable; the configurations exclude it from the state VIEW.           *)
(***************************************************************************)
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC

CONSTANTS
    SLL,        \* second-level bits (C: 5)
    FLC,        \* first-level count (C: 24)
    HAS_SRC,    \* the heap has a region source (tlsf_init with src != NULL)
    GROW,       \* grow_bytes
    SBASES,     \* addresses the source may return (aligned to 16)
    UBASES,     \* addresses a user may pass to tlsf_add_region
    LENS,       \* lengths a user may pass to tlsf_add_region
    MAXREGS,    \* most regions in one run (the source fails beyond it)
    NS, ALS,    \* request sizes and alignments for tlsf_alloc
    ROWSIZE, ROWALIGN, ROWS, KS,  \* the pool (ROWS = 0: no pool)
    MUTATION    \* "none", or a deliberate bug: "nomerge", "trim", "noalign",
                \* "skipclass"

VARIABLES h, user, pool, ev
vars == <<h, user, pool, ev>>

-----------------------------------------------------------------------------
(* Parameters (docs/DESIGN.md section 2) *)

HDR    == 16
BMIN   == 16
SL     == 2^SLL
FLSHIFT == SLL + 2
SMALL  == 2^FLSHIFT
CLASSES == FLC * SL
MAXREG == 2^(FLC + FLSHIFT - 1)
MAXREQ == MAXREG
NONE   == -1

Min(S) == CHOOSE x \in S : \A y \in S : x <= y
Max(S) == CHOOSE x \in S : \A y \in S : x >= y
Range(s) == {s[k] : k \in DOMAIN s}

RECURSIVE Log2(_)
Log2(s) == IF s < 2 THEN 0 ELSE 1 + Log2(s \div 2)

IsPow2(al) == \E k \in 0..(FLC + FLSHIFT) : al = 2^k

(* The size-class mapping (Params.lean, alloc.h tlsf_insert_class). *)
InsertClass(s) ==
    IF s < SMALL THEN s \div 4
    ELSE (Log2(s) - (FLSHIFT - 1)) * SL + (s \div 2^(Log2(s) - SLL)) - SL
SearchRound(t) == IF t < SMALL THEN t ELSE t + (2^(Log2(t) - SLL) - 1)
SearchClass(t) == InsertClass(SearchRound(t))
ClassLow(c) ==
    IF c < SL THEN 4 * c ELSE (SL + (c % SL)) * 2^((c \div SL) + FLSHIFT - SLL - 1)

Adjust(n)  == LET r == ((n + 7) \div 8) * 8 IN IF r < 16 THEN 16 ELSE r
Need(n, al) == IF al <= 8 THEN Adjust(n) ELSE Adjust(n) + al + 24
Pad(a)     == (8 - (a % 8)) % 8
Gap(a, al) == 32 + ((al - ((a + HDR + 32) % al)) % al)
Valid(n, al) == n > 0 /\ IsPow2(al) /\ n + al <= MAXREQ

(* Fit.lean slack and Heap.lean growSize, with the class rounding t / 32
   written t / 2^SLL.  The C's tlsf_grow uses t >> 5, the same for SLL = 5. *)
Slack(n, al)    == Need(n, al) + Need(n, al) \div SL + 46
GrowSize(n, al) == Need(n, al) + Need(n, al) \div SL + 64
GrowBytes(n, al) ==
    LET g == IF GROW > GrowSize(n, al) THEN GROW ELSE GrowSize(n, al)
    IN IF g > MAXREG THEN MAXREG ELSE g

-----------------------------------------------------------------------------
(* Blocks and regions (Heap.lean) *)

Blk(a, s)      == [addr |-> a, size |-> s]
BStop(b)       == b.addr + b.size                \* Blk.stop
Stop(b)        == b.addr + HDR + b.size          \* Block.stop: next header
Payload(b)     == Blk(b.addr + HDR, b.size)
RBlk(R)        == Blk(R.base, R.len)
RStart(R)      == R.base + Pad(R.base)
Usable(R)      == ((R.len - Pad(R.base)) \div 8) * 8
Sentinel(R)    == RStart(R) + Usable(R) - HDR
Big(R)         == Pad(R.base) + 48 <= R.len

Disjoint(a, b) == BStop(a) <= b.addr \/ BStop(b) <= a.addr
Within(a, r)   == r.addr <= a.addr /\ BStop(a) <= BStop(r)

AllBlocks(H) == UNION {Range(H.regions[i].blocks) : i \in DOMAIN H.regions}
Loc(H, a) == UNION {{<<i, j>> : j \in {k \in DOMAIN H.regions[i].blocks :
                                         H.regions[i].blocks[k].addr = a}}
                    : i \in DOMAIN H.regions}
ViewRegions(H) == {RBlk(H.regions[i]) : i \in DOMAIN H.regions}

-----------------------------------------------------------------------------
(* Free lists and bitmaps (alloc.h tlsf_link / tlsf_unlink) *)

Push(H, b) ==
    LET c == InsertClass(b.size) IN
    [H EXCEPT !.lists[c] = <<b.addr>> \o @,
              !.flbm = @ \cup {c \div SL},
              !.slbm[c \div SL] = @ \cup {c % SL}]

UnlinkAt(H, a, c) ==
    LET l   == SelectSeq(H.lists[c], LAMBDA x : x # a)
        fl  == c \div SL
        sl2 == IF l = <<>> THEN H.slbm[fl] \ {c % SL} ELSE H.slbm[fl]
    IN [H EXCEPT !.lists[c] = l,
                 !.slbm[fl] = sl2,
                 !.flbm = IF sl2 = {} THEN @ \ {fl} ELSE @]

Unlink(H, b) == UnlinkAt(H, b.addr, InsertClass(b.size))

(* tlsf_search: the bitmap search, as the C does it. *)
Search(H, ci) ==
    LET fl == ci \div SL
        m  == {x \in H.slbm[fl] : x >= ci % SL}
        f  == {x \in H.flbm : x > fl}
    IN IF m # {} THEN fl * SL + Min(m)
       ELSE IF f = {} THEN NONE
       ELSE IF H.slbm[Min(f)] = {} THEN NONE
       ELSE Min(f) * SL + Min(H.slbm[Min(f)])

(* State.search in the Lean model: the first non-empty list at or above ci. *)
ModelSearch(H, ci) ==
    LET S == {c \in ci..(CLASSES - 1) : H.lists[c] # <<>>}
    IN IF S = {} THEN NONE ELSE Min(S)

-----------------------------------------------------------------------------
(* The heap operations (Heap.lean allocate, release, addRegion) *)

EmptyHeap == [regions |-> <<>>,
              lists   |-> [c \in 0..(CLASSES - 1) |-> <<>>],
              flbm    |-> {},
              slbm    |-> [f \in 0..(FLC - 1) |-> {}],
              live    |-> {}]

ReplaceRange(H, i, lo, hi, pieces) ==
    [H EXCEPT !.regions[i].blocks =
        SubSeq(@, 1, lo - 1) \o pieces \o SubSeq(@, hi + 1, Len(@))]

Fail(H) == [ok |-> FALSE, addr |-> NONE, H |-> H]

(* Carve the request out of the head of class list f (carveLead, carveTrail). *)
Carve(H, f, n, al) ==
    LET a     == Head(H.lists[f])
        ij    == CHOOSE ij \in Loc(H, a) : TRUE
        i     == ij[1]
        j     == ij[2]
        b     == H.regions[i].blocks[j]
        H1    == UnlinkAt(H, a, f)
        al2   == IF MUTATION = "noalign" THEN 1 ELSE al   \* bug: skip the lead
        g     == Gap(b.addr, al)
        lead  == IF al2 <= 8 THEN <<>>
                 ELSE <<[addr |-> b.addr, size |-> g - HDR, free |-> TRUE]>>
        r     == IF al2 <= 8 THEN b
                 ELSE [addr |-> b.addr + g, size |-> b.size - g, free |-> TRUE]
        H2    == IF al2 <= 8 THEN H1 ELSE Push(H1, lead[1])
        s     == Adjust(n)
        split == IF MUTATION = "trim" THEN s + HDR <= r.size
                 ELSE s + HDR + BMIN <= r.size
        u     == [addr |-> r.addr, size |-> IF split THEN s ELSE r.size, free |-> FALSE]
        tr    == [addr |-> r.addr + HDR + s, size |-> r.size - s - HDR, free |-> TRUE]
        H3    == IF split THEN Push(H2, tr) ELSE H2
        H4    == ReplaceRange(H3, i, j, j,
                     lead \o <<u>> \o (IF split THEN <<tr>> ELSE <<>>))
    IN [ok |-> TRUE, addr |-> u.addr + HDR,
        H |-> [H4 EXCEPT !.live = @ \cup {Payload(u)}]]

(* One attempt over the current regions (tlsf_fit; the laws' Heap.alloc). *)
Fit(H, n, al) ==
    IF ~Valid(n, al) THEN Fail(H)
    ELSE LET ci == SearchClass(Need(n, al)) + (IF MUTATION = "skipclass" THEN 1 ELSE 0) IN
         IF ci >= CLASSES THEN Fail(H)
         ELSE LET f == Search(H, ci) IN
              IF f = NONE THEN Fail(H) ELSE Carve(H, f, n, al)

(* tlsf_free: merge with both free neighbours, push the result. *)
Release(H, p) ==
    LET ij  == CHOOSE ij \in Loc(H, p - HDR) : TRUE
        i   == ij[1]
        j   == ij[2]
        bs  == H.regions[i].blocks
        b   == bs[j]
        pf  == MUTATION # "nomerge" /\ j > 1 /\ bs[j - 1].free
        nf  == MUTATION # "nomerge" /\ j < Len(bs) /\ bs[j + 1].free
        H1  == IF pf THEN Unlink(H, bs[j - 1]) ELSE H
        H2  == IF nf THEN Unlink(H1, bs[j + 1]) ELSE H1
        lo  == IF pf THEN j - 1 ELSE j
        hi  == IF nf THEN j + 1 ELSE j
        m   == [addr |-> bs[lo].addr, size |-> Stop(bs[hi]) - bs[lo].addr - HDR,
                free |-> TRUE]
        H3  == ReplaceRange(H2, i, lo, hi, <<m>>)
    IN [Push(H3, m) EXCEPT !.live = @ \ {Payload(b)}]

FreshR(H, r) ==
    /\ 0 < r.size /\ r.size <= MAXREG
    /\ \A k \in DOMAIN H.regions : Disjoint(r, RBlk(H.regions[k]))

FirstBlock(r) ==
    IF Pad(r.addr) + 48 <= r.size
    THEN <<[addr |-> r.addr + Pad(r.addr),
            size |-> ((r.size - Pad(r.addr)) \div 8) * 8 - 2 * HDR, free |-> TRUE]>>
    ELSE <<>>

AddRegion(H, r) ==
    IF FreshR(H, r) THEN
        LET H1 == [H EXCEPT !.regions =
                       Append(@, [base |-> r.addr, len |-> r.size, blocks |-> FirstBlock(r)])]
        IN IF FirstBlock(r) = <<>> THEN H1 ELSE Push(H1, FirstBlock(r)[1])
    ELSE H

(* The region source: an oracle that fails, or returns fresh memory of the
   size asked, disjoint from every region. *)
SrcBases(H, bytes) ==
    IF Len(H.regions) >= MAXREGS THEN {}
    ELSE {c \in SBASES : FreshR(H, Blk(c, bytes))}

(* tlsf_alloc: Fit; if that fails and there is a source, ask it once, add
   the region and Fit again.  Every outcome the oracle allows. *)
AllocOutcomes(H, n, al) ==
    LET r1 == Fit(H, n, al) IN
    IF r1.ok THEN {[res |-> r1.addr, H |-> r1.H, fit1 |-> TRUE, grew |-> {}, srcFail |-> FALSE]}
    ELSE IF ~Valid(n, al) \/ ~HAS_SRC
    THEN {[res |-> NONE, H |-> H, fit1 |-> FALSE, grew |-> {}, srcFail |-> FALSE]}
    ELSE LET bytes == GrowBytes(n, al) IN
         {[res |-> NONE, H |-> H, fit1 |-> FALSE, grew |-> {}, srcFail |-> TRUE]}
         \cup
         {LET r  == Blk(c, bytes)
              H2 == AddRegion(H, r)
              r2 == Fit(H2, n, al)
          IN [res |-> r2.addr, H |-> r2.H, fit1 |-> FALSE, grew |-> {r}, srcFail |-> FALSE]
          : c \in SrcBases(H, bytes)}

-----------------------------------------------------------------------------
(* The pool (Pool.lean palloc, pfree, preserve, pdestroy), over the heap with
   its source, as alloc.h's tlsf_chunk_source does it. *)

ChunkBytes == ROWS * ROWSIZE + 8
EmptyPool  == [free |-> <<>>, cur |-> NONE, next |-> 0, chunks |-> <<>>, live |-> {}]
Fresh(P)   == IF P.cur = NONE THEN <<>>
              ELSE [k \in 1..(ROWS - P.next) |-> P.cur + (P.next + k - 1) * ROWSIZE]
Avail(P)   == Len(P.free) + Len(Fresh(P))
Slots(c)   == [k \in 1..ROWS |-> c + (k - 1) * ROWSIZE]
ChunkOf(H, a) == CHOOSE b \in H.live : b.addr = a

ChunkOutcomes(H) == AllocOutcomes(H, ChunkBytes, ROWALIGN)

PoolAllocOutcomes(P, H) ==
    IF P.free # <<>> THEN
        {[res |-> Head(P.free), P |-> [P EXCEPT !.free = Tail(@), !.live = @ \cup {Head(P.free)}],
          H |-> H, heap |-> FALSE, fit1 |-> TRUE]}
    ELSE IF Fresh(P) # <<>> THEN
        {[res |-> Fresh(P)[1], P |-> [P EXCEPT !.next = @ + 1, !.live = @ \cup {Fresh(P)[1]}],
          H |-> H, heap |-> FALSE, fit1 |-> TRUE]}
    ELSE
        {IF o.res = NONE
         THEN [res |-> NONE, P |-> P, H |-> o.H, heap |-> TRUE, fit1 |-> o.fit1]
         ELSE [res |-> o.res,
               P |-> [P EXCEPT !.cur = o.res, !.next = 1,
                               !.chunks = <<ChunkOf(o.H, o.res)>> \o @,
                               !.live = @ \cup {o.res}],
               H |-> o.H, heap |-> TRUE, fit1 |-> o.fit1]
         : o \in ChunkOutcomes(H)}

RECURSIVE ReserveLoop(_, _, _)
ReserveLoop(P, H, m) ==
    IF m = 0 THEN {[ok |-> TRUE, P |-> P, H |-> H]}
    ELSE UNION {IF o.res = NONE THEN {[ok |-> FALSE, P |-> P, H |-> o.H]}
                ELSE ReserveLoop([P EXCEPT !.chunks = <<ChunkOf(o.H, o.res)>> \o @,
                                           !.free = Slots(o.res) \o @],
                                 o.H, m - 1)
                : o \in ChunkOutcomes(H)}

ReserveOutcomes(P, H, k) ==
    IF k <= Avail(P) THEN {[ok |-> TRUE, P |-> P, H |-> H]}
    ELSE ReserveLoop(P, H, (k - Avail(P) + ROWS - 1) \div ROWS)

RECURSIVE FreeAll(_, _)
FreeAll(H, cs) == IF cs = <<>> THEN H ELSE FreeAll(Release(H, Head(cs).addr), Tail(cs))

-----------------------------------------------------------------------------
(* The system *)

Init ==
    /\ h = EmptyHeap
    /\ user = {}
    /\ pool = EmptyPool
    /\ ev = [op |-> "init"]

(* tlsf_add_region, by the user.  The caller promises disjoint memory; a
   region over MAXREG is refused. *)
AddRegionA(base, len) ==
    /\ Len(h.regions) < MAXREGS
    /\ \A k \in DOMAIN h.regions : Disjoint(Blk(base, len), RBlk(h.regions[k]))
    /\ h' = AddRegion(h, Blk(base, len))
    /\ ev' = [op |-> "add", r |-> Blk(base, len)]
    /\ UNCHANGED <<user, pool>>

AllocA(n, al) ==
    \E o \in AllocOutcomes(h, n, al) :
        /\ h' = o.H
        /\ user' = IF o.res = NONE THEN user ELSE user \cup {o.res}
        /\ ev' = [op |-> "alloc", n |-> n, al |-> al, res |-> o.res, fit1 |-> o.fit1,
                  grew |-> o.grew, srcFail |-> o.srcFail]
        /\ UNCHANGED pool

FreeA(p) ==
    /\ h' = Release(h, p)
    /\ user' = user \ {p}
    /\ ev' = [op |-> "free", b |-> CHOOSE b \in h.live : b.addr = p]
    /\ UNCHANGED pool

PoolAllocA ==
    \E o \in PoolAllocOutcomes(pool, h) :
        /\ pool' = o.P
        /\ h' = o.H
        /\ ev' = [op |-> "palloc", res |-> o.res, heap |-> o.heap, fit1 |-> o.fit1]
        /\ UNCHANGED user

PoolFreeA(a) ==
    /\ pool' = [pool EXCEPT !.free = <<a>> \o @, !.live = @ \ {a}]
    /\ ev' = [op |-> "pfree", a |-> a]
    /\ UNCHANGED <<h, user>>

PoolReserveA(k) ==
    \E o \in ReserveOutcomes(pool, h, k) :
        /\ pool' = o.P
        /\ h' = o.H
        /\ ev' = [op |-> "reserve", k |-> k, ok |-> o.ok]
        /\ UNCHANGED user

PoolDestroyA ==
    /\ pool.chunks # <<>>
    /\ h' = FreeAll(h, pool.chunks)
    /\ pool' = EmptyPool
    /\ ev' = [op |-> "destroy"]
    /\ UNCHANGED user

Next ==
    \/ \E b \in UBASES, l \in LENS : AddRegionA(b, l)
    \/ \E n \in NS, al \in ALS : AllocA(n, al)
    \/ \E p \in user : FreeA(p)
    \/ ROWS > 0 /\ PoolAllocA
    \/ ROWS > 0 /\ \E a \in pool.live : PoolFreeA(a)
    \/ ROWS > 0 /\ \E k \in KS : PoolReserveA(k)
    \/ ROWS > 0 /\ PoolDestroyA

Spec == Init /\ [][Next]_vars

StateView == <<h, user, pool>>

=============================================================================
