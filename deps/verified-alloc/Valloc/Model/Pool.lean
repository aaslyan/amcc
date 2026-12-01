import Valloc.Contract

/-!
# The pool, as a program

An executable model of `alloc.h`'s pool over any heap `[Heap H]`
(docs/DESIGN.md §3a). It makes the C's choices: the free list first (LIFO),
then the next fresh row of the current chunk, then a new chunk whose row 0
is handed out. `reserve` takes chunks and pushes all their rows, row 0 on
top. `destroy` frees the chunks, newest first.

The proofs use only the `Heap` laws, never a particular heap. The chunk
the pool records is the heap's own live block (the head of the heap's view
after the allocation); a defensive check that never fails under the laws'
hypotheses keeps every reachable state well formed.
-/

namespace Valloc.Model

instance : DecidableRel Blk.Disjoint := fun a b => inferInstanceAs (Decidable (_ ∨ _))

structure PoolCfg where
  rowSize  : Nat
  rowAlign : Nat
  rows     : Nat
  rowSize_pos   : 0 < rowSize
  rows_pos      : 0 < rows
  rowAlign_pow2 : IsPow2 rowAlign
  aligned       : rowSize % rowAlign = 0

namespace PoolCfg

variable (cfg : PoolCfg)

/-- A chunk: `rows` rows, then the link word. -/
def chunkBytes : Nat := cfg.rows * cfg.rowSize + 8

/-- The rows of the chunk at `c`. -/
def slots (c : Nat) : List Nat := (List.range cfg.rows).map fun i => c + i * cfg.rowSize

/-- Rows `next ..< rows` of the chunk at `c`. -/
def freshFrom (c next : Nat) : List Nat :=
  (List.range' next (cfg.rows - next)).map fun i => c + i * cfg.rowSize

end PoolCfg

structure PState where
  free   : List Nat
  cur    : Option Nat
  next   : Nat
  chunks : List Blk
  live   : List Nat
  deriving Repr

namespace PState

variable (cfg : PoolCfg)

def empty : PState := ⟨[], none, 0, [], []⟩

/-- The rows of the current chunk not handed out yet. -/
def fresh (p : PState) : List Nat :=
  match p.cur with
  | some c => cfg.freshFrom c p.next
  | none => []

def avail (p : PState) : Nat := p.free.length + (p.fresh cfg).length

def view (p : PState) : PoolView := ⟨p.chunks, p.live⟩

end PState

/-- The pool's invariant: chunks are aligned, large enough and disjoint;
live, free and fresh rows together are exactly the chunks' rows. -/
structure PInv (cfg : PoolCfg) (p : PState) : Prop where
  chunk_ok : ∀ c ∈ p.chunks, c.addr % cfg.rowAlign = 0 ∧ cfg.chunkBytes ≤ c.size
  disjoint : p.chunks.Pairwise Blk.Disjoint
  cur_ok   : ∀ c, p.cur = some c → p.next ≤ cfg.rows ∧ ∃ b ∈ p.chunks, b.addr = c
  perm     : (p.live ++ p.free ++ p.fresh cfg).Perm (p.chunks.flatMap fun c => cfg.slots c.addr)

section Ops

variable (cfg : PoolCfg) {H : Type} [Heap H]

/-- Take a chunk from the heap with `Heap.grow` (the heap may grow): the
heap's live block at the address it returned, if it is what the pool needs.
The heap comes back whether or not a chunk did. -/
def takeChunk (p : PState) (h : H) : Option Blk × H :=
  match Heap.grow h cfg.chunkBytes cfg.rowAlign with
  | (none, h') => (none, h')
  | (some c, h') =>
    let b := (Heap.view h').live.headD ⟨c, cfg.chunkBytes⟩
    if b.addr = c ∧ c % cfg.rowAlign = 0 ∧ cfg.chunkBytes ≤ b.size ∧ ∀ x ∈ p.chunks, b.Disjoint x
    then (some b, h') else (none, h')

def palloc (p : PState) (h : H) : Option Nat × PState × H :=
  match p.free with
  | a :: rest => (some a, { p with free := rest, live := a :: p.live }, h)
  | [] =>
    match p.fresh cfg with
    | a :: _ => (some a, { p with next := p.next + 1, live := a :: p.live }, h)
    | [] =>
      match takeChunk cfg p h with
      | (none, h') => (none, p, h')
      | (some b, h') =>
        let p' : PState :=
          { p with cur := some b.addr, next := 1, chunks := b :: p.chunks, live := b.addr :: p.live }
        (some b.addr, p', h')

def pfree (p : PState) (a : Nat) : PState :=
  if a ∈ p.live then { p with free := a :: p.free, live := p.live.erase a } else p

def reserveLoop (p : PState) (h : H) : Nat → Bool × PState × H
  | 0 => (true, p, h)
  | m + 1 =>
    match takeChunk cfg p h with
    | (none, h') => (false, p, h')
    | (some b, h') =>
      reserveLoop { p with chunks := b :: p.chunks, free := cfg.slots b.addr ++ p.free } h' m

def preserve (p : PState) (h : H) (k : Nat) : Bool × PState × H :=
  if k ≤ p.avail cfg then (true, p, h)
  else reserveLoop cfg p h ((k - p.avail cfg + cfg.rows - 1) / cfg.rows)

def pdestroy (p : PState) (h : H) : PState × H :=
  (PState.empty, p.chunks.foldl (fun h c => Heap.free h c.addr) h)

end Ops

/-! ## Rows -/

section Rows

variable {cfg : PoolCfg}

theorem mem_slots {c a : Nat} : a ∈ cfg.slots c ↔ ∃ i, i < cfg.rows ∧ a = c + i * cfg.rowSize := by
  simp only [PoolCfg.slots, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem slots_nodup (c : Nat) : (cfg.slots c).Nodup := by
  unfold PoolCfg.slots
  have hrs := cfg.rowSize_pos
  rw [List.Nodup, List.pairwise_map]
  refine List.nodup_range.imp (fun {i j} hij h => hij ?_)
  have : i * cfg.rowSize = j * cfg.rowSize := by omega
  exact Nat.eq_of_mul_eq_mul_right hrs this

theorem slot_within {c : Blk} (hc : cfg.chunkBytes ≤ c.size) {a : Nat} (ha : a ∈ cfg.slots c.addr) :
    (⟨a, cfg.rowSize⟩ : Blk).Within c ∧ (a - c.addr) % cfg.rowSize = 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_slots.1 ha
  have : (i + 1) * cfg.rowSize ≤ cfg.rows * cfg.rowSize := Nat.mul_le_mul_right _ hi
  simp only [PoolCfg.chunkBytes] at hc
  simp only [Blk.Within, Blk.stop, Nat.add_mul, Nat.one_mul] at this ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]

theorem slots_disjoint {c d : Blk} (hc : cfg.chunkBytes ≤ c.size) (hd : cfg.chunkBytes ≤ d.size)
    (h : c.Disjoint d) {a : Nat} (ha : a ∈ cfg.slots c.addr) (hb : a ∈ cfg.slots d.addr) : False := by
  have h1 := (slot_within hc ha).1
  have h2 := (slot_within hd hb).1
  have := cfg.rowSize_pos
  simp only [Blk.Within, Blk.Disjoint, Blk.stop] at h1 h2 h
  omega

/-- All rows of the chunks are distinct. -/
theorem chunks_nodup : ∀ {cs : List Blk}, (∀ c ∈ cs, cfg.chunkBytes ≤ c.size) →
    cs.Pairwise Blk.Disjoint → (cs.flatMap fun c => cfg.slots c.addr).Nodup
  | [], _, _ => by simp
  | c :: cs, hsz, hd => by
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.pairwise_cons] at hd
    refine ⟨slots_nodup _, chunks_nodup (fun x hx => hsz x (by simp [hx])) hd.2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨d, hdm, hbd⟩ := List.mem_flatMap.1 hb
    exact slots_disjoint (hsz c (by simp)) (hsz d (by simp [hdm])) (hd.1 d hdm) ha hbd

theorem PInv.nodup {p : PState} (hp : PInv cfg p) : (p.live ++ p.free ++ p.fresh cfg).Nodup :=
  hp.perm.nodup_iff.2 (chunks_nodup (fun c hc => (hp.chunk_ok c hc).2) hp.disjoint)

theorem PInv.mem_slots {p : PState} (hp : PInv cfg p) {a : Nat}
    (ha : a ∈ p.live ++ p.free ++ p.fresh cfg) : ∃ c ∈ p.chunks, a ∈ cfg.slots c.addr :=
  List.mem_flatMap.1 (hp.perm.mem_iff.1 ha)

theorem fresh_cons {p : PState} {a : Nat} {l : List Nat} (h : p.fresh cfg = a :: l) :
    ∃ c, p.cur = some c ∧ a = c + p.next * cfg.rowSize ∧
      ({ p with next := p.next + 1 } : PState).fresh cfg = l := by
  unfold PState.fresh at h ⊢
  cases hc : p.cur with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, PoolCfg.freshFrom] at h ⊢
    cases hr : cfg.rows - p.next with
    | zero => simp [hr] at h
    | succ k =>
      rw [hr, List.range'_succ, List.map_cons, List.cons.injEq] at h
      refine ⟨c, rfl, h.1.symm, ?_⟩
      rw [← h.2, show cfg.rows - (p.next + 1) = k by omega]

end Rows

/-! ## The operations keep the invariant -/

section Inv

variable {cfg : PoolCfg} {H : Type} [Heap H]

theorem empty_pinv : PInv cfg PState.empty := by
  refine ⟨by simp [PState.empty], by simp [PState.empty], by simp [PState.empty], ?_⟩
  simp [PState.empty, PState.fresh]

theorem takeChunk_some {p : PState} {h : H} {b : Blk} {h' : H} (hb : takeChunk cfg p h = (some b, h')) :
    Heap.grow h cfg.chunkBytes cfg.rowAlign = (some b.addr, h') ∧
      b.addr % cfg.rowAlign = 0 ∧ cfg.chunkBytes ≤ b.size ∧ (∀ x ∈ p.chunks, b.Disjoint x) ∧
      (Heap.view h').live = b :: (Heap.view h).live ∧
      ∃ rs, (Heap.view h').regions = rs ++ (Heap.view h).regions := by
  unfold takeChunk at hb
  cases ha : Heap.grow h cfg.chunkBytes cfg.rowAlign with
  | mk o h'' =>
    cases o with
    | none => simp [ha] at hb
    | some c =>
      simp only [ha] at hb
      split at hb
      · next hck =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨hca, hal, hsz, hd⟩ := hck
        obtain ⟨_, sz, rs, _, _, hv⟩ := Heap.grow_some h _ _ _ _ ha
        have hhead : (Heap.view h'').live.headD ⟨c, cfg.chunkBytes⟩ = ⟨c, sz⟩ := by rw [hv]; rfl
        rw [hhead] at hca hsz hd ⊢
        refine ⟨by rw [hca], by rw [hca]; exact hal, hsz, hd, by rw [hv], rs, by rw [hv]⟩
      · simp at hb

/-- Under the laws' hypotheses, the check in `takeChunk` never fails. -/
theorem takeChunk_none {p : PState} {h : H} (hwf : View.WF (Heap.view h))
    (hl : Linked (p.view) h) {h' : H} (hn : takeChunk cfg p h = (none, h')) :
    Heap.grow h cfg.chunkBytes cfg.rowAlign = (none, h') := by
  unfold takeChunk at hn
  cases ha : Heap.grow h cfg.chunkBytes cfg.rowAlign with
  | mk o h'' =>
    cases o with
    | none => simp only [ha, Prod.mk.injEq] at hn; rw [hn.2]
    | some c =>
      exfalso
      simp only [ha] at hn
      obtain ⟨hal, sz, rs, hsz, _, hv⟩ := Heap.grow_some h _ _ _ _ ha
      have hwf' := Heap.wf_grow h _ _ _ _ hwf ha
      have hhead : (Heap.view h'').live.headD ⟨c, cfg.chunkBytes⟩ = ⟨c, sz⟩ := by rw [hv]; rfl
      rw [hhead] at hn
      have hd := hwf'.live_disjoint
      rw [hv, List.pairwise_cons] at hd
      split at hn
      · simp at hn
      · next hck =>
        apply hck
        refine ⟨rfl, hal, hsz, fun x hx => hd.1 x (hl x hx)⟩

theorem takeChunk_wf {p : PState} {h : H} (hwf : View.WF (Heap.view h)) {o : Option Blk} {h' : H}
    (ht : takeChunk cfg p h = (o, h')) : View.WF (Heap.view h') := by
  unfold takeChunk at ht
  cases ha : Heap.grow h cfg.chunkBytes cfg.rowAlign with
  | mk o' h'' =>
    have hwf' := Heap.wf_grow h _ _ _ _ hwf ha
    cases o' with
    | none => simp only [ha, Prod.mk.injEq] at ht; rw [← ht.2]; exact hwf'
    | some c =>
      simp only [ha] at ht
      split at ht <;> (simp only [Prod.mk.injEq] at ht; rw [← ht.2]; exact hwf')

theorem palloc_pinv {p : PState} {h : H} (hp : PInv cfg p) {o : Option Nat} {p' : PState} {h' : H}
    (hm : palloc cfg p h = (o, p', h')) : PInv cfg p' := by
  unfold palloc at hm
  cases hf : p.free with
  | cons x rest =>
    simp only [hf, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨hp.chunk_ok, hp.disjoint, hp.cur_ok, ?_⟩
    have := hp.perm
    rw [hf] at this
    refine List.Perm.trans ?_ this
    simp only [PState.fresh] at this ⊢
    simp only [List.cons_append, List.append_assoc]
    exact List.perm_middle.symm
  | nil =>
    simp only [hf] at hm
    cases hfr : p.fresh cfg with
    | cons y l =>
      simp only [hfr, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨c, hc, _, hl⟩ := fresh_cons hfr
      refine ⟨hp.chunk_ok, hp.disjoint, ?_, ?_⟩
      · intro c' hc'
        obtain ⟨_, hb⟩ := hp.cur_ok c' hc'
        refine ⟨?_, hb⟩
        -- a fresh row existed, so next < rows
        unfold PState.fresh at hfr
        rw [hc'] at hfr
        simp only [PoolCfg.freshFrom] at hfr
        cases hr : cfg.rows - p.next with
        | zero => simp [hr] at hfr
        | succ k => show p.next + 1 ≤ cfg.rows; omega
      · have := hp.perm
        rw [hf, hfr] at this
        refine List.Perm.trans ?_ this
        show (y :: p.live ++ [] ++ ({ p with next := p.next + 1 } : PState).fresh cfg).Perm _
        rw [hl]
        simp only [List.cons_append, List.append_nil]
        exact List.perm_middle.symm
    | nil =>
      simp only [hfr] at hm
      cases ht : takeChunk cfg p h with
      | mk ob h'' =>
      cases ob with
      | none =>
        simp only [ht, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact hp
      | some b =>
        simp only [ht, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        obtain ⟨_, hal, hsz, hd, _⟩ := takeChunk_some ht
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨hal, hsz⟩
          · exact hp.chunk_ok c hc
        · exact List.Pairwise.cons hd hp.disjoint
        · intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          exact ⟨cfg.rows_pos, b, by simp, rfl⟩
        · have := hp.perm
          rw [hf, hfr] at this
          simp only [List.append_nil] at this
          simp only [PState.fresh, List.flatMap_cons]
          have hs : cfg.slots b.addr = b.addr :: cfg.freshFrom b.addr 1 := by
            unfold PoolCfg.slots PoolCfg.freshFrom
            have := cfg.rows_pos
            rw [show cfg.rows = (cfg.rows - 1) + 1 by omega, List.range_succ_eq_map,
              List.range'_eq_map_range]
            simp [List.map_map, Function.comp_def, Nat.add_comm]
          rw [hs]
          simp only [List.cons_append, List.append_nil]
          refine List.Perm.cons _ ?_
          refine (List.perm_append_comm).trans (List.Perm.append_left _ this)

theorem pfree_pinv {p : PState} (hp : PInv cfg p) (a : Nat) : PInv cfg (pfree p a) := by
  unfold pfree
  split
  · next ha =>
    refine ⟨hp.chunk_ok, hp.disjoint, hp.cur_ok, ?_⟩
    refine List.Perm.trans ?_ hp.perm
    show (p.live.erase a ++ a :: p.free ++ p.fresh cfg).Perm _
    have h1 : (p.live.erase a ++ a :: p.free).Perm (p.live ++ p.free) := by
      refine List.perm_middle.trans ?_
      exact (List.perm_cons_erase ha).symm |>.append_right _ |>.trans (by simp)
    exact h1.append_right _
  · exact hp

theorem reserveLoop_pinv : ∀ (m : Nat) {p : PState} {h : H}, PInv cfg p →
    PInv cfg (reserveLoop cfg p h m).2.1
  | 0, p, h, hp => hp
  | m + 1, p, h, hp => by
    unfold reserveLoop
    cases ht : takeChunk cfg p h with
    | mk ob h' =>
    cases ob with
    | none => exact hp
    | some b =>
      apply reserveLoop_pinv m
      obtain ⟨_, hal, hsz, hd, _⟩ := takeChunk_some ht
      refine ⟨?_, List.Pairwise.cons hd hp.disjoint, fun c hc => ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨hal, hsz⟩
        · exact hp.chunk_ok c hc
      · obtain ⟨h1, b', hb', h2⟩ := hp.cur_ok c hc
        exact ⟨h1, b', by simp [hb'], h2⟩
      · show (p.live ++ (cfg.slots b.addr ++ p.free) ++ p.fresh cfg).Perm
          ((b :: p.chunks).flatMap fun c => cfg.slots c.addr)
        rw [List.flatMap_cons]
        have e1 : p.live ++ (cfg.slots b.addr ++ p.free) ++ p.fresh cfg
            = (p.live ++ cfg.slots b.addr) ++ (p.free ++ p.fresh cfg) := by simp
        have e2 : cfg.slots b.addr ++ (p.live ++ p.free ++ p.fresh cfg)
            = (cfg.slots b.addr ++ p.live) ++ (p.free ++ p.fresh cfg) := by simp
        rw [e1]
        refine (List.perm_append_comm.append_right _).trans ?_
        rw [← e2]
        exact hp.perm.append_left _

theorem preserve_pinv {p : PState} (hp : PInv cfg p) (h : H) (k : Nat) :
    PInv cfg (preserve cfg p h k).2.1 := by
  unfold preserve; split
  · exact hp
  · exact reserveLoop_pinv _ hp

end Inv

end Valloc.Model
