import Valloc.Model.Alloc

/-!
# Freeing keeps the invariant

`release_some`: when `release` frees a block, the invariant holds after,
and the block freed is a used block at that address. `release_inv`:
`release` keeps the invariant whatever the address.
-/

namespace Valloc.Model

theorem unlink_mem {s : State} {q : Block} (hc : insertClass q.size < s.lists.size)
    (hnd : (s.getList (insertClass q.size)).Nodup) (c a : Nat) :
    a ∈ (s.unlink q).getList c ↔ a ∈ s.getList c ∧ ¬ (insertClass q.size = c ∧ a = q.addr) := by
  rw [State.getList_unlink _ _ _ hc]
  split
  · next h =>
    subst h
    rw [hnd.mem_erase_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun ⟨_, h3⟩ => h1 h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun h3 => h2 ⟨rfl, h3⟩, h1⟩
  · next h =>
    constructor
    · intro h1; exact ⟨h1, fun ⟨h2, _⟩ => h h2⟩
    · exact fun h1 => h1.1

theorem unlink_nodup {s : State} {q : Block} (hc : insertClass q.size < s.lists.size)
    (hn : ∀ c, (s.getList c).Nodup) : ∀ c, ((s.unlink q).getList c).Nodup := by
  intro c
  rw [State.getList_unlink _ _ _ hc]
  split
  · exact (hn _).erase _
  · exact hn c

/-- What merging with the previous block does. -/
theorem mergePrev_spec {s : State} {bp : List Block} {b : Block} (hadj : NoAdjFree bp) :
    ∃ old, bp = (mergePrev s bp b).2.1 ++ old ∧
      (∀ y, (mergePrev s bp b).2.1.getLast? = some y → y.free = false) ∧
      ((old = [] ∧ (mergePrev s bp b).2.2 = { b with free := true } ∧ (mergePrev s bp b).1 = s) ∨
       (∃ q, old = [q] ∧ q.free = true ∧
          (mergePrev s bp b).2.2 = ⟨q.addr, q.size + hdr + b.size, true⟩ ∧
          (mergePrev s bp b).1 = s.unlink q)) := by
  unfold mergePrev
  cases hl : bp.getLast? with
  | none =>
    refine ⟨[], by simp, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    intro y hy; simp_all
  | some q =>
    have hbp : bp = bp.dropLast ++ [q] := by
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      simp
    cases hq : q.free
    · refine ⟨[], ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;> simp [hq, hl]
    · have hn := fun y hy => (noAdj_neighbours (bq := []) (hbp ▸ hadj) hq).1 y hy
      refine ⟨[q], ?_, ?_, Or.inr ⟨q, rfl, hq, ?_, ?_⟩⟩ <;> simp only [hq, if_true] <;>
        first | exact hbp | exact hn | rfl

/-- What merging with the next block does. -/
theorem mergeNext_spec {s : State} {m : Block} {bq : List Block} (hadj : NoAdjFree bq) :
    ∃ old, bq = old ++ (mergeNext s m bq).2.1 ∧
      (∀ y, (mergeNext s m bq).2.1.head? = some y → y.free = false) ∧
      ((old = [] ∧ (mergeNext s m bq).2.2 = m ∧ (mergeNext s m bq).1 = s) ∨
       (∃ q, old = [q] ∧ q.free = true ∧
          (mergeNext s m bq).2.2 = ⟨m.addr, m.size + hdr + q.size, true⟩ ∧
          (mergeNext s m bq).1 = s.unlink q)) := by
  unfold mergeNext
  cases bq with
  | nil => exact ⟨[], rfl, by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | cons q qs =>
    cases hq : q.free
    · refine ⟨[], ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;> simp [hq]
    · simp only [hq, if_true]
      refine ⟨[q], rfl, ?_, Or.inr ⟨q, rfl, hq, rfl, rfl⟩⟩
      intro y hy
      exact (noAdj_neighbours (bp := []) (by simpa using hadj) hq).2 y hy

/-- The function `release` hands to `modifyAt`. -/
def releaseStep (s : State) (bp : List Block) (b : Block) (bq : List Block) :
    Option (State × List Block × Blk) :=
  if b.free then none else
    let x := mergePrev s bp b
    let y := mergeNext x.1 x.2.2 bq
    some (y.1.push y.2.2, x.2.1 ++ y.2.2 :: y.2.1, b.payload)

theorem release_eq (s : State) (p : Nat) :
    release s p = if p < hdr then s else
      match s.modifyAt (p - hdr) (releaseStep s) with
      | none => s
      | some (s', pl) => { s' with live := s.live.erase pl } := rfl

/-- Freeing a used block keeps the invariant. -/
theorem release_some {s : State} {a : Nat} {s' : State} {pl : Blk} (hs : Inv s)
    (h : s.modifyAt a (releaseStep s) = some (s', pl)) :
    Inv { s' with live := s.live.erase pl } ∧
      (∃ x ∈ s.allBlocks, x.free = false ∧ x.addr = a ∧ pl = x.payload) ∧
      s'.regions.map Region.toBlk = s.regions.map Region.toBlk := by
  obtain ⟨rp, R, rq, bp, b, bq, s2, bs, hreg, hblk, hba, hf, hs2⟩ := modifyAt_some h
  subst hs2
  unfold releaseStep at hf
  cases hbf : b.free
  case true => simp [hbf] at hf
  simp only [hbf, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hRok := hs.ok R hRmem
  have hball : b ∈ s.allBlocks := by rw [State.allBlocks_split hreg, hblk]; simp
  have hsp := hs.spans
  have hadj0 := hRok.noadj
  rw [hblk] at hadj0
  have hbpadj : NoAdjFree bp := noAdjFree_left hadj0
  have hbqadj : NoAdjFree bq := noAdjFree_right (l₁ := [b]) (noAdjFree_right (l₁ := bp) hadj0)
  -- the two merges
  generalize hx : mergePrev s bp b = x at *
  obtain ⟨old1, hbp, hl1, hc1⟩ := hx ▸ mergePrev_spec (s := s) (b := b) hbpadj
  generalize hy : mergeNext x.1 x.2.2 bq = y at *
  obtain ⟨old2, hbq, hl2, hc2⟩ := hy ▸ mergeNext_spec (s := x.1) (m := x.2.2) hbqadj
  -- every block of the run is in the region
  have hmemR : ∀ z ∈ old1 ++ [b] ++ old2, z ∈ R.blocks := by
    intro z hz; rw [hblk, hbp, hbq]
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with (h | h) | h <;> simp [h]
  have hmemA : ∀ z ∈ old1 ++ [b] ++ old2, z ∈ s.allBlocks := by
    intro z hz; rw [State.allBlocks_split hreg]; simp [hmemR z hz]
  -- the region's chain, around the run
  have hbig : R.big = true := by
    cases hb : R.big
    · have := hRok.small hb; rw [hblk] at this; simp at this
    · rfl
  obtain ⟨_, hch⟩ := hRok.shape hbig
  rw [hblk, hbp, hbq] at hch
  have hch' : Chain R.start (x.2.1 ++ (old1 ++ [b] ++ old2) ++ y.2.1) R.sentinel := by
    simpa [List.append_assoc] using hch
  obtain ⟨m₂, hch1, hch3⟩ := chain_append.1 hch'
  obtain ⟨m₁, hch2, hmid⟩ := chain_append.1 hch1
  -- the merged block
  have hmsize : ∀ z ∈ old1 ++ [b] ++ old2, blockMin ≤ z.size ∧ z.size % 8 = 0 :=
    fun z hz => hRok.sizes z (hmemR z hz)
  let r : Replaces s ⟨rp ++ { R with blocks := x.2.1 ++ y.2.2 :: y.2.1 } :: rq,
      (y.1.push y.2.2).lists, s.live.erase b.payload⟩ (old1 ++ [b] ++ old2) [y.2.2] :=
    ⟨rp, rq, R, x.2.1, y.2.1, hreg, by rw [hblk, hbp, hbq]; simp [List.append_assoc], by simp⟩
  -- shapes of the four cases
  have hshape : (y.2.2.addr = m₁ ∧ y.2.2.stop = m₂ ∧ y.2.2.free = true ∧
      blockMin ≤ y.2.2.size ∧ y.2.2.size % 8 = 0) := by
    have hb := hmsize b (by simp)
    rcases hc1 with ⟨rfl, hm1, _⟩ | ⟨q, rfl, hq, hm1, _⟩ <;>
    rcases hc2 with ⟨rfl, hm2, _⟩ | ⟨n, rfl, hn, hm2, _⟩
    · rw [hm2, hm1]
      simp only [List.append_nil, List.nil_append, List.cons_append, List.singleton_append,
        Chain, Block.stop, hdr, blockMin] at hmid hb ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
    · have hn' := hmsize n (by simp)
      rw [hm2, hm1]
      simp only [List.append_nil, List.nil_append, List.cons_append, List.singleton_append,
        Chain, Block.stop, hdr, blockMin] at hmid hb hn' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
    · have hq' := hmsize q (by simp)
      rw [hm2, hm1]
      simp only [List.append_nil, List.nil_append, List.cons_append, List.singleton_append,
        Chain, Block.stop, hdr, blockMin] at hmid hb hq' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
    · have hq' := hmsize q (by simp)
      have hn' := hmsize n (by simp)
      rw [hm2, hm1]
      simp only [List.append_nil, List.nil_append, List.cons_append, List.singleton_append,
        Chain, Block.stop, hdr, blockMin] at hmid hb hq' hn' ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
  obtain ⟨hma, hms, hmf, hmmin, hm8⟩ := hshape
  -- class lists after the unlinks
  have hcls : ∀ z ∈ s.allBlocks, insertClass z.size < s.lists.size := fun z hz => hs.class_lt hz
  have hy1 : ∀ c a', a' ∈ y.1.getList c ↔
      a' ∈ s.getList c ∧ ¬ FreeIn old1 c a' ∧ ¬ FreeIn old2 c a' := by
    have hx1 : ∀ c a', a' ∈ x.1.getList c ↔ a' ∈ s.getList c ∧ ¬ FreeIn old1 c a' := by
      intro c a'
      rcases hc1 with ⟨rfl, _, hs1⟩ | ⟨q, rfl, hq, _, hs1⟩
      · rw [hs1]; simp [freeIn_nil]
      · rw [hs1, unlink_mem (hcls q (hmemA q (by simp))) (hs.nodup _), freeIn_single hq]
    have hxn := match hc1 with
      | Or.inl ⟨_, _, hs1⟩ => hs1 ▸ hs.nodup
      | Or.inr ⟨q, _, _, _, hs1⟩ => hs1 ▸ unlink_nodup (hcls q (hmemA q (by simp [*]))) hs.nodup
    have hxs : x.1.lists.size = s.lists.size := by
      rcases hc1 with ⟨_, _, hs1⟩ | ⟨q, _, _, _, hs1⟩ <;> rw [hs1]; simp
    intro c a'
    rcases hc2 with ⟨rfl, _, hs2⟩ | ⟨n, rfl, hn, _, hs2⟩
    · rw [hs2, hx1]; simp [freeIn_nil]
    · rw [hs2, unlink_mem (by rw [hxs]; exact hcls n (hmemA n (by simp))) (hxn _), hx1,
        freeIn_single hn]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hyn : ∀ c, (y.1.getList c).Nodup := by
    have hxn : ∀ c, (x.1.getList c).Nodup := by
      rcases hc1 with ⟨_, _, hs1⟩ | ⟨q, rfl, _, _, hs1⟩
      · rw [hs1]; exact hs.nodup
      · rw [hs1]; exact unlink_nodup (hcls q (hmemA q (by simp))) hs.nodup
    have hxs : x.1.lists.size = s.lists.size := by
      rcases hc1 with ⟨_, _, hs1⟩ | ⟨q, _, _, _, hs1⟩ <;> rw [hs1]; simp
    rcases hc2 with ⟨_, _, hs2⟩ | ⟨n, rfl, _, _, hs2⟩
    · rw [hs2]; exact hxn
    · rw [hs2]; exact unlink_nodup (by rw [hxs]; exact hcls n (hmemA n (by simp))) hxn
  have hys : y.1.lists.size = classes := by
    have hxs : x.1.lists.size = s.lists.size := by
      rcases hc1 with ⟨_, _, hs1⟩ | ⟨q, _, _, _, hs1⟩ <;> rw [hs1]; simp
    rcases hc2 with ⟨_, _, hs2⟩ | ⟨n, _, _, _, hs2⟩ <;> rw [hs2] <;> simp [hxs, hs.size]
  -- the merged block's class
  have hmcls : insertClass y.2.2.size < y.1.lists.size := by
    rw [hys]; apply insertClass_lt_classes
    have h1 := chain_le hch2
    have h2 := chain_le hch3
    have hle := hRok.len_le
    have hu : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
    simp only [Block.stop, hdr, maxRegion, Region.sentinel, Region.start, Region.usable] at *
    omega
  -- its address is in no list
  have hmfresh : ∀ c, y.2.2.addr ∉ y.1.getList c := by
    intro c hin
    rw [hy1] at hin
    obtain ⟨h1, h2, _⟩ := hin
    obtain ⟨w, hw, hwa, hwf, hwc⟩ := (hs.lists c _).1 h1
    -- the merged block starts where the run starts: at old1's block or at b
    rcases hc1 with ⟨rfl, hm1, _⟩ | ⟨q, rfl, hq, hm1, _⟩
    · have : w = b := SpansDisjoint.unique hsp hw hball (by
        rw [hwa]
        rcases hc2 with ⟨rfl, hm2, _⟩ | ⟨n, rfl, _, hm2, _⟩ <;> rw [hm2, hm1])
      subst this; rw [hbf] at hwf; cases hwf
    · have : w = q := SpansDisjoint.unique hsp hw (hmemA q (by simp)) (by
        rw [hwa]
        rcases hc2 with ⟨rfl, hm2, _⟩ | ⟨n, rfl, _, hm2, _⟩ <;> rw [hm2, hm1])
      subst this
      exact h2 ((freeIn_single hq).2 ⟨hwc, hwa.symm⟩)
  refine ⟨?_, ⟨b, hball, hbf, hba, rfl⟩, ?_⟩
  · apply hs.replace r (by simp) ⟨m₁, m₂, hmid, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Chain]; exact ⟨hma, hms⟩
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨hmmin, hm8⟩
    · exact noAdj_replace (noAdjFree_left (hbp ▸ hbpadj)) (noAdjFree_right (hbq ▸ hbqadj))
        (by simp [NoAdjFree]) hl1 hl2
    · show (y.1.push y.2.2).lists.size = classes; simp [hys]
    · intro c a'
      show a' ∈ (y.1.push y.2.2).getList c ↔ _
      rw [push_mem hmcls, hy1, freeIn_single (x := y.2.2) hmf, freeIn_append, freeIn_append,
        freeIn_used (x := b) hbf]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h1)
        · exact Or.inl ⟨h1, fun h => by rcases h with (h | h) | h <;> simp_all⟩
        · exact Or.inr h1
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inl ⟨h1, fun h => h2 (Or.inl (Or.inl h)), fun h => h2 (Or.inr h)⟩
        · exact Or.inr h1
    · exact push_nodup hmcls hyn (hmfresh _)
    · show (s.live.erase b.payload).Perm _
      have hl0 := hs.live
      rw [r.allBlocks] at hl0
      have hfree : ∀ l : List Block, (∀ z ∈ l, z.free = true) → l.filterMap usedOf = [] := by
        intro l hl; rw [List.filterMap_eq_nil_iff]; intro z hz; simp [usedOf, hl z hz]
      have h1 : old1.filterMap usedOf = [] := hfree _ (by
        rcases hc1 with ⟨rfl, _⟩ | ⟨q, rfl, hq, _⟩ <;> simp [*])
      have h2 : old2.filterMap usedOf = [] := hfree _ (by
        rcases hc2 with ⟨rfl, _⟩ | ⟨n, rfl, hn, _⟩ <;> simp [*])
      simp only [List.filterMap_append, h1, h2, List.nil_append, List.append_nil,
        List.filterMap_cons, List.filterMap_nil, usedOf, hbf, hmf, Bool.false_eq_true,
        if_false, if_true] at hl0 ⊢
      rw [List.append_assoc, List.singleton_append] at hl0
      have := (hl0.trans List.perm_middle).erase b.payload
      simpa using this
  · show (rp ++ _ :: rq).map Region.toBlk = _
    rw [hreg]; simp [Region.toBlk]

/-- `release` keeps the invariant, whatever the address. -/
theorem release_inv {s : State} (hs : Inv s) (p : Nat) : Inv (release s p) := by
  rw [release_eq]
  split
  · exact hs
  · split
    · exact hs
    · next s' pl h => exact (release_some hs h).1

/-- Freeing a live block removes exactly it. -/
theorem release_live {s : State} (hs : Inv s) {b : Blk} (hb : b ∈ s.live) :
    Inv (release s b.addr) ∧ (release s b.addr).live = s.live.erase b ∧
      (release s b.addr).regions.map Region.toBlk = s.regions.map Region.toBlk := by
  have hu := hs.live.mem_iff.1 hb
  obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.1 hu
  have hxf : x.free = false := by
    cases h : x.free <;> simp_all [usedOf]
  have hpl : x.payload = b := by simpa [usedOf, hxf] using hxb
  subst hpl
  obtain ⟨R, hR, hxR⟩ := List.mem_flatMap.1 hx
  obtain ⟨rp, rq, hreg⟩ := List.append_of_mem hR
  obtain ⟨bp, bq, hblk⟩ := List.append_of_mem hxR
  obtain ⟨s', hm⟩ : ∃ s', s.modifyAt x.addr (releaseStep s) = some (s', x.payload) := by
    rw [modifyAt_eq hs.spans hreg hblk]; simp [releaseStep, hxf]
  have ha : x.payload.addr - hdr = x.addr := by simp [Block.payload]
  have hlt : ¬ x.payload.addr < hdr := by simp [Block.payload]
  rw [release_eq, if_neg hlt, ha, hm]
  obtain ⟨h1, _, h3⟩ := release_some hs hm
  exact ⟨h1, rfl, h3⟩

end Valloc.Model
