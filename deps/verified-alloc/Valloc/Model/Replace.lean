import Valloc.Model.Inv

/-!
# Replacing a run of blocks

Allocation replaces one free block by the pieces it is carved into;
freeing replaces a used block and its free neighbours by one free block.
Both are instances of `Inv.replace`: if the new run tiles the same bytes as
the old one, has good sizes, keeps free blocks apart, and the class lists
and `live` change accordingly, the invariant holds afterwards.
-/

namespace Valloc.Model

/-! ## More about chains -/

theorem chain_end_unique : ∀ {p q q' : Nat} {l : List Block}, Chain p l q → Chain p l q' → q = q'
  | p, q, q', [], h, h' => by simp [Chain] at h h'; omega
  | p, q, q', b :: l, h, h' => chain_end_unique h.2 h'.2

theorem chain_start {p q : Nat} {b : Block} {l : List Block} (h : Chain p (b :: l) q) :
    b.addr = p := h.1

theorem chain_lt {p q : Nat} {l : List Block} (h : Chain p l q) (hl : l ≠ []) : p < q := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    have := chain_le h.2
    have h1 := h.1
    simp [Block.stop, hdr] at this
    omega

/-! ## Free blocks in a list -/

theorem freeIn_append {l₁ l₂ : List Block} {c a : Nat} :
    FreeIn (l₁ ++ l₂) c a ↔ FreeIn l₁ c a ∨ FreeIn l₂ c a := by
  simp only [FreeIn, List.mem_append]
  constructor
  · rintro ⟨b, hb | hb, h⟩
    · exact Or.inl ⟨b, hb, h⟩
    · exact Or.inr ⟨b, hb, h⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, Or.inl hb, h⟩
    · exact ⟨b, Or.inr hb, h⟩

/-- Blocks in two parts of a span-disjoint list have different addresses. -/
theorem SpansDisjoint.addr_ne {l₁ l₂ : List Block} (h : SpansDisjoint (l₁ ++ l₂))
    {x y : Block} (hx : x ∈ l₁) (hy : y ∈ l₂) : x.addr ≠ y.addr := by
  rw [SpansDisjoint, List.pairwise_append] at h
  exact fun he => not_disjoint_same_addr he (h.2.2 x hx y hy)

/-! ## The replacement -/

/-- `s'` is `s` with the run `old` of region `R` replaced by `new`. -/
structure Replaces (s s' : State) (old new : List Block) where
  rp : List Region
  rq : List Region
  R  : Region
  bp : List Block
  bq : List Block
  hreg  : s.regions = rp ++ R :: rq
  hblk  : R.blocks = bp ++ old ++ bq
  hreg' : s'.regions = rp ++ { R with blocks := bp ++ new ++ bq } :: rq

namespace Replaces

variable {s s' : State} {old new : List Block} (r : Replaces s s' old new)

/-- Blocks before the run, over all regions. -/
def pre : List Block := r.rp.flatMap (·.blocks) ++ r.bp
/-- Blocks after the run, over all regions. -/
def post : List Block := r.bq ++ r.rq.flatMap (·.blocks)

theorem allBlocks : s.allBlocks = r.pre ++ old ++ r.post := by
  simp [State.allBlocks, r.hreg, r.hblk, pre, post, List.flatMap_append, List.append_assoc]

theorem allBlocks' : s'.allBlocks = r.pre ++ new ++ r.post := by
  simp [State.allBlocks, r.hreg', pre, post, List.flatMap_append, List.append_assoc]

theorem regions_toBlk (r : Replaces s s' old new) : s'.regions.map Region.toBlk = s.regions.map Region.toBlk := by
  simp [r.hreg, r.hreg', Region.toBlk]

theorem mem_R : r.R ∈ s.regions := by simp [r.hreg]

end Replaces

theorem Inv.replace {s s' : State} {old new : List Block} (hs : Inv s)
    (r : Replaces s s' old new) (hold : old ≠ [])
    (htile : ∃ x y, Chain x old y ∧ Chain x new y)
    (hsz : ∀ b ∈ new, blockMin ≤ b.size ∧ b.size % 8 = 0)
    (hadj : NoAdjFree (r.bp ++ new ++ r.bq))
    (hsize : s'.lists.size = classes)
    (hlists : ∀ c a, a ∈ s'.getList c ↔ (a ∈ s.getList c ∧ ¬ FreeIn old c a) ∨ FreeIn new c a)
    (hnodup : ∀ c, (s'.getList c).Nodup)
    (hlive : s'.live.Perm ((r.pre ++ new ++ r.post).filterMap usedOf)) :
    Inv s' := by
  obtain ⟨x, y, hxo, hxn⟩ := htile
  have hxy : x < y := chain_lt hxo hold
  have hnew : new ≠ [] := chain_ne_nil hxn hxy
  have hRok := hs.ok r.R r.mem_R
  have hspans := hs.spans
  rw [r.allBlocks] at hspans
  refine ⟨hsize, ?_, ?_, ?_, ?_, hnodup, ?_⟩
  · -- regions are well formed
    intro R' hR'
    rw [r.hreg'] at hR'
    simp only [List.mem_append, List.mem_cons] at hR'
    rcases hR' with hR' | rfl | hR'
    · exact hs.ok R' (by simp [r.hreg, hR'])
    · refine ⟨hRok.len_pos, hRok.len_le, ?_, ?_, ?_, hadj⟩
      · intro hbig
        obtain ⟨_, hch⟩ := hRok.shape hbig
        rw [r.hblk, List.append_assoc, chain_append] at hch
        obtain ⟨m₁, h₁, h₂⟩ := hch
        rw [chain_append] at h₂
        obtain ⟨m₂, h₃, h₄⟩ := h₂
        -- the old run starts at m₁ = x and stops at m₂ = y
        have hx : m₁ = x := by
          cases old with
          | nil => exact absurd rfl hold
          | cons b l => rw [← chain_start h₃, chain_start hxo]
        subst hx
        have hy : m₂ = y := chain_end_unique h₃ hxo
        subst hy
        refine ⟨by simp [hnew], ?_⟩
        show Chain _ (r.bp ++ new ++ r.bq) _
        rw [List.append_assoc, chain_append]
        exact ⟨m₁, h₁, chain_append.2 ⟨m₂, hxn, h₄⟩⟩
      · intro hsmall
        have := hRok.small hsmall
        rw [r.hblk] at this
        simp at this
        exact absurd this.2.1 hold
      · intro b hb
        simp only [List.mem_append] at hb
        rcases hb with (hb | hb) | hb
        · exact hRok.sizes b (by rw [r.hblk]; simp [hb])
        · exact hsz b hb
        · exact hRok.sizes b (by rw [r.hblk]; simp [hb])
    · exact hs.ok R' (by simp [r.hreg, hR'])
  · rw [r.regions_toBlk]; exact hs.disjoint
  · -- spans stay disjoint: the new run lies where the old one was
    rw [r.allBlocks']
    have hout : ∀ z ∈ r.pre ++ r.post, ∀ b ∈ new, z.span.Disjoint b.span := by
      intro z hz b hb
      have hzold : ∀ w ∈ old, z.span.Disjoint w.span := by
        intro w hw
        rw [SpansDisjoint, List.append_assoc, List.pairwise_append, List.pairwise_append] at hspans
        rcases List.mem_append.1 hz with hz | hz
        · exact hspans.2.2 z hz w (List.mem_append_left _ hw)
        · exact (hspans.2.1.2.2 w hw z hz).symm
      have := disjoint_of_chain hxo (span_size_pos z) hzold
      have hb' := chain_bounds hxn b hb
      simp only [Blk.Disjoint, Block.span, Blk.stop, Block.stop, hdr] at this hb' ⊢
      omega
    have hn := chain_spans hxn
    rw [SpansDisjoint, List.append_assoc, List.pairwise_append, List.pairwise_append] at hspans ⊢
    refine ⟨hspans.1, ⟨hn, hspans.2.1.2.1, ?_⟩, ?_⟩
    · intro b hb z hz
      exact (hout z (List.mem_append_right _ hz) b hb).symm
    · intro z hz w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hout z (List.mem_append_left _ hz) w hw
      · exact hspans.2.2 z hz w (List.mem_append_right _ hw)
  · -- class lists
    intro c a
    rw [hlists, hs.lists, r.allBlocks, r.allBlocks', freeIn_append, freeIn_append,
      freeIn_append, freeIn_append]
    have hpo : ¬ (FreeIn r.pre c a ∧ FreeIn old c a) := by
      rintro ⟨⟨b, hb, hba, _⟩, ⟨w, hw, hwa, _⟩⟩
      have h' : SpansDisjoint (r.pre ++ old) := by
        rw [SpansDisjoint] at hspans ⊢; exact List.Pairwise.sublist (by simp) hspans
      exact SpansDisjoint.addr_ne h' hb hw (hba.trans hwa.symm)
    have hqo : ¬ (FreeIn r.post c a ∧ FreeIn old c a) := by
      rintro ⟨⟨b, hb, hba, _⟩, ⟨w, hw, hwa, _⟩⟩
      have h' : SpansDisjoint (old ++ r.post) := by
        rw [SpansDisjoint] at hspans ⊢
        rw [List.append_assoc] at hspans
        exact (List.pairwise_append.1 hspans).2.1
      exact SpansDisjoint.addr_ne h' hw hb (hwa.trans hba.symm)
    constructor
    · rintro (⟨(hp | ho) | hq, hno⟩ | hn)
      · exact Or.inl (Or.inl hp)
      · exact absurd ho hno
      · exact Or.inr hq
      · exact Or.inl (Or.inr hn)
    · rintro ((hp | hn) | hq)
      · exact Or.inl ⟨Or.inl (Or.inl hp), fun ho => hpo ⟨hp, ho⟩⟩
      · exact Or.inr hn
      · exact Or.inl ⟨Or.inr hq, fun ho => hqo ⟨hq, ho⟩⟩
  · rw [r.allBlocks']; exact hlive

end Valloc.Model
