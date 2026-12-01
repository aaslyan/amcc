import Valloc.Model.Heap

/-!
# The heap invariant

`Inv s` says the model state is a well-formed TLSF heap:

* each region is tiled from its first header to its sentinel by its
  blocks (`Chain`), sizes are multiples of 8 and at least 16, and no two
  physically adjacent blocks are both free (`NoAdjFree`);
* regions are disjoint, and so are the spans (header + payload) of all
  blocks;
* class list `c` holds exactly the addresses of the free blocks of class
  `c`, each once;
* `live` is a permutation of the used blocks' payloads.

Plus the basic facts about chains, `splitBy` and the class lists that the
operation proofs share.
-/

namespace Valloc.Model

open Blk

/-- `bs` tiles `[p, q)`: each block starts where the previous one stops. -/
def Chain : Nat → List Block → Nat → Prop
  | p, [], q => p = q
  | p, b :: bs, q => b.addr = p ∧ Chain b.stop bs q

/-- No two adjacent blocks are both free (TLSF merges on free). -/
def NoAdjFree : List Block → Prop
  | b :: c :: bs => ¬(b.free = true ∧ c.free = true) ∧ NoAdjFree (c :: bs)
  | _ => True

structure Region.Ok (R : Region) : Prop where
  len_pos : 0 < R.len
  len_le  : R.len ≤ maxRegion
  shape   : R.big = true → R.blocks ≠ [] ∧ Chain R.start R.blocks R.sentinel
  small   : R.big = false → R.blocks = []
  sizes   : ∀ b ∈ R.blocks, blockMin ≤ b.size ∧ b.size % 8 = 0
  noadj   : NoAdjFree R.blocks

/-- A used block's payload. -/
def usedOf (b : Block) : Option Blk := if b.free then none else some b.payload

/-- Free block `b` of class `c` at address `a`. -/
def FreeIn (l : List Block) (c a : Nat) : Prop :=
  ∃ b ∈ l, b.addr = a ∧ b.free = true ∧ insertClass b.size = c

/-- Spans of distinct list entries are disjoint. -/
def SpansDisjoint (l : List Block) : Prop := l.Pairwise fun x y => x.span.Disjoint y.span

structure Inv (s : State) : Prop where
  size     : s.lists.size = classes
  ok       : ∀ R ∈ s.regions, R.Ok
  disjoint : (s.regions.map Region.toBlk).Pairwise Blk.Disjoint
  spans    : SpansDisjoint s.allBlocks
  lists    : ∀ c a, a ∈ s.getList c ↔ FreeIn s.allBlocks c a
  nodup    : ∀ c, (s.getList c).Nodup
  live     : s.live.Perm (s.allBlocks.filterMap usedOf)

/-! ## `splitBy` -/

theorem splitBy_some {α : Type} {p : α → Bool} :
    ∀ {l : List α} {pre : List α} {x : α} {post : List α},
      splitBy p l = some (pre, x, post) → l = pre ++ x :: post ∧ p x = true
  | [], _, _, _, h => by simp [splitBy] at h
  | y :: ys, pre, x, post, h => by
    unfold splitBy at h
    by_cases hy : p y
    · simp only [hy, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hy⟩
    · simp only [hy] at h
      cases hs : splitBy p ys with
      | none => simp [hs] at h
      | some t =>
        obtain ⟨l, z, r⟩ := t
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
          if_false] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, hz⟩ := splitBy_some hs
        exact ⟨by simp [e], hz⟩

theorem splitBy_none {α : Type} {p : α → Bool} :
    ∀ {l : List α}, splitBy p l = none → ∀ x ∈ l, p x = false
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    unfold splitBy at h
    by_cases hy : p y
    · simp [hy] at h
    · simp only [hy, Bool.false_eq_true, if_false, Option.map_eq_none_iff] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hy
      · exact splitBy_none h x hx

/-! ## Chains -/

theorem chain_append :
    ∀ {p q : Nat} {l₁ l₂ : List Block},
      Chain p (l₁ ++ l₂) q ↔ ∃ m, Chain p l₁ m ∧ Chain m l₂ q
  | p, q, [], l₂ => by simp [Chain]
  | p, q, b :: l₁, l₂ => by
    simp only [List.cons_append, Chain]
    rw [chain_append]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

theorem chain_le : ∀ {p q : Nat} {l : List Block}, Chain p l q → p ≤ q
  | p, q, [], h => by simp [Chain] at h; omega
  | p, q, b :: l, h => by
    have := chain_le h.2
    have h1 := h.1
    simp [Block.stop, hdr] at this
    omega

/-- Every block of a chain lies in it, after its start. -/
theorem chain_bounds : ∀ {p q : Nat} {l : List Block}, Chain p l q →
    ∀ b ∈ l, p ≤ b.addr ∧ b.stop ≤ q
  | p, q, [], _, b, hb => by simp at hb
  | p, q, c :: l, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨Nat.le_of_eq h.1.symm, chain_le h.2⟩
    · have := chain_bounds h.2 b hb
      have hc := h.1
      simp [Block.stop, hdr] at this ⊢
      omega

theorem span_disjoint_iff (x y : Block) :
    x.span.Disjoint y.span ↔ x.stop ≤ y.addr ∨ y.stop ≤ x.addr := by
  simp [Blk.Disjoint, Block.span, Blk.stop, Block.stop, Nat.add_assoc]

/-- A chain's blocks have disjoint spans. -/
theorem chain_spans : ∀ {p q : Nat} {l : List Block}, Chain p l q → SpansDisjoint l
  | p, q, [], _ => List.Pairwise.nil
  | p, q, c :: l, h => by
    refine List.Pairwise.cons ?_ (chain_spans h.2)
    intro b hb
    rw [span_disjoint_iff]
    exact Or.inl (chain_bounds h.2 b hb).1

/-- A block disjoint from every block of a chain is disjoint from the
whole chain. -/
theorem disjoint_of_chain : ∀ {p q : Nat} {l : List Block} {z : Blk}, Chain p l q →
    0 < z.size → (∀ b ∈ l, z.Disjoint b.span) → z.stop ≤ p ∨ q ≤ z.addr ∨ p = q
  | p, q, [], z, h, _, _ => by simp [Chain] at h; omega
  | p, q, c :: l, z, h, hz, hd => by
    have h1 := hd c (by simp)
    have h2 := disjoint_of_chain h.2 hz (fun b hb => hd b (by simp [hb]))
    have hc := h.1
    simp only [Blk.Disjoint, Block.span, Blk.stop, Block.stop, hdr] at h1 h2 ⊢
    have := chain_le h.2
    simp [Block.stop, hdr] at this
    omega

theorem chain_ne_nil {p q : Nat} {l : List Block} (h : Chain p l q) (hpq : p < q) : l ≠ [] := by
  rintro rfl; simp [Chain] at h; omega

/-! ## No adjacent free blocks -/

theorem noAdjFree_append : ∀ {l₁ l₂ : List Block},
    NoAdjFree (l₁ ++ l₂) ↔ NoAdjFree l₁ ∧ NoAdjFree l₂ ∧
      ∀ x y, l₁.getLast? = some x → l₂.head? = some y → ¬(x.free = true ∧ y.free = true)
  | [], l₂ => by simp [NoAdjFree]
  | [b], [] => by simp [NoAdjFree]
  | [b], c :: l₂ => by simp [NoAdjFree]; exact and_comm
  | b :: c :: l₁, l₂ => by
    have ih := @noAdjFree_append (c :: l₁) l₂
    simp only [List.cons_append, NoAdjFree] at ih ⊢
    rw [ih]
    have : (b :: c :: l₁).getLast? = (c :: l₁).getLast? := by simp [List.getLast?_cons_cons]
    rw [this]
    simp only [and_assoc]

/-! ## Class lists -/

namespace State

theorem getList_setList (s : State) {c c' : Nat} (l : List Nat) (hc : c < s.lists.size) :
    (s.setList c l).getList c' = if c = c' then l else s.getList c' := by
  simp only [getList, setList]
  by_cases h : c = c'
  · subst h; simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hc]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h, h]

@[simp] theorem setList_size (s : State) (c : Nat) (l : List Nat) :
    (s.setList c l).lists.size = s.lists.size := by simp [setList]

@[simp] theorem setList_regions (s : State) (c : Nat) (l : List Nat) :
    (s.setList c l).regions = s.regions := rfl

@[simp] theorem setList_live (s : State) (c : Nat) (l : List Nat) :
    (s.setList c l).live = s.live := rfl

@[simp] theorem push_regions (s : State) (b : Block) : (s.push b).regions = s.regions := rfl
@[simp] theorem push_live (s : State) (b : Block) : (s.push b).live = s.live := rfl
@[simp] theorem push_size (s : State) (b : Block) : (s.push b).lists.size = s.lists.size := by
  simp [push]
@[simp] theorem unlink_regions (s : State) (b : Block) : (s.unlink b).regions = s.regions := rfl
@[simp] theorem unlink_live (s : State) (b : Block) : (s.unlink b).live = s.live := rfl
@[simp] theorem unlink_size (s : State) (b : Block) : (s.unlink b).lists.size = s.lists.size := by
  simp [unlink]

theorem getList_push (s : State) (b : Block) (c : Nat) (hc : insertClass b.size < s.lists.size) :
    (s.push b).getList c =
      if insertClass b.size = c then b.addr :: s.getList c else s.getList c := by
  simp only [push]
  rw [getList_setList _ _ hc]
  split <;> simp_all

theorem getList_unlink (s : State) (b : Block) (c : Nat) (hc : insertClass b.size < s.lists.size) :
    (s.unlink b).getList c =
      if insertClass b.size = c then (s.getList c).erase b.addr else s.getList c := by
  simp only [unlink]
  rw [getList_setList _ _ hc]
  split <;> simp_all

theorem allBlocks_split {s : State} {rp rq : List Region} {R : Region}
    (h : s.regions = rp ++ R :: rq) :
    s.allBlocks = rp.flatMap (·.blocks) ++ R.blocks ++ rq.flatMap (·.blocks) := by
  simp [allBlocks, h, List.flatMap_append, List.append_assoc]

end State

/-! ## Spans -/

theorem span_size_pos (b : Block) : 0 < b.span.size := by simp [Block.span, hdr]; omega

theorem not_disjoint_same_addr {x y : Block} (h : x.addr = y.addr) : ¬ x.span.Disjoint y.span := by
  rw [span_disjoint_iff]; simp [Block.stop, hdr]; omega

/-- In a list with disjoint spans, an address names one block. -/
theorem SpansDisjoint.unique : ∀ {l : List Block}, SpansDisjoint l →
    ∀ {x y : Block}, x ∈ l → y ∈ l → x.addr = y.addr → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, he => by
    rw [SpansDisjoint, List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · subst ex; exact absurd (h.1 y hy') (not_disjoint_same_addr he)
    · subst ey; exact absurd (h.1 x hx') (not_disjoint_same_addr he.symm)
    · exact SpansDisjoint.unique h.2 hx' hy' he

/-- Blocks at different addresses have disjoint spans. -/
theorem SpansDisjoint.disj : ∀ {l : List Block}, SpansDisjoint l →
    ∀ {x y : Block}, x ∈ l → y ∈ l → x.addr ≠ y.addr → x.span.Disjoint y.span
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, he => by
    rw [SpansDisjoint, List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · subst ex; subst ey; exact absurd rfl he
    · subst ex; exact h.1 y hy'
    · subst ey; exact (h.1 x hx').symm
    · exact SpansDisjoint.disj h.2 hx' hy' he

end Valloc.Model
