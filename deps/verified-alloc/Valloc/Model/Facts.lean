import Valloc.Model.Replace
import Valloc.Model.Arith

/-!
# Facts the operation proofs share

The search, `modifyAt`, blocks' sizes and alignment under the invariant,
neighbours of a free block, and pushing on a class list.
-/

namespace Valloc.Model

/-! ## Search -/

theorem search_some {s : State} {ci c : Nat} (h : s.search ci = some c) :
    ci ≤ c ∧ c < classes ∧ s.getList c ≠ [] := by
  unfold State.search at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.mem_range'_1] at hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff] at hp
  exact ⟨hm.1, by omega, hp⟩

theorem search_none {s : State} {ci : Nat} (h : s.search ci = none) :
    ∀ c, ci ≤ c → c < classes → s.getList c = [] := by
  intro c h1 h2
  unfold State.search at h
  rw [List.find?_eq_none] at h
  have := h c (by simp [List.mem_range'_1]; omega)
  simpa using this

/-! ## `modifyAt` -/

theorem modifyAt_some {β : Type} {s : State} {a : Nat}
    {f : List Block → Block → List Block → Option (State × List Block × β)}
    {s'' : State} {x : β} (h : s.modifyAt a f = some (s'', x)) :
    ∃ rp R rq bp b bq s' bs, s.regions = rp ++ R :: rq ∧ R.blocks = bp ++ b :: bq ∧
      b.addr = a ∧ f bp b bq = some (s', bs, x) ∧
      s'' = { s' with regions := rp ++ { R with blocks := bs } :: rq } := by
  unfold State.modifyAt at h
  cases h1 : splitBy (Region.hasBlock a) s.regions with
  | none => simp [h1] at h
  | some t =>
    obtain ⟨rp, R, rq⟩ := t
    simp only [h1] at h
    cases h2 : splitBy (·.addr == a) R.blocks with
    | none => simp [h2] at h
    | some t =>
      obtain ⟨bp, b, bq⟩ := t
      simp only [h2] at h
      cases h3 : f bp b bq with
      | none => simp [h3] at h
      | some t =>
        obtain ⟨s', bs, y⟩ := t
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, _⟩ := splitBy_some h1
        obtain ⟨e2, hb⟩ := splitBy_some h2
        exact ⟨rp, R, rq, bp, b, bq, s', bs, e1, e2, by simpa using hb, h3, rfl⟩

theorem splitBy_eq {α : Type} {p : α → Bool} :
    ∀ {pre : List α} {x : α} {post : List α}, (∀ y ∈ pre, p y = false) → p x = true →
      splitBy p (pre ++ x :: post) = some (pre, x, post)
  | [], x, post, _, hx => by simp [splitBy, hx]
  | y :: ys, x, post, hy, hx => by
    have hy1 : p y = false := hy y (by simp)
    have ih := splitBy_eq (pre := ys) (post := post) (fun z hz => hy z (by simp [hz])) hx
    simp [splitBy, hy1, ih]

/-- Under the invariant, `modifyAt` finds the block at its address. -/
theorem modifyAt_eq {β : Type} {s : State} (hsp : SpansDisjoint s.allBlocks)
    {f : List Block → Block → List Block → Option (State × List Block × β)}
    {rp rq : List Region} {R : Region} {bp bq : List Block} {b : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ b :: bq) :
    s.modifyAt b.addr f = (f bp b bq).map fun (s', bs, x) =>
      ({ s' with regions := rp ++ { R with blocks := bs } :: rq }, x) := by
  have hall := State.allBlocks_split hreg
  rw [hall, hblk] at hsp
  unfold State.modifyAt
  have h1 : splitBy (Region.hasBlock b.addr) s.regions = some (rp, R, rq) := by
    rw [hreg]
    apply splitBy_eq
    · intro R' hR'
      simp only [Region.hasBlock, List.any_eq_false, beq_iff_eq]
      intro w hw hwa
      have hw' : w ∈ rp.flatMap (·.blocks) := List.mem_flatMap.2 ⟨R', hR', hw⟩
      have hb' : b ∈ bp ++ b :: bq := by simp
      have h' : SpansDisjoint (rp.flatMap (·.blocks) ++ (bp ++ b :: bq)) := by
        rw [SpansDisjoint] at hsp ⊢
        exact List.Pairwise.sublist (by simp) hsp
      exact SpansDisjoint.addr_ne h' hw' hb' hwa
    · simp [Region.hasBlock, hblk]
  have h2 : splitBy (·.addr == b.addr) R.blocks = some (bp, b, bq) := by
    rw [hblk]
    apply splitBy_eq
    · intro w hw
      simp only [beq_eq_false_iff_ne]
      have h' : SpansDisjoint (bp ++ b :: bq) := by
        rw [SpansDisjoint] at hsp ⊢
        exact List.Pairwise.sublist (by simp) hsp
      exact SpansDisjoint.addr_ne (l₂ := b :: bq) h' hw (by simp)
    · simp
  simp only [h1, h2]
  cases f bp b bq <;> rfl

/-! ## Blocks under the invariant -/

theorem chain_mod8 : ∀ {p q : Nat} {l : List Block}, Chain p l q → p % 8 = 0 →
    (∀ b ∈ l, b.size % 8 = 0) → ∀ b ∈ l, b.addr % 8 = 0
  | p, q, [], _, _, _, b, hb => by simp at hb
  | p, q, c :: l, h, hp, hs, b, hb => by
    have hc := h.1
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := hs c (by simp)
      exact chain_mod8 h.2 (by simp [Block.stop, hdr]; omega) (fun x hx => hs x (by simp [hx])) b hb

theorem pad_spec (a : Nat) : (a + pad a) % 8 = 0 ∧ pad a ≤ 7 := by
  simp only [pad]; omega

/-- A block's header and payload lie in its region. -/
theorem Region.Ok.within {R : Region} (h : R.Ok) {b : Block} (hb : b ∈ R.blocks) :
    R.start ≤ b.addr ∧ b.stop + hdr ≤ R.base + R.len ∧ b.stop + hdr ≤ R.start + R.usable := by
  by_cases hbig : R.big = true
  · obtain ⟨_, hch⟩ := h.shape hbig
    have := chain_bounds hch b hb
    have hp := pad_spec R.base
    simp only [Region.big, decide_eq_true_eq] at hbig
    simp only [Region.sentinel, Region.start, Region.usable, hdr] at this ⊢
    have : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
    omega
  · have := h.small (by simpa using hbig)
    simp [this] at hb

structure BlockFacts (b : Block) : Prop where
  addr8 : b.addr % 8 = 0
  size8 : b.size % 8 = 0
  min   : 16 ≤ b.size
  small : b.size + 32 ≤ 2 ^ 30

theorem Inv.facts {s : State} (hs : Inv s) {b : Block} (hb : b ∈ s.allBlocks) : BlockFacts b := by
  obtain ⟨R, hR, hbR⟩ := List.mem_flatMap.1 hb
  have hok := hs.ok R hR
  have hw := hok.within hbR
  have hsz := hok.sizes b hbR
  have hle := hok.len_le
  by_cases hbig : R.big = true
  · obtain ⟨_, hch⟩ := hok.shape hbig
    have hp := pad_spec R.base
    have := chain_mod8 hch (by simp only [Region.start]; exact hp.1) (fun x hx => (hok.sizes x hx).2) b hbR
    simp only [Block.stop, hdr, maxRegion, blockMin, Region.start] at hw hsz hle
    exact ⟨this, hsz.2, hsz.1, by omega⟩
  · simp [hok.small (by simpa using hbig)] at hbR

theorem Inv.class_lt {s : State} (hs : Inv s) {b : Block} (hb : b ∈ s.allBlocks) :
    insertClass b.size < s.lists.size := by
  rw [hs.size]
  exact insertClass_lt_classes (by have := (hs.facts hb).small; omega)

/-! ## Neighbours -/

theorem noAdj_neighbours {bp bq : List Block} {b : Block} (h : NoAdjFree (bp ++ b :: bq))
    (hb : b.free = true) :
    (∀ x, bp.getLast? = some x → x.free = false) ∧ (∀ y, bq.head? = some y → y.free = false) := by
  rw [noAdjFree_append] at h
  obtain ⟨_, h2, h3⟩ := h
  constructor
  · intro x hx
    have := h3 x b hx (by simp)
    cases hxf : x.free <;> simp_all
  · intro y hy
    cases bq with
    | nil => simp at hy
    | cons z zs =>
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy
      simp only [NoAdjFree] at h2
      cases hzf : z.free <;> simp_all

/-- A free run between used neighbours keeps free blocks apart. -/
theorem noAdj_replace {bp bq mid : List Block} (hp : NoAdjFree bp) (hq : NoAdjFree bq)
    (hm : NoAdjFree mid)
    (hl : ∀ x, bp.getLast? = some x → x.free = false)
    (hr : ∀ y, bq.head? = some y → y.free = false) :
    NoAdjFree (bp ++ mid ++ bq) := by
  rw [noAdjFree_append, noAdjFree_append]
  refine ⟨⟨hp, hm, fun x y hx _ => by simp [hl x hx]⟩, hq, fun x y _ hy => by simp [hr y hy]⟩

theorem noAdjFree_left {l₁ l₂ : List Block} (h : NoAdjFree (l₁ ++ l₂)) : NoAdjFree l₁ :=
  (noAdjFree_append.1 h).1

theorem noAdjFree_right {l₁ l₂ : List Block} (h : NoAdjFree (l₁ ++ l₂)) : NoAdjFree l₂ :=
  (noAdjFree_append.1 h).2.1

/-! ## Pushing on a class list -/

theorem push_mem {s : State} {x : Block} (hc : insertClass x.size < s.lists.size) (c a : Nat) :
    a ∈ (s.push x).getList c ↔ a ∈ s.getList c ∨ (insertClass x.size = c ∧ a = x.addr) := by
  rw [State.getList_push _ _ _ hc]
  split <;> simp_all [or_comm]

theorem push_nodup {s : State} {x : Block} (hc : insertClass x.size < s.lists.size)
    (hn : ∀ c, (s.getList c).Nodup) (hx : x.addr ∉ s.getList (insertClass x.size)) :
    ∀ c, ((s.push x).getList c).Nodup := by
  intro c
  rw [State.getList_push _ _ _ hc]
  split
  · next h => subst h; exact List.nodup_cons.2 ⟨hx, hn _⟩
  · exact hn c

end Valloc.Model
