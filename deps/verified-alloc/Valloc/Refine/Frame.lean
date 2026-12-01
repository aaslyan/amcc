import Valloc.Refine.Shape

/-!
# What the heap leaves alone

The heap's operations write header words, the link words of free blocks,
and words inside the free block they work on. The payload of a block in use
is never written, nor any object but the heap's own lists and bitmaps. A
pool keeps its free list and chunk links in the payloads of the blocks it
took from the heap, so it relies on this.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Reads after writes at addresses that arithmetic tells apart. -/
macro "wsimp" : tactic => `(tactic| simp (disch := omega) only [Valloc.C.St.write_word, if_neg, if_pos,
  Block.stop, Model.hdr, if_true, if_false, ite_true, ite_false])


/-- `a` is a word of the payload of a block in use. -/
def UsedPayload (s : State) (a : Nat) : Prop :=
  ∃ u ∈ s.allBlocks, u.free = false ∧ u.addr + 16 ≤ a ∧ a + 8 ≤ u.stop

/-- Objects other than the heap's lists and bitmaps are unchanged. -/
def ObjFrame (hid : Nat) (st st' : St) : Prop :=
  ∀ id f i, (id ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) → st'.obj id f i = st.obj id f i

theorem ObjFrame.refl {hid : Nat} {st : St} : ObjFrame hid st st := fun _ _ _ _ => rfl

theorem ObjFrame.trans {hid : Nat} {st₁ st₂ st₃ : St} (h₁ : ObjFrame hid st₁ st₂) (h₂ : ObjFrame hid st₂ st₃) :
    ObjFrame hid st₁ st₃ := fun id f i h => (h₂ id f i h).trans (h₁ id f i h)

theorem ObjFrame.of_eq {hid : Nat} {st st' : St} (h : st'.obj = st.obj) : ObjFrame hid st st' :=
  fun id f i _ => by rw [h]

/-- A used payload word is outside a free block's bytes and its next header. -/
theorem Shape.used_clear {s : State} (hs : Shape s) {a : Nat} (ha : UsedPayload s a) {x : Block}
    (hx : x ∈ s.allBlocks) (hxf : x.free = true) : a + 8 ≤ x.addr ∨ x.stop + 16 ≤ a := by
  obtain ⟨u, hu, huf, h1, h2⟩ := ha
  have hne : u.addr ≠ x.addr := by
    intro e
    have := SpansDisjoint.unique hs.spans hu hx e
    subst this; rw [hxf] at huf; cases huf
  have hd := SpansDisjoint.disj hs.spans hu hx hne
  rw [span_disjoint_iff] at hd
  simp only [Block.stop, Model.hdr] at hd h2 ⊢
  omega

/-- A used payload word is no block's header word. -/
theorem Shape.used_header {s : State} (hs : Shape s) {a : Nat} (ha : UsedPayload s a) {y : Block}
    (hy : y ∈ s.allBlocks) : a ≠ y.addr ∧ a ≠ y.addr + 8 := by
  obtain ⟨u, hu, huf, h1, h2⟩ := ha
  by_cases hne : u.addr = y.addr
  · omega
  · have hd := SpansDisjoint.disj hs.spans hu hy hne
    rw [span_disjoint_iff] at hd
    have := (hs.facts hy).min
    unfold Block.stop Model.hdr at *
    omega

/-- A used payload word is no link word of a listed block. -/
theorem Shape.used_notLink {s : State} (hs : Shape s) {a : Nat} (ha : UsedPayload s a) {c z : Nat}
    (hz : z ∈ s.getList c) : a ≠ z + 16 ∧ a ≠ z + 24 := by
  obtain ⟨y, hy, hya, hyf, _⟩ := hs.listed c z hz
  subst hya
  have := hs.used_clear ha hy hyf
  have := (hs.facts hy).min
  unfold Block.stop Model.hdr at *
  constructor <;> omega

/-- Used blocks survive a replacement of free blocks. -/
theorem UsedPayload.replace {s s' : State} {old new : List Block} (r : Replaces s s' old new)
    (hold : ∀ y ∈ old, y.free = true) {a : Nat} (ha : UsedPayload s a) : UsedPayload s' a := by
  obtain ⟨u, hu, huf, h1, h2⟩ := ha
  refine ⟨u, ?_, huf, h1, h2⟩
  have hall := State.allBlocks_split r.hreg
  have hall' := State.allBlocks_split r.hreg'
  rw [hall, r.hblk] at hu; rw [hall']
  simp only [List.mem_append] at hu ⊢
  rcases hu with (hA | (hbp | hold') | hbq) | hC
  · exact Or.inl (Or.inl hA)
  · exact Or.inl (Or.inr (Or.inl (Or.inl hbp)))
  · exact absurd (hold u hold') (by simp [huf])
  · exact Or.inl (Or.inr (Or.inr hbq))
  · exact Or.inr hC

theorem UsedPayload.lists {s s' : State} (h : s'.regions = s.regions) {a : Nat} (ha : UsedPayload s a) :
    UsedPayload s' a := by
  obtain ⟨u, hu, huf, h1, h2⟩ := ha
  exact ⟨u, by simpa [State.allBlocks, h] using hu, huf, h1, h2⟩

theorem UsedPayload.addRegion {s : State} {r : Blk} {a : Nat} (ha : UsedPayload s a) :
    UsedPayload (Model.addRegion s r) a := by
  obtain ⟨u, hu, huf, h1, h2⟩ := ha
  refine ⟨u, ?_, huf, h1, h2⟩
  unfold Model.addRegion
  split
  · dsimp only
    generalize firstBlock r = bs
    have hu' : ∃ R ∈ s.regions, u ∈ R.blocks := List.mem_flatMap.1 hu
    rcases bs with _ | ⟨b, _ | ⟨c, bs⟩⟩ <;>
      simp only [State.allBlocks, State.push, State.setList, List.flatMap_cons, List.mem_append] <;>
      exact Or.inr (List.mem_flatMap.2 hu')
  · exact hu

/-- A word of the payload of a block in use other than the one at `b`. -/
def UsedPayloadBut (s : State) (b a : Nat) : Prop :=
  ∃ u ∈ s.allBlocks, u.free = false ∧ u.addr ≠ b ∧ u.addr + 16 ≤ a ∧ a + 8 ≤ u.stop

theorem UsedPayloadBut.used {s : State} {b a : Nat} (h : UsedPayloadBut s b a) : UsedPayload s a := by
  obtain ⟨u, hu, huf, _, h1, h2⟩ := h; exact ⟨u, hu, huf, h1, h2⟩

/-- Such a word is outside the block at `b` and its next header. -/
theorem Shape.usedBut_clear {s : State} (hs : Shape s) {b a : Nat} (ha : UsedPayloadBut s b a) {x : Block}
    (hx : x ∈ s.allBlocks) (hxb : x.addr = b) : a + 8 ≤ x.addr ∨ x.stop + 16 ≤ a := by
  obtain ⟨u, hu, _, hne, h1, h2⟩ := ha
  have hd := SpansDisjoint.disj hs.spans hu hx (by rw [hxb]; exact hne)
  rw [span_disjoint_iff] at hd
  unfold Block.stop Model.hdr at *
  omega

/-- Replacing free blocks and the one at `b`: the other used blocks remain. -/
theorem UsedPayloadBut.replace {s s' : State} {old new : List Block} (r : Replaces s s' old new) {b a : Nat}
    (hold : ∀ y ∈ old, y.free = true ∨ y.addr = b) (ha : UsedPayloadBut s b a) : UsedPayload s' a := by
  obtain ⟨u, hu, huf, hne, h1, h2⟩ := ha
  refine ⟨u, ?_, huf, h1, h2⟩
  have hall := State.allBlocks_split r.hreg
  have hall' := State.allBlocks_split r.hreg'
  rw [hall, r.hblk] at hu; rw [hall']
  simp only [List.mem_append] at hu ⊢
  rcases hu with (hA | (hbp | hold') | hbq) | hC
  · exact Or.inl (Or.inl hA)
  · exact Or.inl (Or.inr (Or.inl (Or.inl hbp)))
  · rcases hold u hold' with h | h
    · rw [huf] at h; cases h
    · exact absurd h hne
  · exact Or.inl (Or.inr (Or.inr hbq))
  · exact Or.inr hC

/-- Pointers into the heap's regions mean the same in both states. -/
def PtSame (s : State) (st st' : St) (loc loc' : Nat → Nat) : Prop :=
  ∀ a, (∃ R ∈ s.regions, R.base ≤ a ∧ a < R.base + R.len) → pt st' loc' a = pt st loc a

theorem PtSame.of_regions {s : State} {st st' : St} {loc : Nat → Nat} (h : st'.regions = st.regions) :
    PtSame s st st' loc loc := fun a _ => pt_congr h loc a

theorem PtSame.trans {s : State} {st₁ st₂ st₃ : St} {l₁ l₂ l₃ : Nat → Nat} (h₁ : PtSame s st₁ st₂ l₁ l₂)
    (h₂ : PtSame s st₂ st₃ l₂ l₃) : PtSame s st₁ st₃ l₁ l₃ := fun a ha => (h₂ a ha).trans (h₁ a ha)

end Valloc.Refine
