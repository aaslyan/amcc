import Valloc.Refine.Hdr
import Valloc.Model.Tlsf

/-!
# Facts from the representation and the model invariant

Every block header of the heap, and every sentinel, is a valid word of its
C region; distinct headers are at least 32 bytes apart.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem Rep.words {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Inv s) {R : Model.Region} (hR : R ∈ s.regions) {y : Block} (hy : y ∈ R.blocks) :
    WordsOk st loc y.addr := by
  obtain ⟨CR, h1, h2, h3, hloc⟩ := hr.regs R hR
  have hall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hy⟩
  have hf := hs.facts hall
  have hw := (hs.ok R hR).span_within hy
  have hmin := hf.min
  have h8 := hf.addr8
  simp only [Model.hdr] at hw
  have hl : ∀ k, k ≤ 24 → loc (y.addr + k) = loc R.base := fun k hk => hloc _ (by omega) (by omega)
  have hb : st.baseOf (loc R.base) = CR.base := baseOf_eq h1
  have hp : ∀ k, k ≤ 24 → k % 8 = 0 → PtOk st loc (y.addr + k) := by
    intro k hk hk8
    refine ⟨CR, by rw [hl k hk]; exact h1, by omega, by omega, by omega⟩
  have hl0 : loc y.addr = loc R.base := by simpa using hl 0 (by omega)
  refine ⟨?_, by simpa using hp 0 (by omega) rfl, hp 8 (by omega) rfl, hp 16 (by omega) rfl,
    hp 24 (by omega) rfl, by rw [hl 8 (by omega), hl0], by rw [hl 16 (by omega), hl0],
    by rw [hl 24 (by omega), hl0]⟩
  rw [hl0, hb]; omega

/-- Distinct blocks' headers are at least 32 bytes apart. -/
theorem Inv.spaced {s : State} (hs : Inv s) {x y : Block} (hx : x ∈ s.allBlocks)
    (hy : y ∈ s.allBlocks) (hne : x.addr ≠ y.addr) : x.addr + 32 ≤ y.addr ∨ y.addr + 32 ≤ x.addr := by
  have hd := SpansDisjoint.disj hs.spans hx hy hne
  rw [span_disjoint_iff] at hd
  have := (hs.facts hx).min
  have := (hs.facts hy).min
  simp only [Block.stop, Model.hdr] at hd
  omega

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The sentinel's words are valid, in its region's C region. -/
theorem Rep.sent {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Inv s) {R : Model.Region} (hR : R ∈ s.regions) (hbig : R.big = true) :
    PtOk st loc R.sentinel ∧ PtOk st loc (R.sentinel + 8) ∧ loc (R.sentinel + 8) = loc R.sentinel ∧
      st.baseOf (loc R.sentinel) ≤ R.sentinel ∧ loc R.sentinel = loc R.base := by
  obtain ⟨CR, h1, h2, h3, hloc⟩ := hr.regs R hR
  have hok := hs.ok R hR
  have hp := pad_spec R.base
  simp only [Region.big, decide_eq_true_eq] at hbig
  have hu1 : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
  have hu2 : 48 ≤ (R.len - pad R.base) / 8 * 8 := by omega
  have hT : R.sentinel = R.base + pad R.base + (R.len - pad R.base) / 8 * 8 - 16 := by
    simp [Region.sentinel, Region.start, Region.usable, Model.hdr]
  have hT8 : R.sentinel % 8 = 0 := by rw [hT]; omega
  have hl : ∀ k, k ≤ 8 → loc (R.sentinel + k) = loc R.base := fun k hk =>
    hloc _ (by omega) (by omega)
  have hb : st.baseOf (loc R.base) = CR.base := baseOf_eq h1
  have hl0 : loc R.sentinel = loc R.base := by simpa using hl 0 (by omega)
  refine ⟨⟨CR, by rw [hl0]; exact h1, by omega, by omega, hT8⟩,
    ⟨CR, by rw [hl 8 (by omega)]; exact h1, by omega, by omega, by omega⟩,
    by rw [hl 8 (by omega), hl0], by rw [hl0, hb]; omega, hl0⟩

/-- A block's next header (the next block's, or the sentinel) is in the same C region. -/
theorem Rep.next_loc {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Inv s) {R : Model.Region} (hR : R ∈ s.regions) {y : Block} (hy : y ∈ R.blocks) :
    loc y.stop = loc y.addr := by
  obtain ⟨CR, h1, h2, h3, hloc⟩ := hr.regs R hR
  have hw := (hs.ok R hR).within hy
  simp only [Region.start, Block.stop, Model.hdr] at hw ⊢
  have hp := pad_spec R.base
  rw [hloc _ (by omega) (by omega), hloc y.addr (by omega) (by omega)]

end Valloc.Refine
