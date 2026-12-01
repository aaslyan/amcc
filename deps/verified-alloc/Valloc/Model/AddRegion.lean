import Valloc.Model.Free

/-!
# Adding a region keeps the invariant

`addRegion_fresh`: a fresh region (non-empty, at most `2^30` bytes,
disjoint from the others) is added as it is, with one free block if it is
large enough. `addRegion_inv`: anything else leaves the state alone.
-/

namespace Valloc.Model

theorem fresh_iff {s : State} {r : Blk} :
    s.fresh r = true ↔ 0 < r.size ∧ r.size ≤ maxRegion ∧ ∀ R ∈ s.regions, r.Disjoint R.toBlk := by
  simp [State.fresh, Blk.Disjoint, Region.toBlk, Blk.stop, List.all_eq_true, and_assoc]

theorem empty_inv : Inv State.empty := by
  refine ⟨by simp [State.empty, classes], by simp [State.empty], by simp [State.empty],
    by simp [State.empty, State.allBlocks, SpansDisjoint], ?_, ?_, by simp [State.empty, State.allBlocks]⟩
  · intro c a
    simp only [State.empty, State.getList, State.allBlocks, FreeIn, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> simp
  · intro c
    simp only [State.empty, State.getList, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp

/-- The region record `addRegion` adds. -/
def newRegion (r : Blk) : Region := ⟨r.addr, r.size, firstBlock r⟩

theorem newRegion_ok {r : Blk} (h0 : 0 < r.size) (hle : r.size ≤ maxRegion) :
    (newRegion r).Ok := by
  have hp := pad_spec r.addr
  refine ⟨h0, hle, ?_, ?_, ?_, ?_⟩
  · intro hbig
    simp only [newRegion, Region.big, decide_eq_true_eq] at hbig
    have hu : 48 ≤ (r.size - pad r.addr) / 8 * 8 := by omega
    simp only [newRegion, firstBlock, if_pos hbig]
    refine ⟨by simp, ?_⟩
    simp only [Chain, Region.start, Region.sentinel, Region.usable, Block.stop, hdr]
    constructor <;> first | trivial | omega
  · intro hsmall
    simp only [newRegion, Region.big, decide_eq_false_iff_not] at hsmall
    simp [newRegion, firstBlock, hsmall]
  · intro b hb
    simp only [newRegion, firstBlock] at hb
    split at hb
    · simp only [List.mem_singleton] at hb; subst hb
      simp only [blockMin, hdr]; omega
    · simp at hb
  · simp only [newRegion, firstBlock]; split <;> simp [NoAdjFree]

theorem newRegion_within {r : Blk} {b : Block} (hb : b ∈ (newRegion r).blocks) :
    r.addr ≤ b.addr ∧ b.addr + hdr + b.size ≤ r.addr + r.size := by
  have hp := pad_spec r.addr
  simp only [newRegion, firstBlock] at hb
  split at hb
  · simp only [List.mem_singleton] at hb; subst hb
    simp only [hdr]
    have : (r.size - pad r.addr) / 8 * 8 ≤ r.size - pad r.addr := Nat.div_mul_le_self _ _
    omega
  · simp at hb

/-- A block's span lies in its region's bytes. -/
theorem Region.Ok.span_within {R : Region} (h : R.Ok) {b : Block} (hb : b ∈ R.blocks) :
    R.base ≤ b.addr ∧ b.addr + hdr + b.size ≤ R.base + R.len := by
  have := h.within hb
  simp only [Region.start, Block.stop, hdr] at this ⊢
  omega

theorem addRegion_fresh {s : State} (hs : Inv s) {r : Blk} (hf : s.fresh r = true) :
    Inv (addRegion s r) ∧ (addRegion s r).view = { s.view with regions := r :: s.view.regions } := by
  obtain ⟨h0, hle, hdis⟩ := fresh_iff.1 hf
  have hok := newRegion_ok h0 hle
  -- the new region's blocks are disjoint from every old block
  have hsep : ∀ b ∈ (newRegion r).blocks, ∀ w ∈ s.allBlocks, b.span.Disjoint w.span := by
    intro b hb w hw
    obtain ⟨R, hR, hwR⟩ := List.mem_flatMap.1 hw
    have h1 := newRegion_within hb
    have h2 := (hs.ok R hR).span_within hwR
    have h3 := hdis R hR
    simp only [Blk.Disjoint, Blk.stop, Region.toBlk, Block.span, hdr] at h1 h2 h3 ⊢
    omega
  -- the new state, before pushing the block
  let s' : State := { s with regions := newRegion r :: s.regions }
  have hall' : s'.allBlocks = (newRegion r).blocks ++ s.allBlocks := by
    simp [s', State.allBlocks]
  have hregs : ∀ R ∈ s'.regions, R.Ok := by
    intro R hR
    simp only [s', List.mem_cons] at hR
    rcases hR with rfl | hR
    · exact hok
    · exact hs.ok R hR
  have hdisj : (s'.regions.map Region.toBlk).Pairwise Blk.Disjoint := by
    simp only [s', List.map_cons, List.pairwise_cons]
    refine ⟨?_, hs.disjoint⟩
    intro q hq
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hq
    exact hdis R hR
  have hspans : SpansDisjoint s'.allBlocks := by
    rw [hall', SpansDisjoint, List.pairwise_append]
    refine ⟨?_, hs.spans, hsep⟩
    simp only [newRegion, firstBlock]; split <;> simp
  have hlive : s'.live.Perm (s'.allBlocks.filterMap usedOf) := by
    rw [hall', List.filterMap_append]
    have : (newRegion r).blocks.filterMap usedOf = [] := by
      simp only [newRegion, firstBlock]; split <;> simp [usedOf]
    rw [this, List.nil_append]; exact hs.live
  have hview : s'.view = { s.view with regions := r :: s.view.regions } := by
    simp [s', State.view, newRegion, Region.toBlk]
  unfold addRegion
  rw [if_pos hf]
  show Inv (match firstBlock r with | [b] => s'.push b | _ => s') ∧
    (match firstBlock r with | [b] => s'.push b | _ => s').view = _
  cases hfb : firstBlock r with
  | nil =>
    have hnb : (newRegion r).blocks = [] := hfb
    refine ⟨⟨hs.size, hregs, hdisj, hspans, ?_, hs.nodup, hlive⟩, hview⟩
    intro c a
    show a ∈ s.getList c ↔ _
    rw [hall', hnb, List.nil_append]; exact hs.lists c a
  | cons b0 rest =>
    cases rest with
    | cons _ _ =>
      exfalso; simp only [firstBlock] at hfb; split at hfb <;> simp at hfb
    | nil =>
    dsimp only
    have hnb : (newRegion r).blocks = [b0] := hfb
    have hb0f : b0.free = true := by
      simp only [firstBlock] at hfb; split at hfb
      · simp only [List.cons.injEq] at hfb; rw [← hfb.1]
      · simp at hfb
    have hb0all : b0 ∈ s'.allBlocks := by rw [hall', hnb]; simp
    have hcl : insertClass b0.size < s'.lists.size := by
      have := hok.span_within (b := b0) (by rw [hnb]; simp)
      show _ < s.lists.size
      rw [hs.size]; apply insertClass_lt_classes
      simp only [newRegion, maxRegion, hdr] at this hle; omega
    have hfresh : b0.addr ∉ s'.getList (insertClass b0.size) := by
      intro hin
      obtain ⟨w, hw, hwa, _⟩ := (hs.lists _ _).1 hin
      exact not_disjoint_same_addr hwa.symm (hsep b0 (by rw [hnb]; simp) w hw)
    refine ⟨⟨by simp [s', hs.size], hregs, hdisj, hspans, ?_, push_nodup hcl hs.nodup hfresh, hlive⟩,
      by simpa using hview⟩
    intro c a
    show _ ↔ FreeIn s'.allBlocks c a
    rw [push_mem hcl, hall', hnb, freeIn_append, freeIn_single hb0f]
    show a ∈ s.getList c ∨ _ ↔ _
    rw [hs.lists]
    exact or_comm

/-- `addRegion` keeps the invariant, whatever the region. -/
theorem addRegion_inv {s : State} (hs : Inv s) (r : Blk) : Inv (addRegion s r) := by
  by_cases hf : s.fresh r = true
  · exact (addRegion_fresh hs hf).1
  · unfold addRegion; rw [if_neg hf]; exact hs

end Valloc.Model
