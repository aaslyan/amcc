import Valloc.Model.Fit

/-!
# Allocating with growth

`allocGrow` is `tlsf_alloc`: a fit over the regions the heap has, then, if
that fails, one region from the source and one more fit. It keeps the
invariant; on success it may have added one region; on failure the heap is
the old one, or the old one with one region too small for the request.
-/

namespace Valloc.Model

theorem request_le (n al grow : Nat) : request n al grow ≤ maxRegion := Nat.min_le_left _ _

theorem addRegion_cases {s : State} (hs : Inv s) (r : Blk) :
    addRegion s r = s ∨ (s.fresh r = true ∧
      (addRegion s r).view = { s.view with regions := r :: s.view.regions }) := by
  cases hf : s.fresh r
  · left; simp [addRegion, hf]
  · right; exact ⟨rfl, (addRegion_fresh hs hf).2⟩

theorem allocGrow_inv {s : State} (hs : Inv s) (n al grow : Nat) (src : Nat → Option Nat) :
    Inv (allocGrow s n al grow src).2 := by
  unfold allocGrow
  split
  · next p s' hm => exact (allocate_some hs hm).1
  · split
    · exact hs
    · split
      · exact hs
      · next b _ =>
        split
        · next p s' hm => exact (allocate_some (addRegion_inv hs _) hm).1
        · exact addRegion_inv hs _

theorem allocGrow_fit {s : State} {n al grow : Nat} {src : Nat → Option Nat} {p : Nat} {s' : State}
    (h : allocate s n al = some (p, s')) : allocGrow s n al grow src = (some p, s') := by
  simp only [allocGrow, h]

theorem allocGrow_some {s : State} (hs : Inv s) {n al grow : Nat} {src : Nat → Option Nat} {a : Nat}
    {s' : State} (h : allocGrow s n al grow src = (some a, s')) :
    a % al = 0 ∧ ∃ sz rs, n ≤ sz ∧ rs.length ≤ 1 ∧
      s'.view = ⟨rs ++ s.view.regions, ⟨a, sz⟩ :: s.view.live⟩ := by
  unfold allocGrow at h
  split at h
  · next p s₁ hm =>
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, h2, sz, h3, h4, h5⟩ := allocate_some hs hm
    exact ⟨h2, sz, [], h3, by simp, by simp [State.view, h4, h5]⟩
  · split at h
    · simp at h
    · split at h
      · simp at h
      · next b _ =>
        split at h
        · next p s₁ hm =>
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hs1 := addRegion_inv hs ⟨b, request n al grow⟩
          obtain ⟨_, h2, sz, h3, h4, h5⟩ := allocate_some hs1 hm
          refine ⟨h2, sz, ?_⟩
          rcases addRegion_cases hs ⟨b, request n al grow⟩ with he | ⟨_, hv⟩
          · rw [he] at h4 h5
            exact ⟨[], h3, by simp, by simp [State.view, h4, h5]⟩
          · refine ⟨[⟨b, request n al grow⟩], h3, by simp, ?_⟩
            have hr : s₁.regions.map Region.toBlk = (⟨b, request n al grow⟩ : Blk) :: s.view.regions := by
              rw [h5]; exact congrArg View.regions hv
            have hl : (addRegion s ⟨b, request n al grow⟩).live = s.live := congrArg View.live hv
            simp [State.view, hr, h4, hl]
        · simp at h

theorem allocGrow_none {s : State} (hs : Inv s) {n al grow : Nat} {src : Nat → Option Nat}
    {s' : State} (h : allocGrow s n al grow src = (none, s')) :
    allocate s n al = none ∧ (s'.view = s.view ∨
      ∃ r : Blk, r.size < growSize n al ∧ s'.view = { s.view with regions := r :: s.view.regions }) := by
  unfold allocGrow at h
  split at h
  · simp at h
  · next hm =>
    refine ⟨hm, ?_⟩
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact Or.inl rfl
    · next hrej =>
      split at h
      · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact Or.inl rfl
      · next b _ =>
        split at h
        · simp at h
        · next hm2 =>
          simp only [Prod.mk.injEq] at h
          rw [← h.2]
          rcases addRegion_cases hs ⟨b, request n al grow⟩ with he | ⟨hf, hv⟩
          · rw [he]; exact Or.inl rfl
          · refine Or.inr ⟨⟨b, request n al grow⟩, ?_, hv⟩
            -- a region of `growSize` bytes would have been enough
            simp only [not_or, Bool.not_eq_true', Bool.not_eq_false, Nat.not_lt] at hrej
            obtain ⟨hn, hal, _⟩ := hrej
            rcases Nat.lt_or_ge (request n al grow) (growSize n al) with hlt | hge
            · exact hlt
            · exfalso
              obtain ⟨_, _, hdis⟩ := fresh_iff.1 hf
              have := allocate_addRegion hs (r := ⟨b, request n al grow⟩) hdis (by omega)
                (isPow2_of_pow2 hal) hge (request_le n al grow)
              rw [hm2] at this; cases this

end Valloc.Model
