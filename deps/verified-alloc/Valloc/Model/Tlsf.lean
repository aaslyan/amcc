import Valloc.Model.Grow

/-!
# The model is a `Heap`

`Tlsf` is the model state together with its invariant, the heap's growth
size and its region source. The source is the oracle, given as the answers
it will give, in order (each a base address, or nothing): any behaviour of
the C's source is such a list. Every operation keeps the invariant, so
`Tlsf` is closed under them, and each law is one of the theorems of
`Valloc.Model`.
-/

namespace Valloc.Model

/-- A TLSF heap: a model state that satisfies the invariant, the growth size
(`grow_bytes`) and the region source's answers to come. -/
structure Tlsf where
  st : State
  inv : Inv st
  growBytes : Nat := 2 ^ 30
  source : List (Option Nat) := []

namespace Tlsf

/-- A heap with this growth size and source. -/
def empty (grow : Nat := 2 ^ 30) (source : List (Option Nat) := []) : Tlsf :=
  ⟨State.empty, empty_inv, grow, source⟩

def addRegion (h : Tlsf) (r : Blk) : Tlsf :=
  { h with st := Model.addRegion h.st r, inv := addRegion_inv h.inv r }

def alloc (h : Tlsf) (n al : Nat) : Option (Nat × Tlsf) :=
  match hm : allocate h.st n al with
  | none => none
  | some (p, s') => some (p, { h with st := s', inv := (allocate_some h.inv hm).1 })

/-- Whether `tlsf_alloc` calls the source: the fit failed and the request is
one it accepts. -/
def asks (h : Tlsf) (n al : Nat) : Bool :=
  (allocate h.st n al).isNone && !(n = 0 || !pow2 al || 2 ^ 30 < n + al)

/-- `tlsf_alloc`: one source answer is used if the fit fails. -/
def grow (h : Tlsf) (n al : Nat) : Option Nat × Tlsf :=
  let r := allocGrow h.st n al h.growBytes fun _ => h.source.headD none
  (r.1, { h with st := r.2, inv := allocGrow_inv h.inv _ _ _ _,
                 source := if h.asks n al then h.source.tail else h.source })

def free (h : Tlsf) (p : Nat) : Tlsf := { h with st := release h.st p, inv := release_inv h.inv p }

theorem alloc_eq_none {h : Tlsf} {n al : Nat} : alloc h n al = none ↔ allocate h.st n al = none := by
  unfold alloc
  split <;> simp_all

theorem alloc_eq_some {h : Tlsf} {n al p : Nat} {h' : Tlsf} :
    alloc h n al = some (p, h') → allocate h.st n al = some (p, h'.st) := by
  unfold alloc
  split
  · simp
  · next p' s' hm =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact hm

theorem ext' {h h' : Tlsf} (h1 : h.st = h'.st) (h2 : h.growBytes = h'.growBytes)
    (h3 : h.source = h'.source) : h = h' := by
  cases h; cases h'; simp only at h1 h2 h3; subst h1 h2 h3; rfl

theorem alloc_some_eq {h : Tlsf} {n al p : Nat} {h' : Tlsf} (hm : alloc h n al = some (p, h')) :
    h'.growBytes = h.growBytes ∧ h'.source = h.source := by
  unfold alloc at hm
  split at hm
  · simp at hm
  · simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, rfl⟩

end Tlsf

instance : Heap Tlsf where
  view h := h.st.view
  empty := Tlsf.empty
  addRegion := Tlsf.addRegion
  alloc := Tlsf.alloc
  grow := Tlsf.grow
  free := Tlsf.free
  slBits := 5
  overhead := hdr
  maxRegion := maxRegion
  slack := slack
  growSize := growSize
  empty_view := rfl
  addRegion_view := by
    intro h r hd h0 hle
    exact (addRegion_fresh h.inv (fresh_iff.2 ⟨h0, hle, fun R hR =>
      hd R.toBlk (List.mem_map.2 ⟨R, hR, rfl⟩)⟩)).2
  alloc_some := by
    intro h n al a h' _ _ hm
    obtain ⟨_, h2, sz, h3, h4, h5⟩ := allocate_some h.inv (Tlsf.alloc_eq_some hm)
    refine ⟨h2, sz, h3, ?_⟩
    show State.view _ = _
    simp only [State.view, h4, h5]
  alloc_none := by
    intro h n al _ hn hal hm
    exact allocate_none h.inv hn hal (Tlsf.alloc_eq_none.1 hm)
  alloc_addRegion := by
    intro h r n al _ hd hn hal hg hle
    have := allocate_addRegion h.inv (fun R hR => hd R.toBlk (List.mem_map.2 ⟨R, hR, rfl⟩))
      hn hal hg hle
    show (Tlsf.alloc _ n al).isSome
    cases hm : Tlsf.alloc (Tlsf.addRegion h r) n al with
    | some _ => rfl
    | none =>
      rw [Tlsf.alloc_eq_none, show (Tlsf.addRegion h r).st = Model.addRegion h.st r from rfl] at hm
      rw [hm] at this; cases this
  grow_fit := by
    intro h n al a h' hm
    have he := Tlsf.alloc_eq_some hm
    obtain ⟨hg, hsrc⟩ := Tlsf.alloc_some_eq hm
    have hf := allocGrow_fit (grow := h.growBytes) (src := fun _ => h.source.headD none) he
    apply Prod.ext
    · show (allocGrow _ _ _ _ _).1 = _; rw [hf]
    · apply Tlsf.ext'
      · show (allocGrow _ _ _ _ _).2 = _; rw [hf]
      · exact hg.symm
      · show (if Tlsf.asks h n al then _ else _) = _
        simp [Tlsf.asks, he, hsrc]
  grow_some := by
    intro h n al a h' hm
    unfold Tlsf.grow at hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨h1, rfl⟩ := hm
    exact allocGrow_some h.inv (Prod.ext h1 rfl)
  grow_none := by
    intro h n al h' hm
    unfold Tlsf.grow at hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨h1, rfl⟩ := hm
    obtain ⟨ha, hv⟩ := allocGrow_none h.inv (Prod.ext h1 rfl)
    exact ⟨Tlsf.alloc_eq_none.2 ha, hv⟩
  free_view := by
    intro h b hb
    obtain ⟨_, h2, h3⟩ := release_live h.inv hb
    show State.view _ = _
    simp only [State.view, Tlsf.free, h2, h3]
  wf_empty := empty_inv.view_wf
  wf_addRegion := fun h r _ _ _ _ => (addRegion_inv h.inv r).view_wf
  wf_alloc := by
    intro h n al a h' _ _ _ hm
    exact h'.inv.view_wf
  wf_grow := by
    intro h n al o h' _ hm
    unfold Tlsf.grow at hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    exact (allocGrow_inv h.inv _ _ _ _).view_wf
  wf_free := fun h b _ _ => (release_inv h.inv b.addr).view_wf
  slack_le := by
    intro n al hal
    have ha := adjust_ge n
    have ha3 : adjust n ≤ n + 16 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [adjust]
      · have := ha.2.2 h0; omega
    simp only [slack, need, hdr]
    split
    · omega
    · -- al > 8, so al ≥ 16
      have h16 : 16 ≤ al := by
        obtain ⟨k, rfl⟩ := hal
        rcases Nat.lt_or_ge k 4 with hk | hk
        · have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega); omega
        · have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
      omega

end Valloc.Model
