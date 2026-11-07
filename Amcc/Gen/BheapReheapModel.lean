import Amcc.Gen.BheapModel

/-!
# `Bheap`: re-sifting one changed key, as lists (card `bheap-rest`)

`reheap_heap`: a heap under the old keys `k₀`, one position `old` whose key
changed (`k` agrees with `k₀` at every other position): `Upheap` from
`old`, and `Downheap` if it did not move, makes a heap under `k` of the
same elements. At `old = 0` the `Upheap` returns at once: `ReheapFirst`.
-/

namespace Amcc.Gen.BheapModel

open scoped List

variable {α : Type} (k : α → Nat)

/-- **`Reheap`** of position `old` after its key changed. -/
theorem reheap_heap {k₀ : α → Nat} {H : List α} (hh : Heap k₀ H) {old : Nat} (hold : old < H.length)
    (hk : ∀ i (h : i < H.length), i ≠ old → k H[i] = k₀ H[i]) :
    let x := H[old]
    let r := up k x H old
    let F := if r.2 = old then (down k x H old).1.set (down k x H old).2 x else r.1.set r.2 x
    Heap k F ∧ F ~ H ∧ F.length = H.length := by
  intro x r F
  have hget : ∀ c (hc : c < H.length), H[c]? = some H[c] := fun c hc => List.getElem?_eq_getElem hc
  have haway : ∀ c, 0 < c → c ≠ old → (c - 1) / 2 ≠ old → Ord2 k H ((c - 1) / 2) c := by
    intro c hc hco hpo a b ha hb
    have hcl : c < H.length := (List.getElem?_eq_some_iff.mp hb).1
    have hpl : (c - 1) / 2 < H.length := by omega
    rw [hget c hcl] at hb; rw [hget _ hpl] at ha; cases ha; cases hb
    rw [hk c hcl hco, hk _ hpl hpo]
    exact hh c hc _ _ (hget _ hpl) (hget c hcl)
  have hgp : 0 < old → ∀ c, 0 < c → (c - 1) / 2 = old → Ord2 k H ((old - 1) / 2) c := by
    intro h0 c hc hpc a b ha hb
    have hcl : c < H.length := (List.getElem?_eq_some_iff.mp hb).1
    have hpl : (old - 1) / 2 < H.length := by omega
    rw [hget c hcl] at hb; rw [hget _ hpl] at ha; cases ha; cases hb
    rw [hk c hcl (by omega), hk _ hpl (by omega)]
    have h1 := hh old h0 _ _ (hget _ hpl) (hget old hold)
    have h2 := hh c hc _ _ (by rw [hpc]; exact hget old hold) (hget c hcl)
    omega
  have hperm : H.set old x ~ H := by rw [List.set_getElem_self]
  by_cases hmv : 0 < old ∧ ∃ y, H[(old - 1) / 2]? = some y ∧ k x < k y
  · -- `Upheap` moves it
    obtain ⟨h0, y, hy, hlt⟩ := hmv
    have hu : UpInv k H old x := by
      refine ⟨hold, haway, ?_, hgp⟩
      intro c hc hpc b hb
      have := hgp h0 c hc hpc y b hy hb
      omega
    obtain ⟨h1, h2, h3, h4⟩ := up_spec k x old H hu
    have hr2 : r.2 ≠ old := by
      show (up k x H old).2 ≠ old
      obtain ⟨i, rfl⟩ : ∃ i, old = i + 1 := ⟨old - 1, by omega⟩
      rw [up_succ]
      rw [show (i + 1 - 1) / 2 = i / 2 by omega] at hy
      rw [hy]; simp only [if_pos hlt]
      have := up_le k (x := x) (i := i / 2) (A := H.set (i + 1) y)
      omega
    simp only [F, if_neg hr2]
    exact ⟨h1, h2.trans hperm, by rw [List.length_set, h3]⟩
  · -- it stays: `Downheap`
    have hr : r.2 = old := by
      show (up k x H old).2 = old
      cases old with
      | zero => rw [up_zero]
      | succ i =>
        rw [up_succ]
        cases hy : H[i / 2]? with
        | none => rfl
        | some y =>
          simp only
          rw [if_neg (fun hlt => hmv ⟨by omega, y, by rw [show (i + 1 - 1) / 2 = i / 2 by omega]; exact hy, hlt⟩)]
    have hd : DownInv k H old x := by
      refine ⟨hold, haway, ?_, hgp⟩
      intro h0 a ha
      exact Nat.le_of_not_lt (fun hlt => hmv ⟨h0, a, ha, hlt⟩)
    obtain ⟨h1, h2, h3, h4⟩ := down_spec k x _ old H rfl hd
    simp only [F, if_pos hr]
    exact ⟨h1, h2.trans hperm, by rw [List.length_set, h3]⟩

end Amcc.Gen.BheapModel
