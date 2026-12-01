import Valloc.Refine.Hdr

/-!
# `tlsf_search` finds the model's class

The two-level bitmap search computes `State.search`: the first non-empty
class at or above `ci`.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_search : P.find "tlsf_search" = some fSearch := by rfl

/-- The first class at or above `ci` whose list is non-empty. -/
def findClass (L : Nat → List Nat) (ci : Nat) : Option Nat :=
  (List.range' ci (classes - ci)).find? fun i => !(L i).isEmpty

/-! ## Bits -/

theorem ctz_spec : ∀ x, x ≠ 0 → Nat.testBit x (ctz x) = true ∧ ∀ j < ctz x, Nat.testBit x j = false := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro hx
    rw [ctz]
    simp only [hx, dite_false]
    by_cases h2 : x % 2 = 1
    · simp only [h2, if_true]
      exact ⟨by simp [Nat.testBit_zero, h2], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp only [h2, if_false]
      have hx2 : x / 2 ≠ 0 := by omega
      obtain ⟨h1, h3⟩ := ih (x / 2) (by omega) hx2
      refine ⟨by rw [Nat.testBit_succ]; exact h1, fun j hj => ?_⟩
      cases j with
      | zero => simp [Nat.testBit_zero]; omega
      | succ j => rw [Nat.testBit_succ]; exact h3 j (by omega)

/-- The 32-bit mask `~0 << k`. -/
theorem testBit_shl_mask {k : Nat} (hk : k ≤ 32) (i : Nat) :
    Nat.testBit (((4294967295 - 0) <<< k) % 4294967296) i = (decide (k ≤ i) && decide (i < 32)) := by
  rw [show (4294967296 : Nat) = 2 ^ 32 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show (4294967295 - 0 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < 32 <;> by_cases h2 : k ≤ i <;> simp [h1, h2] <;> omega

theorem testBit_and_mask {m k : Nat} (hk : k ≤ 32) (i : Nat) :
    Nat.testBit (m &&& ((4294967295 - 0) <<< k) % 4294967296) i =
      (decide (k ≤ i) && decide (i < 32) && Nat.testBit m i) := by
  rw [Nat.testBit_and, testBit_shl_mask hk, Bool.and_comm]

theorem ne_zero_of_testBit {x i : Nat} (h : Nat.testBit x i = true) : x ≠ 0 := by
  rintro rfl; simp at h

/-! ## The search over classes -/

theorem find_range_some {p : Nat → Bool} : ∀ {a k c : Nat}, a ≤ c → c < a + k → p c = true →
    (∀ j, a ≤ j → j < c → p j = false) → (List.range' a k).find? p = some c
  | a, 0, c, h1, h2, _, _ => by omega
  | a, k + 1, c, h1, h2, hc, hb => by
    rw [List.range'_succ, List.find?_cons]
    by_cases hac : a = c
    · subst hac; simp [hc]
    · rw [hb a (Nat.le_refl a) (by omega)]
      exact find_range_some (by omega) (by omega) hc (fun j h1 h2 => hb j (by omega) h2)

theorem find_range_none {p : Nat → Bool} : ∀ {a k : Nat}, (∀ j, a ≤ j → j < a + k → p j = false) →
    (List.range' a k).find? p = none
  | a, 0, _ => rfl
  | a, k + 1, hb => by
    rw [List.range'_succ, List.find?_cons, hb a (Nat.le_refl a) (by omega)]
    exact find_range_none (fun j h1 h2 => hb j (by omega) (by omega))

theorem search_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {L : Nat → List Nat}
    {ci : Nat} (hctl : CtlOk st hid loc L) (hci : ci < classes) :
    callStmt P X (n + 3) "tlsf_search" [.obj hid, .int .w32 ci] st =
      .ok (.int .w32 ((findClass L ci).getD 768), st) := by
  have hfl : ci / 32 < 24 := by simp only [classes] at hci; omega
  obtain ⟨m, hm1, hm2, hm3⟩ := hctl.slbm (ci / 32) hfl
  obtain ⟨f, hf1, hf2, hf3⟩ := hctl.flbm
  have hk32 : ci % 32 ≤ 32 := by omega
  by_cases hM : m &&& (4294967295 - 0) <<< (ci % 32) % 4294967296 = 0
  · -- nothing at or above ci in its word
    have hlow : ∀ j, ci ≤ j → j / 32 = ci / 32 → (L j).isEmpty = true := by
      intro j hj1 hj2
      have h := congrArg (Nat.testBit · (j % 32)) hM
      simp only [testBit_and_mask hk32, Nat.zero_testBit] at h
      have hj32 : j % 32 < 32 := Nat.mod_lt _ (by omega)
      simp only [show ci % 32 ≤ j % 32 by omega, hj32, decide_true, Bool.true_and] at h
      rw [hm3 _ hj32, show ci / 32 * 32 + j % 32 = j by omega] at h
      simpa using h
    have hk33 : ci / 32 + 1 ≤ 32 := by omega
    -- words whose first-level bit is clear are empty
    have hword : ∀ j, j < classes → Nat.testBit f (j / 32) = false → (L j).isEmpty = true := by
      intro j hj h
      simp only [classes] at hj
      rw [hf3 _ (by omega)] at h
      by_cases h24 : j / 32 < 24
      · simp only [h24, decide_true, Bool.true_and, List.any_eq_false, List.mem_range] at h
        have := h (j % 32) (Nat.mod_lt _ (by omega))
        rw [show j / 32 * 32 + j % 32 = j by omega] at this
        simpa using this
      · exfalso; omega
    by_cases hF : f &&& (4294967295 - 0) <<< (ci / 32 + 1) % 4294967296 = 0
    · -- no non-empty class at all above
      have hnone : findClass L ci = none := by
        apply find_range_none
        intro j hj1 hj2
        simp only [classes] at hj2
        by_cases hjw : j / 32 = ci / 32
        · simpa using hlow j hj1 hjw
        · have h := congrArg (Nat.testBit · (j / 32)) hF
          simp only [testBit_and_mask hk33, Nat.zero_testBit] at h
          simp only [show ci / 32 + 1 ≤ j / 32 by omega, show j / 32 < 32 by omega, decide_true,
            Bool.true_and] at h
          simpa using hword j (by simp only [classes]; omega) h
      rw [hnone, Option.getD_none]
      apply callStmt_ok_res find_search rfl _ rfl
      all_goals (try simp only [fSearch])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    · -- the first word above with a non-empty class
      obtain ⟨hg1, hg2⟩ := ctz_spec _ hF
      generalize hg : ctz (f &&& (4294967295 - 0) <<< (ci / 32 + 1) % 4294967296) = g at hg1 hg2
      rw [testBit_and_mask hk33] at hg1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
      obtain ⟨⟨hg3, hg4⟩, hg5⟩ := hg1
      have hg5' := hg5
      rw [hf3 _ hg4] at hg5'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hg5'
      obtain ⟨hg24, jj, hjj, hjjL⟩ := hg5'
      obtain ⟨m', hm'1, hm'2, hm'3⟩ := hctl.slbm g hg24
      have hm'0 : m' ≠ 0 := ne_zero_of_testBit (by rw [hm'3 _ hjj]; exact hjjL)
      obtain ⟨hk1, hk2⟩ := ctz_spec _ hm'0
      have hk4 : ctz m' < 32 := Nat.lt_of_not_le fun h => by
        have := hk2 jj (by omega)
        rw [hm'3 _ hjj] at this; rw [hjjL] at this; cases this
      have hfind : findClass L ci = some (g * 32 + ctz m') := by
        apply find_range_some (by omega) (by simp only [classes] at hci ⊢; omega)
        · rw [hm'3 _ hk4] at hk1; exact hk1
        · intro j hj1 hj2
          by_cases hjw : j / 32 = ci / 32
          · simpa using hlow j hj1 hjw
          · by_cases hjg : j / 32 < g
            · have h := hg2 (j / 32) hjg
              simp only [testBit_and_mask hk33, show ci / 32 + 1 ≤ j / 32 by omega,
                show j / 32 < 32 by omega, decide_true, Bool.true_and] at h
              simpa using hword j (by simp only [classes]; omega) h
            · have h := hk2 (j % 32) (by omega)
              rw [hm'3 _ (Nat.mod_lt _ (by omega)), show g * 32 + j % 32 = j by omega] at h
              simpa using h
      rw [hfind, Option.getD_some]
      subst hg
      apply callStmt_ok_res find_search rfl _ rfl
      all_goals (try simp only [fSearch])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
  · -- a non-empty class in the same second-level word
    obtain ⟨hk1, hk2⟩ := ctz_spec _ hM
    rw [testBit_and_mask hk32] at hk1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1
    obtain ⟨⟨hk3, hk4⟩, hk5⟩ := hk1
    have hfind : findClass L ci = some (ci / 32 * 32 + ctz (m &&& (4294967295 - 0) <<< (ci % 32) % 4294967296)) := by
      apply find_range_some (by omega) (by simp only [classes] at hci ⊢; omega)
      · rw [hm3 _ hk4] at hk5; exact hk5
      · intro j hj1 hj2
        have h := hk2 (j - ci / 32 * 32) (by omega)
        rw [testBit_and_mask hk32] at h
        have hj32 : j - ci / 32 * 32 < 32 := by omega
        simp only [show ci % 32 ≤ j - ci / 32 * 32 by omega, hj32, decide_true, Bool.true_and] at h
        rw [hm3 _ hj32, show ci / 32 * 32 + (j - ci / 32 * 32) = j by omega] at h
        simpa using h
    rw [hfind, Option.getD_some]
    apply callStmt_ok_res find_search rfl _ rfl
    all_goals (try simp only [fSearch])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside

end Valloc.Refine
