import Valloc.Model.Heap

/-!
# Arithmetic facts about requests

Powers of two, `adjust`, `need` and the alignment `gap`.
-/

namespace Valloc.Model

theorem pow2_spec {al : Nat} (h : pow2 al = true) : ∃ k, k ≤ 30 ∧ al = 2 ^ k := by
  simp only [pow2, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, by omega, e⟩

theorem pow2_of_isPow2 {al : Nat} (h : IsPow2 al) (hle : al ≤ 2 ^ 30) : pow2 al = true := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≤ 30 := by
    apply Nat.not_lt.1
    intro hk
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  simp only [pow2, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨k, by omega, rfl⟩

theorem isPow2_of_pow2 {al : Nat} (h : pow2 al = true) : IsPow2 al := by
  obtain ⟨k, _, e⟩ := pow2_spec h
  exact ⟨k, e⟩

theorem pow2_pos {al : Nat} (h : pow2 al = true) : 0 < al := by
  obtain ⟨k, _, rfl⟩ := pow2_spec h
  exact Nat.pos_of_ne_zero (by simp)

/-- A power of two at most 8 divides 8. -/
theorem dvd_eight {al : Nat} (h : pow2 al = true) (h8 : al ≤ 8) : al ∣ 8 := by
  obtain ⟨k, _, rfl⟩ := pow2_spec h
  have hk : k ≤ 3 := by
    apply Nat.not_lt.1
    intro hk
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  exact ⟨2 ^ (3 - k), by rw [← Nat.pow_add, show k + (3 - k) = 3 by omega]⟩

/-- A power of two above 8 is a multiple of 16. -/
theorem sixteen_dvd {al : Nat} (h : pow2 al = true) (h8 : 8 < al) : 16 ∣ al := by
  obtain ⟨k, _, rfl⟩ := pow2_spec h
  have hk : 4 ≤ k := by
    apply Nat.not_lt.1
    intro hk
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨2 ^ (k - 4), by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (k - 4) = k by omega]⟩

theorem adjust_mod (n : Nat) : adjust n % 8 = 0 := by
  simp only [adjust, Nat.max_def]; split <;> omega

theorem adjust_ge (n : Nat) :
    16 ≤ adjust n ∧ n ≤ adjust n ∧ (0 < n → adjust n ≤ n + 15) := by
  simp only [adjust]
  rcases Nat.le_total 16 ((n + 7) / 8 * 8) with h | h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

theorem need_ge (n al : Nat) : adjust n ≤ need n al := by
  unfold need
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

theorem need_mod4 {n al : Nat} (h : pow2 al = true) : need n al % 4 = 0 := by
  simp only [need]
  have := adjust_mod n
  split
  · omega
  · obtain ⟨j, hj⟩ := sixteen_dvd h (by omega)
    omega

/-- The aligned payload: `gap` moves the payload to a multiple of `al`. -/
theorem gap_aligned {addr al : Nat} (hal : 0 < al) : (addr + gap addr al + hdr) % al = 0 := by
  simp only [gap, hdr]
  have key : ∀ A, (A + (al - A % al) % al) % al = 0 := by
    intro A
    by_cases hz : A % al = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, hz]
    · have hlt : A % al < al := Nat.mod_lt _ hal
      rw [Nat.mod_eq_of_lt (show al - A % al < al by omega)]
      have := Nat.mod_add_div A al
      have e : A + (al - A % al) = al * (A / al + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.mul_mod_right]
  have := key (addr + 16 + 32)
  rw [show addr + (32 + (al - (addr + 16 + 32) % al) % al) + 16
      = addr + 16 + 32 + (al - (addr + 16 + 32) % al) % al by omega]
  exact this

/-- The gap is a multiple of 8 between 32 and `al + 24`. -/
theorem gap_bounds {addr al : Nat} (h : pow2 al = true) (h8 : 8 < al) (ha : addr % 8 = 0) :
    32 ≤ gap addr al ∧ gap addr al ≤ al + 24 ∧ gap addr al % 8 = 0 := by
  obtain ⟨j, hj⟩ := sixteen_dvd h h8
  have hal : 0 < al := by omega
  simp only [gap, hdr]
  have h8d : 8 ∣ al := ⟨2 * j, by omega⟩
  have hz8 : (addr + 16 + 32) % al % 8 = 0 := by
    rw [Nat.mod_mod_of_dvd _ h8d]; omega
  have hlt : (addr + 16 + 32) % al < al := Nat.mod_lt _ hal
  by_cases hz : (addr + 16 + 32) % al = 0
  · rw [hz, Nat.sub_zero, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (show al - (addr + 16 + 32) % al < al by omega)]
    omega

end Valloc.Model
