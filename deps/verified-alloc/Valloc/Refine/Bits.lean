/-!
# Bit arithmetic

The C computes with masks, shifts and `xor` what the model computes with
division and remainders. These lemmas connect the two.
-/

namespace Valloc.Refine

open Nat

/-- The complement of `g` in `n` bits, as the semantics computes `~g`. -/
theorem testBit_compl {n g : Nat} (hg : g < 2 ^ n) (i : Nat) :
    testBit (2 ^ n - 1 - g) i = (decide (i < n) && !testBit g i) := by
  rw [Nat.sub_sub, Nat.add_comm 1 g]
  exact testBit_two_pow_sub_succ hg i

/-- A header word: a size that is a multiple of 4, plus two flag bits. -/
theorem testBit_hdr {s f : Nat} (hs : s % 4 = 0) (hf : f < 4) (i : Nat) :
    testBit (s + f) i = if i < 2 then testBit f i else testBit s i := by
  have e : s + f = 2 ^ 2 * (s / 4) ||| f := by
    rw [← two_pow_add_eq_or_of_lt (by simpa using hf)]
    have := Nat.div_add_mod s 4
    simp only [Nat.reducePow]; omega
  have es : s = 2 ^ 2 * (s / 4) := by simp only [Nat.reducePow]; omega
  rw [e, testBit_or]
  split
  · rename_i hi
    have : testBit (2 ^ 2 * (s / 4)) i = false := by
      rw [testBit_two_pow_mul]; simp; omega
    rw [this, Bool.false_or]
  · rename_i hi
    have : testBit f i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hf
      (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ i by omega); simpa using this))
    rw [this, Bool.or_false, ← es]

theorem hdr_size {s f : Nat} (hs : s % 4 = 0) (hf : f < 4) (hlt : s < 2 ^ 64) :
    (s + f) &&& (2 ^ 64 - 1 - 3) = s := by
  apply eq_of_testBit_eq; intro i
  rw [testBit_and, testBit_hdr hs hf, testBit_compl (by omega)]
  split
  · rename_i hi
    have : testBit s i = false := by
      rw [testBit_eq_decide_div_mod_eq]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> omega
    rw [this]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [show testBit 3 0 = true by decide, show testBit 3 1 = true by decide]
  · rename_i hi
    by_cases h64 : i < 64
    · have : testBit 3 i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3 < 2 ^ 2 by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h64, this]
    · have : testBit s i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h64, this]

theorem hdr_and_low {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4) :
    (s + f) &&& g = f &&& g := by
  apply eq_of_testBit_eq; intro i
  rw [testBit_and, testBit_and, testBit_hdr hs hf]
  split
  · rfl
  · have : testBit g i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hg
      (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ i by omega); simpa using this))
    simp [this]

theorem hdr_or {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4) :
    (s + f) ||| g = s + (f ||| g) := by
  have hfg : f ||| g < 4 := or_lt_two_pow (n := 2) (by simpa using hf) (by simpa using hg)
  apply eq_of_testBit_eq; intro i
  rw [testBit_or, testBit_hdr hs hf, testBit_hdr hs hfg, testBit_or]
  split
  · rfl
  · have : testBit g i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hg
      (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ i by omega); simpa using this))
    simp [this]

theorem hdr_clear {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4) (hlt : s < 2 ^ 64) :
    (s + f) &&& (2 ^ 64 - 1 - g) = s + (f &&& (3 - g)) := by
  have h3 : f &&& (3 - g) < 4 := and_lt_two_pow f (n := 2) (by simp; omega)
  apply eq_of_testBit_eq; intro i
  rw [testBit_and, testBit_hdr hs hf, testBit_compl (by omega), testBit_hdr hs h3, testBit_and]
  split
  · rename_i hi
    have h64 : i < 64 := by omega
    have : testBit (3 - g) i = !testBit g i := by
      rw [show 3 - g = 2 ^ 2 - 1 - g by rfl, testBit_compl (by simpa using hg)]
      simp [hi]
    simp [h64, this]
  · rename_i hi
    by_cases h64 : i < 64
    · have : testBit g i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hg
        (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ i by omega); simpa using this))
      simp [h64, this]
    · have : testBit s i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h64, this]

/-- `set_size`: a new size keeps the flags. -/
theorem hdr_set_size {s s' f : Nat} (hs : s % 4 = 0) (hs' : s' % 4 = 0) (hf : f < 4) :
    s' ||| ((s + f) &&& 3) = s' + f := by
  rw [hdr_and_low hs hf (by omega), show f &&& 3 = f from
    and_two_pow_sub_one_of_lt_two_pow (n := 2) (by simpa using hf)]
  have := Nat.div_add_mod s' 4
  rw [show s' = 2 ^ 2 * (s' / 4) by simp only [Nat.reducePow]; omega,
    ← two_pow_add_eq_or_of_lt (by simpa using hf)]

/-- Rounding down to a multiple of `2^k`, as `x & ~(2^k - 1)` in 64 bits. -/
theorem and_compl_low {x k : Nat} (hx : x < 2 ^ 64) (hk : k ≤ 64) :
    x &&& (2 ^ 64 - 1 - (2 ^ k - 1)) = x / 2 ^ k * 2 ^ k := by
  have hk2 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  apply eq_of_testBit_eq; intro i
  rw [testBit_and, testBit_compl (show 2 ^ k - 1 < 2 ^ 64 by omega), testBit_two_pow_sub_one,
    testBit_mul_two_pow, testBit_div_two_pow]
  by_cases hi : i < k
  · simp [hi, show ¬ k ≤ i by omega]
  · simp only [hi, decide_false, Bool.not_false, Bool.and_true, show k ≤ i by omega,
      decide_true, Bool.true_and, show i - k + k = i by omega]
    by_cases h64 : i < 64
    · simp [h64]
    · have : testBit x i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h64, this]

/-- `x & (al - 1)` is `x % al` for a power of two. -/
theorem and_pow2_sub_one {x k : Nat} : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  and_two_pow_sub_one_eq_mod x k

/-- The top six bits of a size, `xor 32`, are its second-level index. -/
theorem xor_32 {q : Nat} (h1 : 32 ≤ q) (h2 : q < 64) : q ^^^ 32 = q - 32 := by
  apply eq_of_testBit_eq; intro i
  rw [testBit_xor, show (32 : Nat) = 2 ^ 5 by rfl, testBit_two_pow]
  have e : q = 2 ^ 5 + (q - 32) := by simp only [Nat.reducePow]; omega
  by_cases hi : i = 5
  · subst hi
    have : testBit (q - 32) 5 = false := testBit_lt_two_pow (by simp only [Nat.reducePow]; omega)
    rw [this, e, testBit_two_pow_add_eq, this]; simp
  · have : 5 ≠ i := fun h => hi h.symm
    simp only [this, decide_false, Bool.xor_false]
    by_cases hlt : i < 5
    · rw [e, testBit_two_pow_add_gt hlt]
      simp only [Nat.reducePow, Nat.add_sub_cancel_left]
    · have hq : testBit q i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le h2
        (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 6 ≤ i by omega)
            simpa using this))
      have hq' : testBit (q - 32) i = false := testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show q - 32 < 2 ^ 6 by simp only [Nat.reducePow]; omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hq, hq']

/-- `n ≠ 0 ∧ n & (n - 1) = 0` says `n` is a power of two. -/
theorem and_pred_eq_zero_iff {n : Nat} (hn : n ≠ 0) : n &&& (n - 1) = 0 ↔ ∃ k, n = 2 ^ k := by
  constructor
  · intro h
    refine ⟨Nat.log2 n, ?_⟩
    have hlo := Nat.log2_self_le hn
    -- if n had a bit below its top bit, n - 1 would keep the top bit
    apply Nat.le_antisymm _ hlo
    apply Nat.not_lt.1
    intro hgt
    have htop : testBit n (Nat.log2 n) = true := by
      rw [testBit_eq_decide_div_mod_eq]
      have h1 : n / 2 ^ Nat.log2 n = 1 := by
        apply Nat.le_antisymm
        · have := @Nat.lt_log2_self n
          rw [Nat.pow_succ] at this
          have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega : n < 2 * 2 ^ Nat.log2 n)
          omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      simp [h1]
    have htop' : testBit (n - 1) (Nat.log2 n) = true := by
      rw [testBit_eq_decide_div_mod_eq]
      have h1 : (n - 1) / 2 ^ Nat.log2 n = 1 := by
        apply Nat.le_antisymm
        · have := @Nat.lt_log2_self n
          rw [Nat.pow_succ] at this
          have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega : n - 1 < 2 * 2 ^ Nat.log2 n)
          omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      simp [h1]
    have := congrArg (testBit · (Nat.log2 n)) h
    simp [testBit_and, htop, htop'] at this
  · rintro ⟨k, rfl⟩
    rw [and_two_pow_sub_one_eq_mod, Nat.mod_self]

end Valloc.Refine
