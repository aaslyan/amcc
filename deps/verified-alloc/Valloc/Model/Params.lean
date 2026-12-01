/-!
# Parameters and the size-class mapping

The constants of `alloc.h` (docs/DESIGN.md §2) and TLSF's mapping from a
size to a class index `fl * 32 + sl`, as plain arithmetic. The C computes
the same values with shifts, `xor` and bit scans; `Valloc.Refine` proves
them equal.

The facts the good-fit proofs need are about `classLow c`, the smallest
size in class `c`:

* `classLow_insertClass_le`, `lt_classLow_insertClass_succ`: a size lies
  in the interval of its class;
* `classLow_mono`: classes are ordered by size;
* `le_classLow_searchClass`, `classLow_searchClass_le`: the class the search
  starts from holds only blocks of at least `t` bytes, and starts at most
  `t / 32` above `t`.
-/

namespace Valloc.Model

/-- Header bytes (`prev_phys` and `size`). -/
def hdr : Nat := 16
/-- Smallest block payload. -/
def blockMin : Nat := 16
/-- Number of size classes (`24 * 32`). -/
def classes : Nat := 768
/-- Largest region, and the size every block stays below. -/
def maxRegion : Nat := 2 ^ 30

/-- A request rounded to the granule (8) and the minimum block. -/
def adjust (n : Nat) : Nat := max 16 ((n + 7) / 8 * 8)

/-- The block size a request searches for: alignment above 8 needs room to
move the payload to an aligned address with a free block before it. -/
def need (n al : Nat) : Nat := if al ≤ 8 then adjust n else adjust n + al + 24

/-- The class a free block of `s` bytes is kept in. -/
def insertClass (s : Nat) : Nat :=
  if s < 128 then s / 4
  else (Nat.log2 s - 6) * 32 + (s / 2 ^ (Nat.log2 s - 5) - 32)

/-- A search for `t` bytes starts from the class of `t` rounded up to the
next class boundary. -/
def searchRound (t : Nat) : Nat :=
  if t < 128 then t else t + (2 ^ (Nat.log2 t - 5) - 1)

def searchClass (t : Nat) : Nat := insertClass (searchRound t)

/-- The smallest size in class `c`. -/
def classLow (c : Nat) : Nat :=
  if c < 32 then 4 * c else (32 + c % 32) * 2 ^ (c / 32 + 1)

/-- The region padding: bytes to the next multiple of 8. -/
def pad (a : Nat) : Nat := (8 - a % 8) % 8

/-! ## Facts about the mapping -/

theorem pow_split (a k : Nat) (h : k ≤ a) : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

/-- A size of at least 128 splits into its top six bits `q` and a scale `2^k`. -/
theorem big_split {s : Nat} (hs : 128 ≤ s) :
    7 ≤ Nat.log2 s ∧ 32 * 2 ^ (Nat.log2 s - 5) ≤ s ∧ s < 64 * 2 ^ (Nat.log2 s - 5) := by
  have hs0 : s ≠ 0 := by omega
  have h7 : 7 ≤ Nat.log2 s := (Nat.le_log2 hs0).2 (by simpa using hs)
  have hlo := Nat.log2_self_le hs0
  have hhi := @Nat.lt_log2_self s
  have e1 : 2 ^ Nat.log2 s = 32 * 2 ^ (Nat.log2 s - 5) := by
    rw [pow_split (Nat.log2 s) 5 (by omega)]
  have e2 : 2 ^ (Nat.log2 s + 1) = 64 * 2 ^ (Nat.log2 s - 5) := by
    rw [pow_split (Nat.log2 s + 1) 6 (by omega),
      show Nat.log2 s + 1 - 6 = Nat.log2 s - 5 by omega]
  exact ⟨h7, e1 ▸ hlo, e2 ▸ hhi⟩

theorem top_bits {s : Nat} (hs : 128 ≤ s) :
    32 ≤ s / 2 ^ (Nat.log2 s - 5) ∧ s / 2 ^ (Nat.log2 s - 5) < 64 := by
  obtain ⟨_, hlo, hhi⟩ := big_split hs
  have hp : 0 < 2 ^ (Nat.log2 s - 5) := Nat.pos_of_ne_zero (by simp)
  constructor
  · exact (Nat.le_div_iff_mul_le hp).2 hlo
  · exact (Nat.div_lt_iff_lt_mul hp).2 hhi

theorem insertClass_big {s : Nat} (hs : 128 ≤ s) :
    insertClass s = (Nat.log2 s - 6) * 32 + (s / 2 ^ (Nat.log2 s - 5) - 32) := by
  simp [insertClass, show ¬ s < 128 by omega]

theorem classLow_big {fl sl : Nat} (hfl : 1 ≤ fl) (hsl : sl < 32) :
    classLow (fl * 32 + sl) = (32 + sl) * 2 ^ (fl + 1) := by
  have h1 : ¬ fl * 32 + sl < 32 := by omega
  have h2 : (fl * 32 + sl) % 32 = sl := by omega
  have h3 : (fl * 32 + sl) / 32 = fl := by omega
  simp [classLow, h1, h2, h3]

theorem classLow_insertClass_le (s : Nat) : classLow (insertClass s) ≤ s := by
  by_cases hs : s < 128
  · simp [insertClass, hs, classLow, show s / 4 < 32 by omega]
    omega
  · have hs' : 128 ≤ s := by omega
    obtain ⟨h7, _, _⟩ := big_split hs'
    obtain ⟨q32, q64⟩ := top_bits hs'
    rw [insertClass_big hs', classLow_big (by omega) (by omega)]
    have e : 32 + (s / 2 ^ (Nat.log2 s - 5) - 32) = s / 2 ^ (Nat.log2 s - 5) := by omega
    rw [e, show Nat.log2 s - 6 + 1 = Nat.log2 s - 5 by omega]
    exact Nat.div_mul_le_self s _

theorem lt_classLow_insertClass_succ (s : Nat) : s < classLow (insertClass s + 1) := by
  by_cases hs : s < 128
  · simp only [insertClass, hs, if_true]
    by_cases h31 : s / 4 + 1 < 32
    · simp [classLow, h31]; omega
    · have : s / 4 + 1 = 1 * 32 + 0 := by omega
      rw [this, classLow_big (by omega) (by omega)]
      simp; omega
  · have hs' : 128 ≤ s := by omega
    obtain ⟨h7, _, hhi⟩ := big_split hs'
    obtain ⟨q32, q64⟩ := top_bits hs'
    rw [insertClass_big hs']
    have hp : 0 < 2 ^ (Nat.log2 s - 5) := Nat.pos_of_ne_zero (by simp)
    have hlt : s < (s / 2 ^ (Nat.log2 s - 5) + 1) * 2 ^ (Nat.log2 s - 5) := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.lt_div_mul_add (a := s) hp
      omega
    by_cases hq : s / 2 ^ (Nat.log2 s - 5) - 32 + 1 < 32
    · rw [show (Nat.log2 s - 6) * 32 + (s / 2 ^ (Nat.log2 s - 5) - 32) + 1
            = (Nat.log2 s - 6) * 32 + (s / 2 ^ (Nat.log2 s - 5) - 32 + 1) by omega,
          classLow_big (by omega) hq,
          show 32 + (s / 2 ^ (Nat.log2 s - 5) - 32 + 1) = s / 2 ^ (Nat.log2 s - 5) + 1 by omega,
          show Nat.log2 s - 6 + 1 = Nat.log2 s - 5 by omega]
      exact hlt
    · rw [show (Nat.log2 s - 6) * 32 + (s / 2 ^ (Nat.log2 s - 5) - 32) + 1
            = (Nat.log2 s - 5) * 32 + 0 by omega,
          classLow_big (by omega) (by omega), Nat.pow_succ]
      omega

theorem classLow_ge_128 {c : Nat} (hc : 32 ≤ c) : 128 ≤ classLow c := by
  have h1 : ¬ c < 32 := by omega
  simp only [classLow, h1, if_false]
  have : 2 ^ 2 ≤ 2 ^ (c / 32 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : 32 * 4 ≤ (32 + c % 32) * 2 ^ (c / 32 + 1) :=
    Nat.mul_le_mul (by omega) (by simpa using this)
  omega

theorem classLow_mono {c c' : Nat} (h : c ≤ c') : classLow c ≤ classLow c' := by
  by_cases hc' : c' < 32
  · simp [classLow, hc', show c < 32 by omega]; omega
  by_cases hc : c < 32
  · have := classLow_ge_128 (c := c') (by omega)
    have e : classLow c = 4 * c := by simp [classLow, hc]
    omega
  have hc1 : ¬ c < 32 := hc
  simp only [classLow, hc1, hc', if_false]
  by_cases hf : c / 32 = c' / 32
  · rw [hf]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hlt : c / 32 + 1 ≤ c' / 32 := by omega
    have e : 2 ^ (c / 32 + 1 + 1) ≤ 2 ^ (c' / 32 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (32 + c % 32) * 2 ^ (c / 32 + 1) ≤ 64 * 2 ^ (c / 32 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 64 * 2 ^ (c / 32 + 1) = 32 * 2 ^ (c / 32 + 1 + 1) := by
      rw [Nat.pow_succ]; omega
    have h3 : 32 * 2 ^ (c' / 32 + 1) ≤ (32 + c' % 32) * 2 ^ (c' / 32 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 32 * 2 ^ (c / 32 + 1 + 1) ≤ 32 * 2 ^ (c' / 32 + 1) := Nat.mul_le_mul_left _ e
    omega

/-- The mapping is monotone. -/
theorem insertClass_mono {s s' : Nat} (h : s ≤ s') : insertClass s ≤ insertClass s' := by
  apply Nat.not_lt.1
  intro hlt
  have h1 := classLow_mono (show insertClass s' + 1 ≤ insertClass s by omega)
  have h2 := lt_classLow_insertClass_succ s'
  have h3 := classLow_insertClass_le s
  omega

/-- A block in a class at or above `c` has at least `classLow c` bytes. -/
theorem classLow_le_of_le_insertClass {c s : Nat} (h : c ≤ insertClass s) : classLow c ≤ s :=
  Nat.le_trans (classLow_mono h) (classLow_insertClass_le s)

/-- A block in a class below `c` has fewer than `classLow c` bytes. -/
theorem lt_classLow_of_insertClass_lt {c s : Nat} (h : insertClass s < c) : s < classLow c :=
  Nat.lt_of_lt_of_le (lt_classLow_insertClass_succ s) (classLow_mono h)

theorem classLow_768 : classLow 768 = 2 ^ 30 := by decide

/-- A block below `2^30` has a class below 768. -/
theorem insertClass_lt_classes {s : Nat} (h : s < 2 ^ 30) : insertClass s < classes := by
  apply Nat.not_le.1
  intro hc
  unfold classes at hc
  have := classLow_le_of_le_insertClass hc
  rw [classLow_768] at this
  omega

/-- The search class starts at or above `t` (for `t` a multiple of 4). -/
theorem le_classLow_searchClass {t : Nat} (h4 : t % 4 = 0) : t ≤ classLow (searchClass t) := by
  unfold searchClass searchRound
  by_cases ht : t < 128
  · simp [ht, insertClass, classLow, show t / 4 < 32 by omega]
    omega
  · simp only [ht, if_false]
    have ht' : 128 ≤ t := by omega
    obtain ⟨h7, hlo, hhi⟩ := big_split ht'
    have hp : 0 < 2 ^ (Nat.log2 t - 5) := Nat.pos_of_ne_zero (by simp)
    -- r = t + 2^k - 1 lies in [t, 2t); its class starts at r rounded down
    -- to a multiple of 2^k or of 2^(k+1), either way at least t.
    generalize hk : Nat.log2 t - 5 = k at hlo hhi hp
    have hr128 : 128 ≤ t + (2 ^ k - 1) := by omega
    obtain ⟨h7r, hlor, hhir⟩ := big_split hr128
    obtain ⟨q32, q64⟩ := top_bits hr128
    rw [insertClass_big hr128, classLow_big (by omega) (by omega),
      show 32 + ((t + (2 ^ k - 1)) / 2 ^ (Nat.log2 (t + (2 ^ k - 1)) - 5) - 32)
        = (t + (2 ^ k - 1)) / 2 ^ (Nat.log2 (t + (2 ^ k - 1)) - 5) by omega,
      show Nat.log2 (t + (2 ^ k - 1)) - 6 + 1 = Nat.log2 (t + (2 ^ k - 1)) - 5 by omega]
    generalize hk' : Nat.log2 (t + (2 ^ k - 1)) - 5 = k' at hlor hhir q32 q64
    have hp' : 0 < 2 ^ k' := Nat.pos_of_ne_zero (by simp)
    -- k ≤ k': the scale of r is at least the scale of t.
    have hkk : k ≤ k' := by
      apply Nat.not_lt.1
      intro hlt
      have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
      have : 64 * 2 ^ k' ≤ 32 * 2 ^ k := by rw [Nat.pow_succ] at this; omega
      omega
    by_cases he : k' = k
    · subst he
      -- ⌊(t + 2^k - 1) / 2^k⌋ * 2^k ≥ t
      have := Nat.lt_div_mul_add (a := t + (2 ^ k' - 1)) hp'
      omega
    · -- k' > k means r crossed 2^(k + 6), and t ≤ that
      have hk1 : k + 1 ≤ k' := by omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) hk1
      have : 64 * 2 ^ k ≤ 32 * 2 ^ k' := by rw [Nat.pow_succ] at this; omega
      have : 32 * 2 ^ k' ≤ (t + (2 ^ k - 1)) / 2 ^ k' * 2 ^ k' :=
        Nat.mul_le_mul_right _ q32
      omega

/-- The search class starts at most `t / 32` above `t`. -/
theorem classLow_searchClass_le {t : Nat} (h4 : t % 4 = 0) :
    classLow (searchClass t) ≤ t + t / 32 := by
  have h1 := classLow_insertClass_le (searchRound t)
  unfold searchClass
  unfold searchRound at h1 ⊢
  by_cases ht : t < 128
  · simp [ht] at h1 ⊢; omega
  · simp only [ht, if_false] at h1 ⊢
    obtain ⟨_, hlo, _⟩ := big_split (s := t) (by omega)
    have : 2 ^ (Nat.log2 t - 5) ≤ t / 32 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega

end Valloc.Model
