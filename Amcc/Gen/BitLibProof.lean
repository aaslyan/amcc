import Amcc.Gen.BitLib
import Amcc.Gen.MemStep

/-!
# Call specifications of the bit-scan and mask library (card `csubset-shl`)

For any program `q` containing the `BitLib` functions, any call depth `d` and
any memory `m`:

* `ctz64_spec`: `amcc_ctz64(x)` returns `ctzN x.toNat`, memory unchanged.
* `fls64_spec`: `amcc_fls64(x)` returns `Bitset.supN x.toNat 64`, memory unchanged.
* `pow2_spec`: `amcc_pow2_64(k)` (`k < 64`) returns `2 ^ k.toNat`, memory unchanged.
* `maskHi_spec`: `amcc_mask_hi64(n)` (`n ≤ 64`) returns `maskHiN n.toNat`, memory unchanged.
-/

namespace Amcc.Gen.BitLib

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen.MemStep

/-! ## `amcc_ctz64` -/

private def bitFrame (x v : UInt64) (n : UInt32) : Env :=
  [("x", .u64 x), ("v", .u64 v), ("n", .u32 n)]

private theorem bitFrame_set_n (x v : UInt64) (n n' : UInt32) :
    (bitFrame x v n).set "n" (.u32 n') = bitFrame x v n' := rfl

private theorem bitFrame_set_v (x v v' : UInt64) (n : UInt32) :
    (bitFrame x v n).set "v" (.u64 v') = bitFrame x v' n := rfl

private theorem ctzStep_mr {q : Program} {c : Cl} {m : Mem} {Q : Env → Outcome → Prop} {as : List Stmt}
    {x v : UInt64} {n : UInt32} {k : Nat} (hk : k < 64)
    (hdiv : v.toNat % 2 ^ (k + k) ≠ 0) (hn : n.toNat + 2 * k ≤ 64)
    (hcont : ∀ (v' : UInt64) (n' : UInt32),
      v'.toNat % 2 ^ k ≠ 0 →
      n'.toNat + ctzLo v'.toNat k = n.toNat + ctzLo v.toNat (k + k) →
      n'.toNat + k ≤ 64 →
      MR q c as m (bitFrame x v' n') Q) :
    MR q c (ctzStep k (UInt64.ofNat (2 ^ k - 1)) true :: as) m (bitFrame x v n) Q := by
  have hk64 : k < UInt64.size := Nat.lt_trans hk (by decide)
  have hk32 : k < UInt32.size := Nat.lt_trans hk (by decide)
  have hk_pow : 2 ^ k - 1 < UInt64.size := by
    have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    change 2 ^ k - 1 < 2 ^ 64; omega
  have hmask : (UInt64.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 :=
    UInt64.toNat_ofNat_of_lt' hk_pow
  have hand : (v &&& UInt64.ofNat (2 ^ k - 1)).toNat = v.toNat % 2 ^ k := by
    rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hsplit := ctzLo_add v.toNat k k
  unfold ctzStep
  by_cases hmod : v.toNat % 2 ^ k = 0
  · have hcond : ((v &&& UInt64.ofNat (2 ^ k - 1)) == 0) = true := by
      simp only [beq_iff_eq]
      apply UInt64.toNat_inj.mp
      rw [hand, hmod]; rfl
    have hkl : UInt64.ofNat k < 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hk64]
      exact hk
    apply mr_cond (β := true)
    · apply me_bin (by decide) (by decide)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      · exact rfl
      · simp only [evalBin, hcond]
    simp only [if_true]
    apply mr_blk
    simp only [List.cons_append, List.nil_append]
    apply mr_svar (by rfl)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
    rw [bitFrame_set_n]
    apply mr_svar (by rfl)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ hkl)
    rw [bitFrame_set_v]
    have hn' : (n + UInt32.ofNat k).toNat = n.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hk32]
      exact Nat.mod_eq_of_lt (by omega)
    have hv' : (v >>> UInt64.ofNat k).toNat = v.toNat / 2 ^ k := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hk64,
          Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
    have hnz : (v.toNat / 2 ^ k) % 2 ^ k ≠ 0 := by
      intro hz
      apply hdiv
      rw [Nat.pow_add, BitLib.nat_mod_mul, hmod, hz]; omega
    apply hcont
    · rw [hv']; exact hnz
    · rw [hn', hv', hsplit, if_pos hmod]; omega
    · rw [hn']; omega
  · have hcond : ((v &&& UInt64.ofNat (2 ^ k - 1)) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      apply hmod
      have := congrArg UInt64.toNat h
      rw [hand] at this
      exact this
    apply mr_cond (β := false)
    · apply me_bin (by decide) (by decide)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      · exact rfl
      · simp only [evalBin, hcond]
    simp only [Bool.false_eq_true, if_false]
    apply mr_skip
    apply hcont
    · exact hmod
    · rw [hsplit, if_neg hmod]
    · omega

/-- **`amcc_ctz64` call specification**: returns the index of the lowest set bit (`64` when `0`),
memory unchanged. -/
theorem ctz64_spec {q : Program} {d : Nat} {m : Mem} {x : UInt64}
    (hlk : lookupFun q "amcc_ctz64" = .ok ctz64Def) :
    callAt q d m "amcc_ctz64" [.u64 x] = .ok (m, some (.u32 (UInt32.ofNat (ctzN x.toNat)))) := by
  refine mr_callR (fr := bitFrame x x 0) hlk rfl rfl ?_
  unfold ctz64Body
  by_cases hx0 : x = 0
  · subst hx0
    apply mr_cond (β := true)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin])
    simp only [if_true]
    apply mr_ret rfl
    simp [outV, ctzN_zero]
  · have hxeq : (x == 0) = false := by simp [hx0]
    apply mr_cond (β := false)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin, hxeq])
    simp only [Bool.false_eq_true, if_false]
    apply mr_skip
    have hxnz : x.toNat % 2 ^ (32 + 32) ≠ 0 := by
      rw [Nat.mod_eq_of_lt x.toNat_lt]
      intro h; exact hx0 (UInt64.toNat_inj.mp (by simpa using h))
    refine ctzStep_mr (k := 32) (by decide) hxnz (by decide) fun v1 n1 hv1 he1 hn1 => ?_
    refine ctzStep_mr (k := 16) (by decide) hv1 hn1 fun v2 n2 hv2 he2 hn2 => ?_
    refine ctzStep_mr (k := 8) (by decide) hv2 hn2 fun v3 n3 hv3 he3 hn3 => ?_
    refine ctzStep_mr (k := 4) (by decide) hv3 hn3 fun v4 n4 hv4 he4 hn4 => ?_
    refine ctzStep_mr (k := 2) (by decide) hv4 hn4 fun v5 n5 hv5 he5 hn5 => ?_
    change n1.toNat + ctzLo v1.toNat 32 = 0 + ctzLo x.toNat 64 at he1
    change n2.toNat + ctzLo v2.toNat 16 = n1.toNat + ctzLo v1.toNat 32 at he2
    change n3.toNat + ctzLo v3.toNat 8 = n2.toNat + ctzLo v2.toNat 16 at he3
    change n4.toNat + ctzLo v4.toNat 4 = n3.toNat + ctzLo v3.toNat 8 at he4
    change n5.toNat + ctzLo v5.toNat 2 = n4.toNat + ctzLo v4.toNat 4 at he5
    have hsum : n5.toNat + ctzLo v5.toNat 2 = ctzN x.toNat := by unfold ctzN; omega
    have hctz_le : ctzN x.toNat < UInt32.size := by
      have := ctzLo_le x.toNat 64; unfold ctzN; change ctzLo x.toNat 64 < 2 ^ 32; omega
    have hand1 : (v5 &&& 1).toNat = v5.toNat % 2 := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod v5.toNat 1
    unfold ctzStep
    by_cases hmod1 : v5.toNat % 2 = 0
    · have hcond : ((v5 &&& 1) == 0) = true := by
        simp only [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [hand1, hmod1]; rfl
      apply mr_cond (β := true)
      · apply me_bin (by decide) (by decide)
        · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
        · exact rfl
        · simp only [evalBin, hcond]
      simp only [if_true]
      apply mr_svar (by rfl)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      rw [bitFrame_set_n]
      apply mr_ret (ev_var rfl)
      have hctz2 : ctzLo v5.toNat 2 = 1 := by
        have h1 : (v5.toNat / 2) % 2 = 1 := by omega
        simp [ctzLo, Nat.testBit_zero, hmod1, h1]
      have hn' : n5 + 1 = UInt32.ofNat (ctzN x.toNat) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hctz_le]
        simp only [UInt32.toNat_one]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [outV, hn']
    · have hcond : ((v5 &&& 1) == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply hmod1
        have := congrArg UInt64.toNat h; rw [hand1] at this; exact this
      apply mr_cond (β := false)
      · apply me_bin (by decide) (by decide)
        · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
        · exact rfl
        · simp only [evalBin, hcond]
      simp only [Bool.false_eq_true, if_false]
      apply mr_skip
      apply mr_ret (ev_var rfl)
      have hctz2 : ctzLo v5.toNat 2 = 0 := by
        have h1 : v5.toNat % 2 = 1 := by omega
        simp [ctzLo, Nat.testBit_zero, h1]
      have hn' : n5 = UInt32.ofNat (ctzN x.toNat) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' hctz_le]; omega
      simp [outV, hn']

/-! ## `amcc_fls64` -/

/-- Splitting law for `Bitset.supN`: drives the 6 halving steps of `amcc_fls64`. -/
theorem supN_add (x a b : Nat) :
    Bitset.supN x (a + b) =
      if (x / 2 ^ a) % 2 ^ b = 0 then Bitset.supN x a else a + Bitset.supN (x / 2 ^ a) b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd]
    simp only [Bitset.supN]
    have htb : x.testBit (a + b) = (x / 2 ^ a).testBit b := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [htb]
    have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    have hdiv_mod : (x / 2 ^ a) % 2 ^ (b + 1) =
        (x / 2 ^ a) % 2 ^ b + 2 ^ b * (((x / 2 ^ a) / 2 ^ b) % 2) := by
      rw [hpow, BitLib.nat_mod_mul]
    by_cases hb : (x / 2 ^ a).testBit b = true
    · have hbit : ((x / 2 ^ a) / 2 ^ b) % 2 = 1 := by
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hb
      have hne : (x / 2 ^ a) % 2 ^ (b + 1) ≠ 0 := by
        rw [hdiv_mod, hbit]
        have : 0 < 2 ^ b := Nat.two_pow_pos b
        omega
      rw [if_pos hb, if_neg hne, if_pos hb]; omega
    · have hbit : ((x / 2 ^ a) / 2 ^ b) % 2 = 0 := by
        have : (((x / 2 ^ a) / 2 ^ b) % 2 != 0) = false := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hb
        have : ((x / 2 ^ a) / 2 ^ b) % 2 = 0 := by simpa using this
        exact this
      have heq : (x / 2 ^ a) % 2 ^ (b + 1) = (x / 2 ^ a) % 2 ^ b := by
        rw [hdiv_mod, hbit]; omega
      rw [if_neg hb, if_neg hb, heq, ih]

private theorem flsStep_mr {q : Program} {c : Cl} {m : Mem} {Q : Env → Outcome → Prop} {as : List Stmt}
    {x v : UInt64} {n : UInt32} {k : Nat} (hk : k < 64)
    (hv0 : v.toNat ≠ 0) (hvlt : v.toNat < 2 ^ (k + k)) (hn : n.toNat + 2 * k ≤ 64)
    (hcont : ∀ (v' : UInt64) (n' : UInt32),
      v'.toNat ≠ 0 →
      v'.toNat < 2 ^ k →
      n'.toNat + Bitset.supN v'.toNat k = n.toNat + Bitset.supN v.toNat (k + k) →
      n'.toNat + k ≤ 64 →
      MR q c as m (bitFrame x v' n') Q) :
    MR q c (flsStep k true :: as) m (bitFrame x v n) Q := by
  have hk64 : k < UInt64.size := Nat.lt_trans hk (by decide)
  have hk32 : k < UInt32.size := Nat.lt_trans hk (by decide)
  have hkl : UInt64.ofNat k < 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hk64]
    exact hk
  have hshr : (v >>> UInt64.ofNat k).toNat = v.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hk64,
        Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  have hqlt : v.toNat / 2 ^ k < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
    exact hvlt
  have hsplit := supN_add v.toNat k k
  rw [Nat.mod_eq_of_lt hqlt] at hsplit
  unfold flsStep
  by_cases hhi : v.toNat / 2 ^ k = 0
  · have hcond : ((v >>> UInt64.ofNat k) != 0) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UInt64.toNat_inj.mp; rw [hshr, hhi]; rfl
    apply mr_cond (β := false)
    · apply me_bin (by decide) (by decide)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ hkl)
      · exact rfl
      · simp only [evalBin, hcond]
    simp only [Bool.false_eq_true, if_false]
    apply mr_skip
    have hvlt' : v.toNat < 2 ^ k := by
      cases Nat.lt_or_ge v.toNat (2 ^ k) with
      | inl h => exact h
      | inr h =>
        have hpos : 0 < v.toNat / 2 ^ k := Nat.div_pos h (Nat.two_pow_pos k)
        omega
    apply hcont
    · exact hv0
    · exact hvlt'
    · rw [hsplit, if_pos hhi]
    · omega
  · have hcond : ((v >>> UInt64.ofNat k) != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hhi
      have := congrArg UInt64.toNat h; rw [hshr] at this; exact this
    apply mr_cond (β := true)
    · apply me_bin (by decide) (by decide)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ hkl)
      · exact rfl
      · simp only [evalBin, hcond]
    simp only [if_true]
    apply mr_blk
    simp only [List.cons_append, List.nil_append]
    apply mr_svar (by rfl)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
    rw [bitFrame_set_n]
    apply mr_svar (by rfl)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ hkl)
    rw [bitFrame_set_v]
    have hn' : (n + UInt32.ofNat k).toNat = n.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hk32]
      exact Nat.mod_eq_of_lt (by omega)
    apply hcont
    · rw [hshr]; exact hhi
    · rw [hshr]; exact hqlt
    · rw [hn', hshr, hsplit, if_neg hhi]; omega
    · rw [hn']; omega

/-- **`amcc_fls64` call specification**: returns one past the highest set bit
(`Bitset.supN x.toNat 64`, `0` when `x = 0`), memory unchanged. -/
theorem fls64_spec {q : Program} {d : Nat} {m : Mem} {x : UInt64}
    (hlk : lookupFun q "amcc_fls64" = .ok fls64Def) :
    callAt q d m "amcc_fls64" [.u64 x] = .ok (m, some (.u32 (UInt32.ofNat (Bitset.supN x.toNat 64)))) := by
  refine mr_callR (fr := bitFrame x x 0) hlk rfl rfl ?_
  unfold fls64Body
  by_cases hx0 : x = 0
  · subst hx0
    apply mr_cond (β := true)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin])
    simp only [if_true]
    apply mr_ret rfl
    have hsup0 : Bitset.supN 0 64 = 0 := by decide
    simp [outV, hsup0]
  · have hxeq : (x == 0) = false := by simp [hx0]
    apply mr_cond (β := false)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin, hxeq])
    simp only [Bool.false_eq_true, if_false]
    apply mr_skip
    have hxnz : x.toNat ≠ 0 := fun h => hx0 (UInt64.toNat_inj.mp (by simpa using h))
    refine flsStep_mr (k := 32) (by decide) hxnz x.toNat_lt (by decide) fun v1 n1 hv1 hlt1 he1 hn1 => ?_
    refine flsStep_mr (k := 16) (by decide) hv1 hlt1 hn1 fun v2 n2 hv2 hlt2 he2 hn2 => ?_
    refine flsStep_mr (k := 8) (by decide) hv2 hlt2 hn2 fun v3 n3 hv3 hlt3 he3 hn3 => ?_
    refine flsStep_mr (k := 4) (by decide) hv3 hlt3 hn3 fun v4 n4 hv4 hlt4 he4 hn4 => ?_
    refine flsStep_mr (k := 2) (by decide) hv4 hlt4 hn4 fun v5 n5 hv5 hlt5 he5 hn5 => ?_
    change n1.toNat + Bitset.supN v1.toNat 32 = 0 + Bitset.supN x.toNat 64 at he1
    change n2.toNat + Bitset.supN v2.toNat 16 = n1.toNat + Bitset.supN v1.toNat 32 at he2
    change n3.toNat + Bitset.supN v3.toNat 8 = n2.toNat + Bitset.supN v2.toNat 16 at he3
    change n4.toNat + Bitset.supN v4.toNat 4 = n3.toNat + Bitset.supN v3.toNat 8 at he4
    change n5.toNat + Bitset.supN v5.toNat 2 = n4.toNat + Bitset.supN v4.toNat 4 at he5
    have hsum : n5.toNat + Bitset.supN v5.toNat 2 = Bitset.supN x.toNat 64 := by omega
    have hshr1 : (v5 >>> 1).toNat = v5.toNat / 2 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h1lt : (1 : UInt64) < 64 := by decide
    unfold flsStep
    by_cases hhi1 : v5.toNat / 2 = 0
    · have hv5_eq : v5.toNat = 1 := by omega
      have hcond : ((v5 >>> 1) != 0) = false := by
        simp only [bne_eq_false_iff_eq]; apply UInt64.toNat_inj.mp; rw [hshr1, hhi1]; rfl
      apply mr_cond (β := false)
      · apply me_bin (by decide) (by decide)
        · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ h1lt)
        · exact rfl
        · simp only [evalBin, hcond]
      simp only [Bool.false_eq_true, if_false]
      apply mr_skip
      apply mr_ret
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      have hsup2 : Bitset.supN v5.toNat 2 = 1 := by rw [hv5_eq]; decide
      have hsuplt : Bitset.supN x.toNat 64 < UInt32.size := by change Bitset.supN x.toNat 64 < 2 ^ 32; omega
      have hn' : n5 + 1 = UInt32.ofNat (Bitset.supN x.toNat 64) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hsuplt]
        simp only [UInt32.toNat_one]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [outV, hn']
    · have hv5_hi : v5.toNat = 2 ∨ v5.toNat = 3 := by omega
      have hcond : ((v5 >>> 1) != 0) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; apply hhi1
        have := congrArg UInt64.toNat h; rw [hshr1] at this; exact this
      apply mr_cond (β := true)
      · apply me_bin (by decide) (by decide)
        · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (bin_shr_u64 _ _ h1lt)
        · exact rfl
        · simp only [evalBin, hcond]
      simp only [if_true]
      apply mr_svar (by rfl)
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      rw [bitFrame_set_n]
      apply mr_ret
      · apply me_bin (by decide) (by decide) (ev_var rfl) rfl rfl
      have hsup2 : Bitset.supN v5.toNat 2 = 2 := by rcases hv5_hi with h | h <;> rw [h] <;> decide
      have hsuplt : Bitset.supN x.toNat 64 < UInt32.size := by change Bitset.supN x.toNat 64 < 2 ^ 32; omega
      have hn' : (n5 + 1) + 1 = UInt32.ofNat (Bitset.supN x.toNat 64) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hsuplt]
        simp only [UInt32.toNat_one]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp [outV, hn']

/-! ## `amcc_pow2_64` and `amcc_mask_hi64` -/

/-- **`amcc_pow2_64` call specification**: for `k < 64`, returns `2 ^ k.toNat`, memory unchanged. -/
theorem pow2_spec {q : Program} {d : Nat} {m : Mem} {k : UInt32}
    (hlk : lookupFun q "amcc_pow2_64" = .ok pow2Def) (hk : k.toNat < 64) :
    callAt q d m "amcc_pow2_64" [.u32 k] = .ok (m, some (.u64 (UInt64.ofNat (2 ^ k.toNat)))) := by
  refine mr_callR (fr := [("k", .u32 k)]) hlk rfl rfl ?_
  unfold pow2Body
  have hk64 : k.toUInt64 < 64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]; exact hk
  apply mr_ret
  · apply me_bin (by decide) (by decide) rfl
    · apply me_cast (ev_var rfl) rfl
    · rw [evalBin, evalShl_toNat_u64 hk64]
  · simp only [outV, Option.some.injEq, Value.u64.injEq]
    rw [UInt32.toNat_toUInt64, UInt64.toNat_one, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]

/-- **`amcc_mask_hi64` call specification**: for `n ≤ 64`, returns `maskHiN n.toNat`
(`2^64 - 2^(64 - n)`), memory unchanged. -/
theorem maskHi_spec {q : Program} {d : Nat} {m : Mem} {n : UInt32}
    (hlk : lookupFun q "amcc_mask_hi64" = .ok maskHiDef) (hn : n.toNat ≤ 64) :
    callAt q d m "amcc_mask_hi64" [.u32 n] = .ok (m, some (.u64 (UInt64.ofNat (maskHiN n.toNat)))) := by
  refine mr_callR (fr := [("n", .u32 n)]) hlk rfl rfl ?_
  unfold maskHiBody
  by_cases hn0 : n = 0
  · subst hn0
    apply mr_cond (β := true)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin])
    simp only [if_true]
    apply mr_ret rfl
    simp [outV, maskHiN]
  · have hneq : (n == 0) = false := by simp [hn0]
    have hn_pos : 0 < n.toNat :=
      match Nat.eq_zero_or_pos n.toNat with
      | .inl h0 => absurd (UInt32.toNat_inj.mp (by simpa using h0)) hn0
      | .inr hp => hp
    apply mr_cond (β := false)
    · apply me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin, hneq])
    simp only [Bool.false_eq_true, if_false]
    apply mr_skip
    have hsub : (64 - n).toNat = 64 - n.toNat := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · exact UInt32.le_iff_toNat_le.mpr hn
    have hs64 : (64 - n).toUInt64 < 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, hsub]
      change 64 - n.toNat < 64; omega
    apply mr_ret
    · apply me_bin (by decide) (by decide) rfl
      · apply me_cast
        · apply me_bin (by decide) (by decide) rfl (ev_var rfl) rfl
        · rfl
      · rw [evalBin, evalShl_toNat_u64 hs64]
    · simp only [outV, Option.some.injEq, Value.u64.injEq]
      rw [UInt32.toNat_toUInt64, hsub]
      have hcalc : ((0xFFFFFFFFFFFFFFFF : UInt64).toNat * 2 ^ (64 - n.toNat)) % 2 ^ 64 =
          maskHiN n.toNat := by
        change ((2 ^ 64 - 1) * 2 ^ (64 - n.toNat)) % 2 ^ 64 = 2 ^ 64 - 2 ^ (64 - n.toNat)
        have hpow_pos : 1 ≤ 2 ^ (64 - n.toNat) := Nat.two_pow_pos _
        have hpow_le : 2 ^ (64 - n.toNat) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        have hdecomp : (2 ^ 64 - 1) * 2 ^ (64 - n.toNat) =
            (2 ^ (64 - n.toNat) - 1) * 2 ^ 64 + (2 ^ 64 - 2 ^ (64 - n.toNat)) := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ 64)]
          have h1 : 2 ^ (64 - n.toNat) ≤ 2 ^ (64 - n.toNat) * 2 ^ 64 :=
            Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 64)
          have h2 : 2 ^ 64 ≤ 2 ^ (64 - n.toNat) * 2 ^ 64 :=
            Nat.le_mul_of_pos_left _ hpow_pos
          omega
        rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hcalc]

end Amcc.Gen.BitLib
