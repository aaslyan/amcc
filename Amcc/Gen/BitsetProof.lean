import Amcc.Gen.Bitset
import Amcc.Gen.BitfldProof

/-!
# `Bitset` over one word, and `Pmask`: the call specifications (card `tier5-triage`)

A single-word bit set (`Amcc/Gen/Bitset.lean`) is an integer field holding a
word `s < 2^W`. On it, bit `i` is `s.testBit (i % W)` (`getN`), and the
functions mean:

* `setN s i`, `clrN s i`: bit `i % W` set or cleared, the others kept;
* `putN s i v`: bit `i % W` made `v`; `orvN s i v`: `v` or-ed into it;
* `cnt s W`: the number of bits set (`Sum1s`); `supN s W`: one past the
  highest bit set, `0` for none (`Sup`).

The laws (`getN_setN`, `getN_clrN`, `getN_putN`, `getN_orvN`, `cnt_le`,
`supN_above`, `supN_top`) say what each means bit by bit; the call
specifications say the emitted C computes it (`ofN t n`, `Bitfld`'s scalar
of type `t` for `n`). A presence mask member's `PresentQ` and `SetPresent`
are `getN` and `setN` at its bit (`Pmask.presentQ_spec`, `setPresent_spec`).
-/

namespace Amcc.Gen.Bitset

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Bitfld (ofN fbits band_ofN bor_ofN mul_ofN cast_ofN ev_litOf ev_castB)

variable (b : Bs)

/-- What the checker guarantees: an unsigned word. Decided per field. -/
def Bs.Valid : Prop := b.t ≠ .bool

instance : Decidable b.Valid := by unfold Bs.Valid; infer_instance

/-! ## The model, on numbers -/

/-- Bit `i` of the word: bit `i % W`. -/
def getN (s i : Nat) : Bool := s.testBit (i % b.w)
/-- Bit `i % W` set. -/
def setN (s i : Nat) : Nat := s ||| 2 ^ (i % b.w)
/-- Bit `i % W` cleared. -/
def clrN (s i : Nat) : Nat := s &&& ((2 ^ b.w - 1) ^^^ 2 ^ (i % b.w))
/-- Bit `i % W` made `v`. -/
def putN (s i : Nat) (v : Bool) : Nat := clrN b s i ||| v.toNat * 2 ^ (i % b.w)
/-- `v` or-ed into bit `i % W`. -/
def orvN (s i : Nat) (v : Bool) : Nat := s ||| v.toNat * 2 ^ (i % b.w)

/-- The number of bits set below `k`. -/
def cnt (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt s k + (s.testBit k).toNat

/-- One past the highest bit set below `k`; `0` when there is none. -/
def supN (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if s.testBit k then k + 1 else supN s k

/-! ## The laws -/

theorem testBit_two_pow' (a j : Nat) : (2 ^ a).testBit j = decide (a = j) := by
  rw [Nat.testBit_two_pow]

theorem testBit_toNat_mul (v : Bool) (a j : Nat) : (v.toNat * 2 ^ a).testBit j = (v && decide (a = j)) := by
  cases v
  · simp
  · simp [testBit_two_pow']

/-- **Set**: bit `j` is set exactly when it was, or it is bit `i`. -/
theorem getN_setN (s i j : Nat) : getN b (setN b s i) j = (getN b s j || i % b.w == j % b.w) := by
  simp only [getN, setN, Nat.testBit_or, testBit_two_pow']
  congr 1

/-- **Clear**: bit `j` is set exactly when it was and it is not bit `i`. -/
theorem getN_clrN (hw : 0 < b.w) (s i j : Nat) : getN b (clrN b s i) j = (getN b s j && i % b.w != j % b.w) := by
  simp only [getN, clrN, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_two_pow']
  have hj : j % b.w < b.w := Nat.mod_lt _ hw
  by_cases h : i % b.w = j % b.w <;> simp [hj, h]

/-- **Put**: bit `i` is `v`; the others are as they were. -/
theorem getN_putN (hw : 0 < b.w) (s i j : Nat) (v : Bool) :
    getN b (putN b s i v) j = if i % b.w = j % b.w then v else getN b s j := by
  have h1 := getN_clrN b hw s i j
  simp only [getN, putN, clrN, Nat.testBit_or] at h1 ⊢
  rw [h1, testBit_toNat_mul]
  by_cases h : i % b.w = j % b.w <;> simp [h]

/-- **Or**: bit `i` gets `v` or-ed in; the others are as they were. -/
theorem getN_orvN (s i j : Nat) (v : Bool) :
    getN b (orvN b s i v) j = (getN b s j || (v && i % b.w == j % b.w)) := by
  simp only [getN, orvN, Nat.testBit_or, testBit_toNat_mul]
  congr 1

/-- At most `k` bits are set below `k`. -/
theorem cnt_le (s k : Nat) : cnt s k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [cnt]; cases s.testBit k <;> simp <;> omega

/-- **`Sup`**: no bit at or above `supN s k` (and below `k`) is set. -/
theorem supN_above (s k j : Nat) (h1 : supN s k ≤ j) (h2 : j < k) : s.testBit j = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [supN] at h1
    by_cases hk : s.testBit k
    · rw [if_pos hk] at h1; omega
    · rw [if_neg hk] at h1
      by_cases hj : j = k
      · subst hj; simpa using hk
      · exact ih h1 (by omega)

/-- **`Sup`**: when it is not `0`, the bit below it is set. -/
theorem supN_top (s k : Nat) (h : 0 < supN s k) : s.testBit (supN s k - 1) = true := by
  induction k with
  | zero => simp [supN] at h
  | succ k ih =>
    simp only [supN] at h ⊢
    by_cases hk : s.testBit k
    · rw [if_pos hk]; simpa using hk
    · rw [if_neg hk] at h ⊢; exact ih h

/-! ## The word's width -/

theorem w_cases (hv : b.Valid) : (b.t = .u8 ∧ b.w = 8) ∨ (b.t = .u32 ∧ b.w = 32) ∨ (b.t = .u64 ∧ b.w = 64) := by
  unfold Bs.Valid at hv; unfold Bs.w
  cases h : b.t <;> simp_all [Dmmeta.bitfldBits]

theorem w_pos (hv : b.Valid) : 0 < b.w := by
  rcases w_cases b hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem w_le (hv : b.Valid) : b.w ≤ 64 := by
  rcases w_cases b hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The width is a power of two, so masking with `W - 1` is `% W`. -/
theorem and_w (hv : b.Valid) (k : Nat) : k &&& (b.w - 1) = k % b.w := by
  rcases w_cases b hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact Nat.and_two_pow_sub_one_eq_mod k 3
  · exact Nat.and_two_pow_sub_one_eq_mod k 5
  · exact Nat.and_two_pow_sub_one_eq_mod k 6

theorem w_lt_pow (hv : b.Valid) : b.w < 2 ^ b.w := by
  rcases w_cases b hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide

/-! ## Operators on the word's scalars -/

theorem bxor_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) : evalBin .bxor (ofN t a) (ofN t c) = .ok (ofN t (a ^^^ c)) := by
  have hac : a ^^^ c < 2 ^ Dmmeta.bitfldBits t := Nat.xor_lt_two_pow ha hc
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc hac <;> simp only [evalBin, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp; simp [UInt8.toNat_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  · apply UInt32.toNat_inj.mp; simp [UInt32.toNat_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_xor, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  · exact absurd rfl ht

theorem sub_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hca : c ≤ a) : evalBin .sub (ofN t a) (ofN t c) = .ok (ofN t (a - c)) := by
  have hc : c < 2 ^ Dmmeta.bitfldBits t := Nat.lt_of_le_of_lt hca ha
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc <;> simp only [evalBin, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega)]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega)]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega)]
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]; omega
  · exact absurd rfl ht

theorem shr_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < Dmmeta.bitfldBits t) : evalBin .shr (ofN t a) (ofN t c) = .ok (ofN t (a >>> c)) := by
  have hc' : c < 2 ^ Dmmeta.bitfldBits t := Nat.lt_of_lt_of_le hc (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hac : a >>> c < 2 ^ Dmmeta.bitfldBits t := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc hc' hac <;> simp only [evalBin, evalShr, ofN]
  · rw [if_pos (by rw [UInt8.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt hc']; omega)]
    simp only [Except.ok.injEq, Value.u8.injEq]
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_shiftRight, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hac,
      Nat.mod_eq_of_lt hc]
  · rw [if_pos (by rw [UInt32.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt hc']; omega)]
    simp only [Except.ok.injEq, Value.u32.injEq]
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hac,
      Nat.mod_eq_of_lt hc]
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp [Nat.mod_eq_of_lt hc']; omega)]
    simp only [Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hac,
      Nat.mod_eq_of_lt hc]
  · exact absurd rfl ht

theorem eq_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) : evalBin .eq (ofN t a) (ofN t c) = .ok (.bool (a == c)) := by
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc <;> simp only [evalBin, ofN, Except.ok.injEq, Value.bool.injEq]
  · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt8.toNat h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using this
    · intro h; rw [h]
  · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt32.toNat h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using this
    · intro h; rw [h]
  · rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt64.toNat h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using this
    · intro h; rw [h]
  · exact absurd rfl ht

theorem ne_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) : evalBin .ne (ofN t a) (ofN t c) = .ok (.bool (a != c)) := by
  have h := eq_ofN ht ha hc
  cases t <;> simp only [evalBin, ofN, Except.ok.injEq, Value.bool.injEq] at h ⊢ <;> (try exact absurd rfl ht)
  all_goals (simp only [bne]; rw [h])

theorem u32_ofN (k : UInt32) : Value.u32 k = ofN .u32 k.toNat := by simp [ofN]

theorem bool_ofN (v : Bool) : Value.bool v = ofN .bool v.toNat := by cases v <;> rfl

/-! ## The expressions -/

section expr

variable {m : Mem} {loc : Env}

theorem ev_shE (hv : b.Valid) {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (shE b i) = .ok (ofN b.t (k.toNat % b.w)) := by
  have hW : b.w - 1 < 2 ^ 32 := by have := w_le b hv; omega
  have hk : k.toNat < 2 ^ 32 := k.toNat_lt
  have hb : evalBin .band (.u32 k) (.u32 (b.w - 1).toUInt32) = .ok (ofN .u32 (k.toNat &&& (b.w - 1))) := by
    rw [u32_ofN k]
    have := band_ofN (t := .u32) (by decide) (a := k.toNat) (c := b.w - 1) hk hW
    simpa [ofN, Nat.mod_eq_of_lt hk] using this
  have hl : k.toNat &&& (b.w - 1) < 2 ^ fbits .u32 := Nat.lt_of_le_of_lt Nat.and_le_left hk
  refine (ev_castB (ev_bin_ok (by decide) (by decide) hi rfl hb)).trans ?_
  rw [cast_ofN _ hl, and_w b hv]

theorem pow_shr (W s : Nat) (hs : s < W) : 2 ^ (W - 1) >>> (W - 1 - s) = 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  congr 1; omega

theorem ev_bitE (hv : b.Valid) {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (bitE b i) = .ok (ofN b.t (2 ^ (k.toNat % b.w))) := by
  have hp := w_pos b hv
  have hs : k.toNat % b.w < b.w := Nat.mod_lt _ hp
  have hP : 2 ^ (b.w - 1) < 2 ^ b.w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hM : b.w - 1 < 2 ^ b.w := by have := w_lt_pow b hv; omega
  have hs2 : k.toNat % b.w ≤ b.w - 1 := by omega
  refine ev_bin_ok (by decide) (by decide) (ev_litOf hv _)
    (ev_bin_ok (by decide) (by decide) (ev_litOf hv _) (ev_shE b hv hi) (sub_ofN hv hM hs2)) ?_
  have h3 : b.w - 1 - k.toNat % b.w < b.w := by omega
  rw [shr_ofN hv hP h3, pow_shr _ _ hs]

theorem pow_lt_w (hv : b.Valid) (k : Nat) : 2 ^ (k % b.w) < 2 ^ b.w :=
  Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (w_pos b hv))

theorem ev_getE (hv : b.Valid) {f : Ident} {o : Path} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o f = some (ofN b.t s))
    {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (getE b f i) = .ok (.bool (getN b s k.toNat)) := by
  have hs' : k.toNat % b.w < b.w := Nat.mod_lt _ (w_pos b hv)
  have h1 : (1 : Nat) < 2 ^ b.w := Nat.one_lt_two_pow (by have := w_pos b hv; omega)
  have hsh : s >>> (k.toNat % b.w) < 2 ^ b.w := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs
  have hand : s >>> (k.toNat % b.w) &&& 1 < 2 ^ fbits b.t := by
    have : fbits b.t = b.w := by unfold fbits Bs.w; cases h : b.t <;> simp_all [Bs.Valid]
    rw [this]; exact Nat.lt_of_le_of_lt Nat.and_le_right h1
  refine (ev_castB (ev_bin_ok (by decide) (by decide)
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_shE b hv hi) (shr_ofN hv hs hs'))
    (ev_litOf hv _) (band_ofN hv hsh h1))).trans ?_
  rw [cast_ofN _ hand]
  simp only [ofN, getN, Nat.testBit, Nat.and_comm]

theorem setN_lt (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (k : Nat) : setN b s k < 2 ^ b.w :=
  Nat.or_lt_two_pow hs (pow_lt_w b hv k)

theorem nmask_lt (hv : b.Valid) (k : Nat) : (2 ^ b.w - 1) ^^^ 2 ^ (k % b.w) < 2 ^ b.w :=
  Nat.xor_lt_two_pow (by have := Nat.two_pow_pos b.w; omega) (pow_lt_w b hv k)

theorem clrN_lt {s : Nat} (hs : s < 2 ^ b.w) (k : Nat) : clrN b s k < 2 ^ b.w :=
  Nat.lt_of_le_of_lt Nat.and_le_left hs

theorem val_lt (hv : b.Valid) (v : Bool) (k : Nat) : v.toNat * 2 ^ (k % b.w) < 2 ^ b.w := by
  cases v
  · simpa using Nat.two_pow_pos _
  · simpa using pow_lt_w b hv k

theorem putN_lt (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (k : Nat) (v : Bool) : putN b s k v < 2 ^ b.w :=
  Nat.or_lt_two_pow (clrN_lt b hs k) (val_lt b hv v k)

theorem orvN_lt (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (k : Nat) (v : Bool) : orvN b s k v < 2 ^ b.w :=
  Nat.or_lt_two_pow hs (val_lt b hv v k)

theorem ev_setE (hv : b.Valid) {f : Ident} {o : Path} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o f = some (ofN b.t s))
    {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (setE b f i) = .ok (ofN b.t (setN b s k.toNat)) :=
  ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_bitE b hv hi) (bor_ofN hv hs (pow_lt_w b hv _))

theorem ev_nbitE (hv : b.Valid) {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (nbitE b i) = .ok (ofN b.t ((2 ^ b.w - 1) ^^^ 2 ^ (k.toNat % b.w))) :=
  ev_bin_ok (by decide) (by decide) (ev_litOf hv _) (ev_bitE b hv hi)
    (bxor_ofN hv (by have := Nat.two_pow_pos b.w; unfold Bs.w; unfold Bs.w at this; omega) (pow_lt_w b hv _))

theorem ev_clrE (hv : b.Valid) {f : Ident} {o : Path} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o f = some (ofN b.t s))
    {i : Expr} {k : UInt32} (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) :
    evalExpr (m.toStore loc) (clrE b f i) = .ok (ofN b.t (clrN b s k.toNat)) :=
  ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_nbitE b hv hi) (band_ofN hv hs (nmask_lt b hv _))

theorem ev_val (hv : b.Valid) {e i : Expr} {k : UInt32} {v : Bool}
    (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) (he : evalExpr (m.toStore loc) e = .ok (.bool v)) :
    evalExpr (m.toStore loc) (.bin .mul (.cast b.t e) (bitE b i)) = .ok (ofN b.t (v.toNat * 2 ^ (k.toNat % b.w))) := by
  have hc : evalCast b.t (.bool v) = .ok (ofN b.t v.toNat) := by
    rw [bool_ofN v]; exact cast_ofN _ (by cases v <;> simp [fbits])
  exact ev_bin_ok (by decide) (by decide) ((ev_castB he).trans hc) (ev_bitE b hv hi) (mul_ofN hv _ _)

theorem ev_valE (hv : b.Valid) {f : Ident} {o : Path} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o f = some (ofN b.t s))
    {e i : Expr} {k : UInt32} {v : Bool}
    (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) (he : evalExpr (m.toStore loc) e = .ok (.bool v)) :
    evalExpr (m.toStore loc) (valE b f i e) = .ok (ofN b.t (putN b s k.toNat v)) :=
  ev_bin_ok (by decide) (by decide) (ev_clrE b hv hs hpar hr hi) (ev_val b hv hi he)
    (bor_ofN hv (clrN_lt b hs _) (val_lt b hv v _))

theorem ev_orvE (hv : b.Valid) {f : Ident} {o : Path} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o f = some (ofN b.t s))
    {e i : Expr} {k : UInt32} {v : Bool}
    (hi : evalExpr (m.toStore loc) i = .ok (.u32 k)) (he : evalExpr (m.toStore loc) e = .ok (.bool v)) :
    evalExpr (m.toStore loc) (orvE b f i e) = .ok (ofN b.t (orvN b s k.toNat v)) :=
  ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_val b hv hi he) (bor_ofN hv hs (val_lt b hv v _))

end expr

/-! ## Calls -/

theorem glob_of {c : FieldCtx} {m : Mem} {o : Path} {f : Ident} {w : Value} (hown : OwnerAt c o)
    (hw : rdP m o f = some w) : ∀ g, c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

/-- A function that writes and returns nothing: the call hands back what it wrote. -/
theorem callAt_write {p : Program} {m m' : Mem} {f : Ident} {args : List Value} {fd : FunDef} {loc : Env}
    (hlk : lookupFun p f = .ok fd) (hfr : buildFrame m fd args = .ok loc)
    (hx : ∀ cc, execAt p cc fd.body (m.toStore loc) = .ok (m'.toStore loc, .normal)) (d : Nat) :
    callAt p d m f args = .ok (m', none) := by
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind, Mem.toStore_toMem]

variable {p : Program} {m : Mem} {o : Path}

/-- **`N()`**: `1`. -/
theorem n_spec (hlk : lookupFun p (b.c.fn "N") = .ok (nDef b)) (m : Mem) (d : Nat) :
    callAt p d m (b.c.fn "N") [] = .ok (m, some (.u32 1)) :=
  callAt_ret_read hlk rfl rfl rfl d

/-- **`Nbits()`**: the width. -/
theorem nbits_spec (hlk : lookupFun p (b.c.fn "Nbits") = .ok (nbitsDef b)) (m : Mem) (d : Nat) :
    callAt p d m (b.c.fn "Nbits") [] = .ok (m, some (.u32 b.w.toUInt32)) :=
  callAt_ret_read hlk rfl rfl rfl d

/-- `frame_get`, with the parameter lists unfolded. -/
macro "frame_got" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, idxP, valP]))

/-- The frame of a function taking `bit_idx`. -/
theorem frame_idx (hown : OwnerAt b.c o) {s : Nat} (hr : rdP m o b.c.fld = some (ofN b.t s))
    {op : String} {r : Option ValTy} {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true)
    (k : UInt32) :
    buildFrame m (b.c.fnP op idxP r [] body) (argsV b.c o ++ [.u32 k]) = .ok (frameOf b.c o idxP [.u32 k] []) ∧
      (frameOf b.c o idxP [.u32 k] []).get? "parent" = some (.ptr o) ∧
      (frameOf b.c o idxP [.u32 k] []).get? "bit_idx" = some (.u32 k) :=
  ⟨frame_fnP hown (glob_of hown hr) hm (by simp) rfl, by frame_got hown, by frame_got hown⟩

/-- The frame of a function taking `bit_idx` and `val`. -/
theorem frame_val (hown : OwnerAt b.c o) {s : Nat} (hr : rdP m o b.c.fld = some (ofN b.t s))
    {op : String} {r : Option ValTy} {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true)
    (k : UInt32) (v : Bool) :
    buildFrame m (b.c.fnP op valP r [] body) (argsV b.c o ++ [.u32 k, .bool v]) =
        .ok (frameOf b.c o valP [.u32 k, .bool v] []) ∧
      (frameOf b.c o valP [.u32 k, .bool v] []).get? "parent" = some (.ptr o) ∧
      (frameOf b.c o valP [.u32 k, .bool v] []).get? "bit_idx" = some (.u32 k) ∧
      (frameOf b.c o valP [.u32 k, .bool v] []).get? "val" = some (.bool v) :=
  ⟨frame_fnP hown (glob_of hown hr) hm (by simp) rfl, by frame_got hown, by frame_got hown, by frame_got hown⟩

/-- **`qGetBit(i)`**: bit `i % W`; memory unchanged. -/
theorem qGetBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "qGetBit") = .ok (qGetBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "qGetBit") (argsV b.c o ++ [.u32 k]) = .ok (m, some (.bool (getN b s k.toNat))) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "qGetBit") (r := some (.scalar .bool))
    (body := [ret (getE b b.c.fld idx)]) rfl k
  exact callAt_ret_read hlk hfr rfl (ev_getE b hv hs hpar hr (ev_var hi)) d

/-- **`GetBit(i)`**: bit `i` when `i < W`, `false` past the word. -/
theorem getBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "GetBit") = .ok (getBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "GetBit") (argsV b.c o ++ [.u32 k]) =
      .ok (m, some (.bool (decide (k.toNat < b.w) && s.testBit k.toNat))) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "GetBit") (r := some (.scalar .bool))
    (body := [ret (land (lt idx (u32l b.w)) (getE b b.c.fld idx))]) rfl k
  have hW : b.w < 2 ^ 32 := by have := w_le b hv; omega
  have hlt : evalExpr (m.toStore (frameOf b.c o idxP [.u32 k] [])) (lt idx (u32l b.w)) =
      .ok (.bool (decide (k.toNat < b.w))) := by
    refine ev_bin_ok (by decide) (by decide) (ev_var hi) rfl ?_
    simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide, UInt32.lt_iff_toNat_lt]
    simp [Nat.mod_eq_of_lt hW]
  refine callAt_ret_read hlk hfr rfl ?_ d
  show evalExpr _ (.bin .land _ _) = _
  by_cases h : k.toNat < b.w
  · have hg : evalExpr (m.toStore (frameOf b.c o idxP [.u32 k] [])) (getE b b.c.fld idx) =
        .ok (.bool (getN b s k.toNat)) := ev_getE b hv hs hpar hr (ev_var hi)
    rw [ev_land_true (by rw [hlt]; simp [h]) hg]
    simp [h, getN, Nat.mod_eq_of_lt h]
  · rw [ev_land_false (by rw [hlt]; simp [h])]
    simp [h]

theorem x_set_word {loc : Env} {e : Expr} {w : Value} {s : Nat} (hpar : loc.get? "parent" = some (.ptr o))
    (hr : rdP m o b.c.fld = some (ofN b.t s)) (he : evalExpr (m.toStore loc) e = .ok w) :
    ∀ cc, execAt p cc (blk [set (wL b.c.fld) e]) (m.toStore loc) = .ok ((wrP m o b.c.fld w).toStore loc, .normal) :=
  fun _ => x_set_pq hpar hr he

/-- **`qSetBit(i)`**: bit `i % W` set; the word alone is written. -/
theorem qSetBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "qSetBit") = .ok (qSetBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "qSetBit") (argsV b.c o ++ [.u32 k]) =
      .ok (wrP m o b.c.fld (ofN b.t (setN b s k.toNat)), none) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "qSetBit") (r := none)
    (body := [set (wL b.c.fld) (setE b b.c.fld idx)]) rfl k
  exact callAt_write hlk hfr (x_set_word b hpar hr (ev_setE b hv hs hpar hr (ev_var hi))) d

/-- **`qClearBit(i)`**: bit `i % W` cleared. -/
theorem qClearBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "qClearBit") = .ok (qClearBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "qClearBit") (argsV b.c o ++ [.u32 k]) =
      .ok (wrP m o b.c.fld (ofN b.t (clrN b s k.toNat)), none) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "qClearBit") (r := none)
    (body := [set (wL b.c.fld) (clrE b b.c.fld idx)]) rfl k
  exact callAt_write hlk hfr (x_set_word b hpar hr (ev_clrE b hv hs hpar hr (ev_var hi))) d

theorem lt_w_ev (hv : b.Valid) {loc : Env} {k : UInt32} (hi : loc.get? "bit_idx" = some (.u32 k)) :
    evalExpr (m.toStore loc) (lt idx (u32l b.w)) = .ok (.bool (decide (k.toNat < b.w))) := by
  have hW : b.w < 2 ^ 32 := by have := w_le b hv; omega
  refine ev_bin_ok (by decide) (by decide) (ev_var hi) rfl ?_
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide, UInt32.lt_iff_toNat_lt]
  simp [Nat.mod_eq_of_lt hW]

/-- **`SetBit(i)`**: bit `i` set when `i < W`; past the word, nothing. -/
theorem setBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "SetBit") = .ok (setBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "SetBit") (argsV b.c o ++ [.u32 k]) =
      .ok (if k.toNat < b.w then wrP m o b.c.fld (ofN b.t (setN b s k.toNat)) else m, none) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "SetBit") (r := none)
    (body := [when (lt idx (u32l b.w)) [set (wL b.c.fld) (setE b b.c.fld idx)]]) rfl k
  refine callAt_write hlk hfr (fun cc => ?_) d
  by_cases h : k.toNat < b.w
  · rw [if_pos h]
    exact (x_when_true (by rw [lt_w_ev b hv hi]; simp [h])).trans (x_set_word b hpar hr (ev_setE b hv hs hpar hr (ev_var hi)) cc)
  · rw [if_neg h]
    exact x_when_false (by rw [lt_w_ev b hv hi]; simp [h])

/-- **`ClearBit(i)`**: bit `i` cleared when `i < W`; past the word, nothing. -/
theorem clearBit_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "ClearBit") = .ok (clearBitDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (d : Nat) :
    callAt p d m (b.c.fn "ClearBit") (argsV b.c o ++ [.u32 k]) =
      .ok (if k.toNat < b.w then wrP m o b.c.fld (ofN b.t (clrN b s k.toNat)) else m, none) := by
  obtain ⟨hfr, hpar, hi⟩ := frame_idx b hown hr (op := "ClearBit") (r := none)
    (body := [when (lt idx (u32l b.w)) [set (wL b.c.fld) (clrE b b.c.fld idx)]]) rfl k
  refine callAt_write hlk hfr (fun cc => ?_) d
  by_cases h : k.toNat < b.w
  · rw [if_pos h]
    exact (x_when_true (by rw [lt_w_ev b hv hi]; simp [h])).trans (x_set_word b hpar hr (ev_clrE b hv hs hpar hr (ev_var hi)) cc)
  · rw [if_neg h]
    exact x_when_false (by rw [lt_w_ev b hv hi]; simp [h])

/-- **`qSetBitVal(i, v)`**: bit `i % W` made `v`. -/
theorem qSetBitVal_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "qSetBitVal") = .ok (qSetBitValDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (v : Bool) (d : Nat) :
    callAt p d m (b.c.fn "qSetBitVal") (argsV b.c o ++ [.u32 k, .bool v]) =
      .ok (wrP m o b.c.fld (ofN b.t (putN b s k.toNat v)), none) := by
  obtain ⟨hfr, hpar, hi, hval⟩ := frame_val b hown hr (op := "qSetBitVal") (r := none)
    (body := [set (wL b.c.fld) (valE b b.c.fld idx (rv "val"))]) rfl k v
  exact callAt_write hlk hfr (x_set_word b hpar hr (ev_valE b hv hs hpar hr (ev_var hi) (ev_var hval))) d

/-- **`qOrBitVal(i, v)`**: `v` or-ed into bit `i % W`. -/
theorem qOrBitVal_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "qOrBitVal") = .ok (qOrBitValDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    (k : UInt32) (v : Bool) (d : Nat) :
    callAt p d m (b.c.fn "qOrBitVal") (argsV b.c o ++ [.u32 k, .bool v]) =
      .ok (wrP m o b.c.fld (ofN b.t (orvN b s k.toNat v)), none) := by
  obtain ⟨hfr, hpar, hi, hval⟩ := frame_val b hown hr (op := "qOrBitVal") (r := none)
    (body := [set (wL b.c.fld) (orvE b b.c.fld idx (rv "val"))]) rfl k v
  exact callAt_write hlk hfr (x_set_word b hpar hr (ev_orvE b hv hs hpar hr (ev_var hi) (ev_var hval))) d

/-- **`BitsEmptyQ()`**: whether the word is zero. -/
theorem bitsEmptyQ_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "BitsEmptyQ") = .ok (bitsEmptyQDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (d : Nat) :
    callAt p d m (b.c.fn "BitsEmptyQ") (argsV b.c o) = .ok (m, some (.bool (s == 0))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := b.c) hown (glob_of hown hr) (op := "BitsEmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (.rd (wL b.c.fld)) (b.lit 0))]) rfl
  exact callAt_ret_read hlk hfr rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_litOf hv _) (eq_ofN hv hs (Nat.two_pow_pos _))) d

/-- **`ClearBitsAll()`**: the word is zero. -/
theorem clearBitsAll_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "ClearBitsAll") = .ok (clearBitsAllDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hr : rdP m o b.c.fld = some (ofN b.t s)) (d : Nat) :
    callAt p d m (b.c.fn "ClearBitsAll") (argsV b.c o) = .ok (wrP m o b.c.fld (ofN b.t 0), none) := by
  have hfr := frame_fnP (c := b.c) (ps := []) (vs := []) hown (glob_of hown hr) (op := "ClearBitsAll")
    (r := none) (ls := []) (body := [set (wL b.c.fld) (b.lit 0)]) rfl (by simp) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOf b.c o [] [] []).get? "parent" = some (.ptr o) := by frame_got hown
  exact callAt_write hlk hfr (x_set_word b hpar hr (ev_litOf hv _)) d

/-- The frame of a function taking `rhs`. -/
theorem frame_rhs (hown : OwnerAt b.c o) {s : Nat} (hr : rdP m o b.c.fld = some (ofN b.t s))
    {op : String} {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true) (o' : Path) :
    buildFrame m (b.c.fnP op [("rhs", ptrT b.c.owner)] none [] body) (argsV b.c o ++ [.ptr o']) =
        .ok (frameOf b.c o [("rhs", ptrT b.c.owner)] [.ptr o'] []) ∧
      (frameOf b.c o [("rhs", ptrT b.c.owner)] [.ptr o'] []).get? "parent" = some (.ptr o) ∧
      (frameOf b.c o [("rhs", ptrT b.c.owner)] [.ptr o'] []).get? "rhs" = some (.ptr o') :=
  ⟨frame_fnP hown (glob_of hown hr) hm (by simp) rfl, by frame_got hown, by frame_got hown⟩

/-- **`OrBits(rhs)`**: the word or-ed with `rhs`'s. -/
theorem orBits_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "OrBits") = .ok (orBitsDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {o' : Path} {r : Nat} (hr' : r < 2 ^ b.w) (hro : rdP m o' b.c.fld = some (ofN b.t r)) (d : Nat) :
    callAt p d m (b.c.fn "OrBits") (argsV b.c o ++ [.ptr o']) = .ok (wrP m o b.c.fld (ofN b.t (s ||| r)), none) := by
  obtain ⟨hfr, hpar, hrhs⟩ := frame_rhs b hown hr (op := "OrBits")
    (body := [set (wL b.c.fld) (.bin .bor (.rd (wL b.c.fld)) (rf "rhs" b.c.fld))]) rfl o'
  exact callAt_write hlk hfr (x_set_word b hpar hr
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_pq hrhs hro) (bor_ofN hv hs hr'))) d

/-- **`ClearBits(rhs)`**: the bits set in `rhs`'s word cleared. -/
theorem clearBits_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "ClearBits") = .ok (clearBitsDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {o' : Path} {r : Nat} (hr' : r < 2 ^ b.w) (hro : rdP m o' b.c.fld = some (ofN b.t r)) (d : Nat) :
    callAt p d m (b.c.fn "ClearBits") (argsV b.c o ++ [.ptr o']) =
      .ok (wrP m o b.c.fld (ofN b.t (s &&& ((2 ^ b.w - 1) ^^^ r))), none) := by
  obtain ⟨hfr, hpar, hrhs⟩ := frame_rhs b hown hr (op := "ClearBits")
    (body := [set (wL b.c.fld) (.bin .band (.rd (wL b.c.fld)) (.bin .bxor (b.lit (2 ^ b.w - 1)) (rf "rhs" b.c.fld)))])
    rfl o'
  have hA : 2 ^ b.w - 1 < 2 ^ b.w := by have := Nat.two_pow_pos b.w; omega
  exact callAt_write hlk hfr (x_set_word b hpar hr
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr)
      (ev_bin_ok (by decide) (by decide) (ev_litOf hv _) (ev_pq hrhs hro) (bxor_ofN hv hA hr'))
      (band_ofN hv hs (Nat.xor_lt_two_pow hA hr')))) d

/-! ## `Sum1s` and `Sup`: one bit per iteration -/

theorem shr_and_one (s i : Nat) : s >>> i &&& 1 = (s.testBit i).toNat := by
  rw [Nat.and_one_is_mod]
  simp only [Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (s >>> i) with h | h <;> simp [h]

/-- Bit `_i` of the word, as a word, while `_i < W`. -/
theorem ev_bitAt (hv : b.Valid) {loc : Env} {s : Nat} (hs : s < 2 ^ b.w)
    (hpar : loc.get? "parent" = some (.ptr o)) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {i : Nat} (hi : i < b.w) (hx : loc.get? "_i" = some (.u32 (UInt32.ofNat i))) :
    evalExpr (m.toStore loc) (bitAt b b.c.fld) = .ok (ofN b.t (s.testBit i).toNat) := by
  have hW := w_le b hv
  have hi32 : i < 2 ^ 32 := by omega
  have hc : evalCast b.t (.u32 (UInt32.ofNat i)) = .ok (ofN b.t i) := by
    have := cast_ofN (s := .u32) b.t (a := i) (by simpa [fbits, Dmmeta.bitfldBits] using hi32)
    simpa [ofN] using this
  have hsh : s >>> i < 2 ^ b.w := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs
  have h1 : (1 : Nat) < 2 ^ b.w := Nat.one_lt_two_pow (by have := w_pos b hv; omega)
  refine ev_bin_ok (by decide) (by decide)
    (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) ((ev_castB (ev_var hx)).trans hc) (shr_ofN hv hs hi))
    (ev_litOf hv _) ?_
  rw [band_ofN hv hsh h1, shr_and_one]

theorem testBit_lt (hv : b.Valid) (s i : Nat) : (s.testBit i).toNat < 2 ^ fbits b.t := by
  have : 1 < 2 ^ fbits b.t := by
    rcases w_cases b hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  cases s.testBit i <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The sum loop: after iterations `i … W-1`, `_sum` holds `cnt s W`. -/
theorem sum_loop (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (cc) :
    ∀ (n i : Nat) (L : Env), i + n = b.w → L.get? "parent" = some (.ptr o) →
      L.get? "_sum" = some (.u64 (cnt s i).toUInt64) → (L.get? "_i").isSome →
      ∃ L', forLoop (execAt p cc (set (lv "_sum") (add (rv "_sum") (.cast .u64 (bitAt b b.c.fld)))))
          "_i" i n (m.toStore L) = .ok (m.toStore L', .normal) ∧
        L'.get? "_sum" = some (.u64 (cnt s b.w).toUInt64)
  | 0, i, L, hn, _, hsum, _ => ⟨_, rfl, by
      rw [Env.get?_set_ne _ (by decide)]; simpa [show i = b.w by omega] using hsum⟩
  | n + 1, i, L, hn, hpar, hsum, hix => by
    have hi : i < b.w := by omega
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = L.set "_i" (.u32 (UInt32.ofNat i)) := ⟨_, rfl⟩
    have hpar1 : L1.get? "parent" = some (.ptr o) := by rw [hL1, Env.get?_set_ne _ (by decide)]; exact hpar
    have hsum1 : L1.get? "_sum" = some (.u64 (cnt s i).toUInt64) := by
      rw [hL1, Env.get?_set_ne _ (by decide)]; exact hsum
    have hx1 : L1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [hL1, Env.get?_set_self]; cases h : L.get? "_i" <;> simp_all
    have he : evalExpr (m.toStore L1) (add (rv "_sum") (.cast .u64 (bitAt b b.c.fld))) =
        .ok (.u64 (cnt s (i + 1)).toUInt64) := by
      refine ev_bin_ok (by decide) (by decide) (ev_var hsum1)
        ((ev_castB (ev_bitAt b hv hs hpar1 hr hi hx1)).trans (cast_ofN _ (testBit_lt b hv s i))) ?_
      simp only [ofN, bin_add_u64, cnt, Except.ok.injEq, Value.u64.injEq]
      apply UInt64.toNat_inj.mp; simp [Nat.add_mod]
    have hx : execAt p cc (set (lv "_sum") (add (rv "_sum") (.cast .u64 (bitAt b b.c.fld)))) (m.toStore L1) =
        .ok (m.toStore (L1.set "_sum" (.u64 (cnt s (i + 1)).toUInt64)), .normal) := x_set_var hsum1 he
    obtain ⟨L', hl, hL'⟩ := sum_loop hv hs hr cc n (i + 1) (L1.set "_sum" (.u64 (cnt s (i + 1)).toUInt64)) (by omega)
      (by rw [Env.get?_set_ne _ (by decide)]; exact hpar1)
      (by rw [Env.get?_set_self, hsum1]; rfl)
      (by rw [Env.get?_set_ne _ (by decide), hx1]; rfl)
    refine ⟨L', ?_, hL'⟩
    simp only [forLoop, toStore_setLocal, bind, Except.bind]
    rw [← hL1, hx]
    exact hl

theorem frameV_get (hown : OwnerAt b.c o) (ls : List LocalDef) (x : Ident) (hx : x ≠ "parent") :
    (frameOfV b.c o [] [] ls).get? "parent" = some (.ptr o) ∧
      (frameOfV b.c o [] [] ls).get? x = (nlv ls).get? x := by
  revert hown; unfold OwnerAt frameOfV
  cases b.c.glob with
  | none => intro _; refine ⟨rfl, ?_⟩; simp [Env.get?, bp, Ne.symm hx]
  | some g =>
    intro hh; subst hh
    refine ⟨?_, ?_⟩
    · simp [Env.get?, bp]
    · simp [Env.get?, bp, Ne.symm hx]

/-- **`Sum1s()`**: the number of bits set; memory unchanged. -/
theorem sum1s_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "Sum1s") = .ok (sum1sDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (d : Nat) :
    callAt p d m (b.c.fn "Sum1s") (argsV b.c o) = .ok (m, some (.u64 (cnt s b.w).toUInt64)) := by
  have hfr := frame_fnPV (c := b.c) (ps := []) (vs := []) hown (glob_of hown hr) (op := "Sum1s")
    (r := some (.scalar .u64)) (ls := [u64L "_sum", u32L "_i"])
    (body := [ .forN "_i" (.lit b.w) (set (lv "_sum") (add (rv "_sum") (.cast .u64 (bitAt b b.c.fld))))
             , ret (rv "_sum") ]) rfl (by simp [ConstInit, u64L, u32L, LocalDef.zeroed]) rfl
  rw [List.append_nil] at hfr
  obtain ⟨hpar, hsum⟩ := frameV_get b hown [u64L "_sum", u32L "_i"] "_sum" (by decide)
  have hix := (frameV_get b hown [u64L "_sum", u32L "_i"] "_i" (by decide)).2
  have hx : ∀ cc, ∃ L', execAt p cc (sum1sDef b).body (m.toStore (frameOfV b.c o [] [] [u64L "_sum", u32L "_i"])) =
      .ok (m.toStore L', .ret (some (.u64 (cnt s b.w).toUInt64))) := by
    intro cc
    obtain ⟨L', hl, hL'⟩ := sum_loop b hv hs hr (p := p) cc b.w 0 _ (by omega) hpar
      (by rw [hsum]; rfl) (by rw [hix]; rfl)
    refine ⟨L', ?_⟩
    show execAt p cc (.seq (.forN _ _ _) (.ret _)) _ = _
    rw [x_seq ((x_forN rfl).trans hl)]
    exact x_ret_some (ev_var hL')
  have hd : ∃ L', execStmt p d (sum1sDef b).body (m.toStore (frameOfV b.c o [] [] [u64L "_sum", u32L "_i"])) =
      .ok (m.toStore L', .ret (some (.u64 (cnt s b.w).toUInt64))) := by
    cases d with
    | zero => exact hx _
    | succ d => exact hx _
  obtain ⟨L', hL⟩ := hd
  simp only [callAt, hlk, bind, Except.bind]
  rw [show buildFrame m (sum1sDef b) (argsV b.c o) = _ from hfr]
  simp only [hL, Mem.toStore_toMem]

/-- The `Sup` loop: after iterations `i … W-1`, `_r` holds `supN s W`. -/
theorem sup_loop (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (cc) :
    ∀ (n i : Nat) (L : Env), i + n = b.w → L.get? "parent" = some (.ptr o) →
      L.get? "_r" = some (.u32 (supN s i).toUInt32) → (L.get? "_i").isSome →
      ∃ L', forLoop (execAt p cc (when (ne (bitAt b b.c.fld) (b.lit 0)) [set (lv "_r") (add (rv "_i") (u32l 1))]))
          "_i" i n (m.toStore L) = .ok (m.toStore L', .normal) ∧
        L'.get? "_r" = some (.u32 (supN s b.w).toUInt32)
  | 0, i, L, hn, _, hsum, _ => ⟨_, rfl, by
      rw [Env.get?_set_ne _ (by decide)]; simpa [show i = b.w by omega] using hsum⟩
  | n + 1, i, L, hn, hpar, hsum, hix => by
    have hi : i < b.w := by omega
    have hW := w_le b hv
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = L.set "_i" (.u32 (UInt32.ofNat i)) := ⟨_, rfl⟩
    have hpar1 : L1.get? "parent" = some (.ptr o) := by rw [hL1, Env.get?_set_ne _ (by decide)]; exact hpar
    have hsum1 : L1.get? "_r" = some (.u32 (supN s i).toUInt32) := by
      rw [hL1, Env.get?_set_ne _ (by decide)]; exact hsum
    have hx1 : L1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [hL1, Env.get?_set_self]; cases h : L.get? "_i" <;> simp_all
    have hc : evalExpr (m.toStore L1) (ne (bitAt b b.c.fld) (b.lit 0)) = .ok (.bool (s.testBit i)) := by
      refine ev_bin_ok (by decide) (by decide) (ev_bitAt b hv hs hpar1 hr hi hx1) (ev_litOf hv _) ?_
      rw [ne_ofN hv (by have := testBit_lt b hv s i; rcases w_cases b hv with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp_all [fbits, Bs.w]) (Nat.two_pow_pos _)]
      cases s.testBit i <;> rfl
    have step : ∃ L2, execAt p cc (when (ne (bitAt b b.c.fld) (b.lit 0)) [set (lv "_r") (add (rv "_i") (u32l 1))])
        (m.toStore L1) = .ok (m.toStore L2, .normal) ∧ L2.get? "parent" = some (.ptr o) ∧
        L2.get? "_r" = some (.u32 (supN s (i + 1)).toUInt32) ∧ (L2.get? "_i").isSome := by
      by_cases hb : s.testBit i
      · refine ⟨L1.set "_r" (.u32 (UInt32.ofNat i + 1)), ?_, ?_, ?_, ?_⟩
        · rw [hb] at hc
          refine (x_when_true hc).trans (x_set_var hsum1 ?_)
          exact ev_bin_ok (by decide) (by decide) (ev_var hx1) rfl rfl
        · rw [Env.get?_set_ne _ (by decide)]; exact hpar1
        · rw [Env.get?_set_self, hsum1]
          simp only [supN, hb, if_true, Option.map_some, Option.some.injEq, Value.u32.injEq]
          apply UInt32.toNat_inj.mp; simp
        · rw [Env.get?_set_ne _ (by decide), hx1]; rfl
      · refine ⟨L1, ?_, hpar1, ?_, by rw [hx1]; rfl⟩
        · rw [show s.testBit i = false by simpa using hb] at hc
          exact x_when_false hc
        · simp only [supN, hb]; simpa using hsum1
    obtain ⟨L2, hx, hp2, hr2, hi2⟩ := step
    obtain ⟨L', hl, hL'⟩ := sup_loop hv hs hr cc n (i + 1) L2 (by omega) hp2 hr2 hi2
    refine ⟨L', ?_, hL'⟩
    simp only [forLoop, toStore_setLocal, bind, Except.bind]
    rw [← hL1, hx]
    exact hl

/-- **`Sup()`**: one past the highest bit set, `0` for an empty word; memory unchanged. -/
theorem sup_spec (hv : b.Valid) (hlk : lookupFun p (b.c.fn "Sup") = .ok (supDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (d : Nat) :
    callAt p d m (b.c.fn "Sup") (argsV b.c o) = .ok (m, some (.u32 (supN s b.w).toUInt32)) := by
  have hfr := frame_fnPV (c := b.c) (ps := []) (vs := []) hown (glob_of hown hr) (op := "Sup")
    (r := some (.scalar .u32)) (ls := [u32L "_r", u32L "_i"])
    (body := [ .forN "_i" (.lit b.w) (when (ne (bitAt b b.c.fld) (b.lit 0)) [set (lv "_r") (add (rv "_i") (u32l 1))])
             , ret (rv "_r") ]) rfl (by simp [ConstInit, u32L, LocalDef.zeroed]) rfl
  rw [List.append_nil] at hfr
  obtain ⟨hpar, hsum⟩ := frameV_get b hown [u32L "_r", u32L "_i"] "_r" (by decide)
  have hix := (frameV_get b hown [u32L "_r", u32L "_i"] "_i" (by decide)).2
  have hx : ∀ cc, ∃ L', execAt p cc (supDef b).body (m.toStore (frameOfV b.c o [] [] [u32L "_r", u32L "_i"])) =
      .ok (m.toStore L', .ret (some (.u32 (supN s b.w).toUInt32))) := by
    intro cc
    obtain ⟨L', hl, hL'⟩ := sup_loop b hv hs hr (p := p) cc b.w 0 _ (by omega) hpar
      (by rw [hsum]; rfl) (by rw [hix]; rfl)
    refine ⟨L', ?_⟩
    show execAt p cc (.seq (.forN _ _ _) (.ret _)) _ = _
    rw [x_seq ((x_forN rfl).trans hl)]
    exact x_ret_some (ev_var hL')
  have hd : ∃ L', execStmt p d (supDef b).body (m.toStore (frameOfV b.c o [] [] [u32L "_r", u32L "_i"])) =
      .ok (m.toStore L', .ret (some (.u32 (supN s b.w).toUInt32))) := by
    cases d with
    | zero => exact hx _
    | succ d => exact hx _
  obtain ⟨L', hL⟩ := hd
  simp only [callAt, hlk, bind, Except.bind]
  rw [show buildFrame m (supDef b) (argsV b.c o) = _ from hfr]
  simp only [hL, Mem.toStore_toMem]

/-- The word's writers write the word alone. -/
theorem word_writes (m : Mem) (o : Path) (v : Value) :
    PWrites (· = fldPath o b.c.fld) m (wrP m o b.c.fld v) :=
  (PWrites.refl (· = fldPath o b.c.fld) m).wrP (q := o) (f := b.c.fld) rfl v

end Amcc.Gen.Bitset

namespace Amcc.Gen.Pmask

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Bitset
open Amcc.Gen.Bitfld (ofN)

variable (q : Pm)

/-- What the checker guarantees of a member: an unsigned mask, its bit inside it. -/
def Pm.Valid : Prop := q.b.Valid ∧ q.bit < q.b.w

instance : Decidable q.Valid := by unfold Pm.Valid; infer_instance

variable {p : Program} {m : Mem} {o : Path}

theorem bit_toNat (hv : q.Valid) : q.bit.toUInt32.toNat = q.bit := by
  have := w_le q.b hv.1
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hv.2; omega)

/-- **`PresentQ()`**: the member's bit of the mask; memory unchanged. -/
theorem presentQ_spec (hv : q.Valid) (hlk : lookupFun p (q.c.fn (q.nm ++ "Q")) = .ok (presentQDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.b.c o) {s : Nat} (hs : s < 2 ^ q.b.w) (hr : rdP m o q.b.c.fld = some (ofN q.b.t s)) (d : Nat) :
    callAt p d m (q.c.fn (q.nm ++ "Q")) (argsV q.b.c o) = .ok (m, some (.bool (s.testBit q.bit))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := q.c) hown (glob_of hown hr) (op := q.nm ++ "Q")
    (r := some (.scalar .bool)) (body := [ret (getE q.b q.b.c.fld (u32l q.bit))]) rfl
  refine callAt_ret_read hlk hfr rfl ((ev_getE q.b hv.1 hs hpar hr (k := q.bit.toUInt32) rfl).trans ?_) d
  simp only [getN, bit_toNat q hv, Nat.mod_eq_of_lt hv.2]

/-- **`SetPresent()`**: the member's bit set; the mask alone is written. -/
theorem setPresent_spec (hv : q.Valid) (hlk : lookupFun p (q.c.fn ("Set" ++ q.nm)) = .ok (setPresentDef q))
    {m : Mem} {o : Path} (hown : OwnerAt q.b.c o) {s : Nat} (hs : s < 2 ^ q.b.w) (hr : rdP m o q.b.c.fld = some (ofN q.b.t s)) (d : Nat) :
    callAt p d m (q.c.fn ("Set" ++ q.nm)) (argsV q.b.c o) =
      .ok (wrP m o q.b.c.fld (ofN q.b.t (s ||| 2 ^ q.bit)), none) := by
  have hfr := frame_fnP (c := q.c) (ps := []) (vs := []) hown (glob_of hown hr) (op := "Set" ++ q.nm)
    (r := none) (ls := []) (body := [set (wL q.b.c.fld) (setE q.b q.b.c.fld (u32l q.bit))]) rfl (by simp) rfl
  rw [List.append_nil] at hfr
  have hpar : (frameOf q.c o [] [] []).get? "parent" = some (.ptr o) := by
    revert hown; unfold OwnerAt frameOf Pm.c; cases q.b.c.glob <;> intro hh <;> (try subst hh) <;> simp [Env.get?, bp, nl]
  have he := ev_setE q.b hv.1 hs hpar hr (i := u32l q.bit) (k := q.bit.toUInt32) rfl
  rw [setN, bit_toNat q hv, Nat.mod_eq_of_lt hv.2] at he
  exact callAt_write hlk hfr (fun _ => x_set_pq hpar hr he) d

/-- **`Present_GetBit()`**: the member's bit number. -/
theorem getBit_spec (hlk : lookupFun p (q.c.fn (q.nm ++ "_GetBit")) = .ok (getBitDef q)) (m : Mem) (d : Nat) :
    callAt p d m (q.c.fn (q.nm ++ "_GetBit")) [] = .ok (m, some (.u32 q.bit.toUInt32)) :=
  callAt_ret_read hlk rfl rfl rfl d

end Amcc.Gen.Pmask
