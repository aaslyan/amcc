import Amcc.Gen.Bitfld
import Amcc.Gen.Calls
import Amcc.Logic.Ex

/-!
# `Bitfld`: `Get` reads the run, `Set` replaces it alone (card `tier3-small`)

A `Bitfld` (`Amcc/Gen/Bitfld.lean`) is `w` bits at `off` inside an integer
source field `src` of its owner. On the source's value `s` (a `Nat` below
`2^bits`):

* `getN s = (s / 2^off) % 2^w`, the run;
* `setN s r`, the bits of `s` outside the run and `r % 2^w` inside it.

The laws (`getN_setN`, `setN_getN`, `getN_setN_apart`, `setN_lt`) say that
this is a field: what `Set` writes `Get` reads, writing what was read
changes nothing, and a run apart from this one is left as it was. The call
specifications (`get_spec`, `set_spec`, `get_set`) say the emitted C
computes them: `ofN t n` is the value of scalar type `t` for `n` (wrapped
to the type; `bool` is `n ≠ 0`), and the bitfield's value is a value of its
own type within its range (`fbits`: `1` for a `bool`).
-/

namespace Amcc.Gen.Bitfld

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

variable (b : Bf)

/-- What the checker guarantees of a `Bitfld`: an unsigned source, a
non-empty run inside it. Decided per field. -/
def Bf.Valid : Prop := b.st ≠ .bool ∧ 0 < b.w ∧ b.off + b.w ≤ b.bits

instance : Decidable b.Valid := by unfold Bf.Valid; infer_instance

/-! ## The run, on numbers -/

/-- The run's value. -/
def getN (s : Nat) : Nat := (s / 2 ^ b.off) % 2 ^ b.w
/-- The source with the run replaced by `r`'s low bits. -/
def setN (s r : Nat) : Nat := (s &&& b.keep) ||| (r % 2 ^ b.w * 2 ^ b.off)

/-- The bits `keep` holds: those of the source outside the run. -/
theorem testBit_keep (hf : b.off + b.w ≤ b.bits) (i : Nat) :
    b.keep.testBit i = (decide (i < b.bits) && !(decide (b.off ≤ i) && decide (i - b.off < b.w))) := by
  simp only [Bf.keep, Bf.mask, Bf.pw, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mul_two_pow]
  by_cases h1 : i < b.bits <;> by_cases h2 : b.off ≤ i <;> by_cases h3 : i - b.off < b.w <;> simp only [h1, h2, h3, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_true,
    Bool.not_false, Bool.xor_true, Bool.xor_false] <;> omega

/-- **What `Set` writes `Get` reads.** -/
theorem getN_setN {s r : Nat} (hf : b.off + b.w ≤ b.bits) : getN b (setN b s r) = r % 2 ^ b.w := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [getN, setN, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_and,
    testBit_keep b hf, Nat.testBit_mul_two_pow]
  by_cases h : i < b.w <;> simp [h] <;> (try omega)

/-- **Writing what was read** changes nothing. -/
theorem setN_getN {s : Nat} (hf : b.off + b.w ≤ b.bits) (hs : s < 2 ^ b.bits) : setN b s (getN b s) = s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [getN, setN, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_and,
    testBit_keep b hf, Nat.testBit_mul_two_pow, Nat.mod_mod]
  by_cases h1 : i < b.bits
  · by_cases h2 : b.off ≤ i <;> by_cases h3 : i - b.off < b.w <;> simp [h1, h2, h3]
  · have : s.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, this]
    intro h2 h3; omega


/-! ## The scalars -/

/-- The value of scalar type `t` for `n` (wrapped; `bool`: `n ≠ 0`). -/
def ofN : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

/-- A bitfield value's range: its type's width, `1` for a `bool`. -/
def fbits : ScalarTy → Nat
  | .bool => 1
  | t => Dmmeta.bitfldBits t

theorem band_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) : evalBin .band (ofN t a) (ofN t c) = .ok (ofN t (a &&& c)) := by
  have hac : a &&& c < 2 ^ Dmmeta.bitfldBits t := Nat.lt_of_le_of_lt Nat.and_le_left ha
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc hac <;> simp only [evalBin, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp; simp [UInt8.toNat_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · apply UInt32.toNat_inj.mp; simp [UInt32.toNat_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_and, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · exact absurd rfl ht

theorem bor_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) : evalBin .bor (ofN t a) (ofN t c) = .ok (ofN t (a ||| c)) := by
  have hac : a ||| c < 2 ^ Dmmeta.bitfldBits t := Nat.or_lt_two_pow ha hc
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc hac <;> simp only [evalBin, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp; simp [UInt8.toNat_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · apply UInt32.toNat_inj.mp; simp [UInt32.toNat_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_or, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · exact absurd rfl ht

theorem mul_ofN {t : ScalarTy} (ht : t ≠ .bool) (a c : Nat) :
    evalBin .mul (ofN t a) (ofN t c) = .ok (ofN t (a * c)) := by
  cases t <;> simp only [evalBin, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp; simp [UInt8.toNat_mul, Nat.mul_mod]
  · apply UInt32.toNat_inj.mp; simp [UInt32.toNat_mul, Nat.mul_mod]
  · apply UInt64.toNat_inj.mp; simp [UInt64.toNat_mul, Nat.mul_mod]
  · exact absurd rfl ht

theorem div_ofN {t : ScalarTy} (ht : t ≠ .bool) {a c : Nat} (ha : a < 2 ^ Dmmeta.bitfldBits t)
    (hc : c < 2 ^ Dmmeta.bitfldBits t) (h0 : 0 < c) : evalBin .div (ofN t a) (ofN t c) = .ok (ofN t (a / c)) := by
  have hac : a / c < 2 ^ Dmmeta.bitfldBits t := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  cases t <;> simp only [Dmmeta.bitfldBits] at ha hc hac <;> simp only [evalBin, evalDivMod, ofN]
  · rw [if_neg (by intro h; have := congrArg UInt8.toNat h; simp [Nat.mod_eq_of_lt hc] at this; omega)]
    simp only [if_true, Except.ok.injEq, Value.u8.injEq]
    apply UInt8.toNat_inj.mp; simp [UInt8.toNat_div, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · rw [if_neg (by intro h; have := congrArg UInt32.toNat h; simp [Nat.mod_eq_of_lt hc] at this; omega)]
    simp only [if_true, Except.ok.injEq, Value.u32.injEq]
    apply UInt32.toNat_inj.mp; simp [UInt32.toNat_div, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · rw [if_neg (by intro h; have := congrArg UInt64.toNat h; simp [Nat.mod_eq_of_lt hc] at this; omega)]
    simp only [if_true, Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_div, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac]
  · exact absurd rfl ht

/-- A cast between the scalars, on a value within the source's range. -/
theorem cast_ofN {s : ScalarTy} (t : ScalarTy) {a : Nat} (ha : a < 2 ^ fbits s) :
    evalCast t (ofN s a) = .ok (ofN t a) := by
  cases s <;> cases t <;> simp only [fbits, Dmmeta.bitfldBits] at ha <;>
    simp only [evalCast, ofN, Except.ok.injEq, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq, Value.bool.injEq]
  all_goals first
    | (rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; rw [← UInt8.toNat_inj]; simp [Nat.mod_eq_of_lt ha]; done)
    | (rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; rw [← UInt32.toNat_inj]; simp [Nat.mod_eq_of_lt ha]; done)
    | (rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]; rw [← UInt64.toNat_inj]; simp [Nat.mod_eq_of_lt ha]; done)
    | (have h2 : a = 0 ∨ a = 1 := by omega
       rcases h2 with rfl | rfl <;> rfl)
    | (apply UInt8.toNat_inj.mp; simp; omega)
    | (apply UInt32.toNat_inj.mp; simp; omega)
    | (apply UInt64.toNat_inj.mp; simp; omega)
    | (apply UInt8.toNat_inj.mp; simp; done)
    | (apply UInt32.toNat_inj.mp; simp; done)

/-- A value wraps to its type. -/
theorem ofN_mod {t : ScalarTy} (ht : t ≠ .bool) (a : Nat) : ofN t a = ofN t (a % 2 ^ Dmmeta.bitfldBits t) := by
  cases t <;> simp only [ofN, Dmmeta.bitfldBits, Value.u8.injEq, Value.u32.injEq, Value.u64.injEq]
  · apply UInt8.toNat_inj.mp; simp
  · apply UInt32.toNat_inj.mp; simp
  · apply UInt64.toNat_inj.mp; simp
  · exact absurd rfl ht

theorem ev_litOf {σ : CSubset.Store} {t : ScalarTy} (ht : t ≠ .bool) (n : Nat) :
    evalExpr σ (litOf t n) = .ok (ofN t n) := by
  cases t
  · rfl
  · rfl
  · rfl
  · exact absurd rfl ht

/-! ## More laws -/

/-- What `Set` leaves is a value of the source's width. -/
theorem setN_lt {s r : Nat} (hf : b.off + b.w ≤ b.bits) (hs : s < 2 ^ b.bits) : setN b s r < 2 ^ b.bits := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp only [setN, Nat.testBit_or, Nat.testBit_and, testBit_keep b hf, Nat.testBit_mul_two_pow,
    Nat.testBit_mod_two_pow]
  have h1 : ¬ i < b.bits := by omega
  simp only [h1, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
  by_cases h2 : b.off ≤ i <;> by_cases h3 : i - b.off < b.w <;> simp [h2, h3] <;> omega

/-- **A run apart from this one** reads the same after `Set`. -/
theorem getN_setN_apart (b' : Bf) {s r : Nat} (hf : b.off + b.w ≤ b.bits) (hf' : b'.off + b'.w ≤ b.bits)
    (hap : b.off + b.w ≤ b'.off ∨ b'.off + b'.w ≤ b.off) : getN b' (setN b s r) = getN b' s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [getN, setN, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_and,
    testBit_keep b hf, Nat.testBit_mul_two_pow]
  by_cases h : i < b'.w
  · have h1 : i + b'.off < b.bits := by omega
    have h4 : ¬ (b.off ≤ i + b'.off ∧ i + b'.off - b.off < b.w) := by omega
    by_cases h2 : b.off ≤ i + b'.off <;> by_cases h3 : i + b'.off - b.off < b.w <;> simp [h, h1, h2, h3] <;> omega
  · simp [h]

/-! ## The call specifications -/

theorem ev_castB {m : Mem} {loc : Env} {t : ScalarTy} {a : Expr} {va : Value}
    (ha : evalExpr (m.toStore loc) a = .ok va) :
    evalExpr (m.toStore loc) (.cast t a) = evalCast t va := by
  simp only [evalExpr, ha, bind, Except.bind]

theorem glob_src {m : Mem} {o : Path} {w : Value} (hown : OwnerAt b.c o) (hw : rdP m o b.src = some w) :
    ∀ g, b.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
  intro g hg
  have h := hown
  unfold OwnerAt at h; rw [hg] at h; subst h
  exact glob_of_rdP hw

theorem bits_pos (hv : b.Valid) : fbits b.st = b.bits := by
  obtain ⟨hst, -, -⟩ := hv
  unfold fbits Bf.bits; cases h : b.st <;> simp_all

/-- **`Get()`**: the run of the source field; memory unchanged. -/
theorem get_spec {p : Program} (hv : b.Valid) (hlk : lookupFun p (b.c.fn "Get") = .ok (getDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.bits)
    (hr : rdP m o b.src = some (ofN b.st s)) (d : Nat) :
    callAt p d m (b.c.fn "Get") (argsV b.c o) = .ok (m, some (ofN b.ft (getN b s))) := by
  obtain ⟨hst, hw, hf⟩ := hv
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := b.c) hown (glob_src b hown hr) (op := "Get")
    (r := some (.scalar b.ft))
    (body := [ret (.cast b.ft (.bin .band (.bin .div (.rd b.srcL) (litOf b.st b.pw)) (litOf b.st b.mask)))]) rfl
  refine callAt_ret_read hlk hfr rfl ?_ d
  have hB : (2 : Nat) ^ b.off < 2 ^ b.bits := Nat.pow_lt_pow_right (by decide) (by omega)
  have hM : b.mask < 2 ^ b.bits := by
    have : 2 ^ b.w ≤ 2 ^ b.bits := Nat.pow_le_pow_right (by decide) (by omega)
    unfold Bf.mask; omega
  have hd := div_ofN hst hs hB (Nat.two_pow_pos _)
  have hdl : s / 2 ^ b.off < 2 ^ b.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs
  have ha := band_ofN hst hdl hM
  have hal : s / 2 ^ b.off &&& b.mask < 2 ^ b.bits := Nat.lt_of_le_of_lt Nat.and_le_right hM
  refine (ev_castB (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr)
    (ev_litOf hst _) hd) (ev_litOf hst _) ha)).trans ?_
  rw [cast_ofN _ (by rw [bits_pos b ⟨hst, hw, hf⟩]; exact hal)]
  simp only [getN, Bf.mask, Nat.and_two_pow_sub_one_eq_mod]

/-- **`Set(r)`**: the source field now holds `setN s r`; nothing else is written. -/
theorem set_spec {p : Program} (hv : b.Valid) (hlk : lookupFun p (b.c.fn "Set") = .ok (setDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.bits)
    (hr : rdP m o b.src = some (ofN b.st s)) {r : Nat} (hrr : r < 2 ^ fbits b.ft) (d : Nat) :
    callAt p d m (b.c.fn "Set") (argsV b.c o ++ [ofN b.ft r]) =
      .ok (wrP m o b.src (ofN b.st (setN b s r)), none) := by
  obtain ⟨hst, hw, hf⟩ := hv
  have hfr : buildFrame m (setDef b) (argsV b.c o ++ [ofN b.ft r]) =
      .ok (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] []) :=
    frame_fnP (ps := [("rhs", .scalar b.ft)]) (vs := [ofN b.ft r]) (ls := []) (op := "Set") (r := none)
      hown (glob_src b hown hr) rfl (by simp) rfl
  have hpar : (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] []).get? "parent" = some (.ptr o) := by
    frame_get hown
  have hrhs : (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] []).get? "rhs" = some (ofN b.ft r) := by
    frame_get hown
  have hW : (2 : Nat) ^ b.w ≤ 2 ^ b.bits := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : b.mask < 2 ^ b.bits := by unfold Bf.mask; omega
  have hK : b.keep < 2 ^ b.bits := by
    apply Nat.lt_pow_two_of_testBit; intro i hi
    rw [testBit_keep b hf]; simp; omega
  have hcast : evalCast b.st (ofN b.ft r) = .ok (ofN b.st (r % 2 ^ b.bits)) := by
    rw [cast_ofN _ hrr, ofN_mod hst]; rfl
  have hrm : r % 2 ^ b.bits < 2 ^ b.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hand : r % 2 ^ b.bits &&& b.mask = r % 2 ^ b.w := by
    rw [Bf.mask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : b.w ≤ b.bits))]
  have hsk : s &&& b.keep < 2 ^ b.bits := Nat.lt_of_le_of_lt Nat.and_le_left hs
  have hrp : r % 2 ^ b.w * 2 ^ b.off < 2 ^ b.bits := by
    have h1 : r % 2 ^ b.w < 2 ^ b.w := Nat.mod_lt _ (Nat.two_pow_pos _)
    calc r % 2 ^ b.w * 2 ^ b.off < 2 ^ b.w * 2 ^ b.off :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (b.w + b.off) := (Nat.pow_add 2 b.w b.off).symm
      _ ≤ 2 ^ b.bits := Nat.pow_le_pow_right (by decide) (by omega)
  have he : evalExpr ((m.toStore (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] [])))
      (.bin .bor (.bin .band (.rd b.srcL) (litOf b.st b.keep))
        (.bin .mul (.bin .band (.cast b.st (rv "rhs")) (litOf b.st b.mask)) (litOf b.st b.pw))) =
      .ok (ofN b.st (setN b s r)) := by
    refine ev_bin_ok (by decide) (by decide)
      (ev_bin_ok (by decide) (by decide) (ev_pq hpar hr) (ev_litOf hst _) (band_ofN hst hs hK))
      (ev_bin_ok (by decide) (by decide)
        (ev_bin_ok (by decide) (by decide) ((ev_castB (ev_var hrhs)).trans hcast) (ev_litOf hst _)
          (band_ofN hst hrm hM))
        (ev_litOf hst _) (mul_ofN hst _ _)) ?_
    rw [hand]
    exact bor_ofN hst hsk hrp
  have hx : ∀ cc, execAt p cc (setDef b).body (m.toStore (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] [])) =
      .ok ((wrP m o b.src (ofN b.st (setN b s r))).toStore (frameOf b.c o [("rhs", .scalar b.ft)] [ofN b.ft r] []),
        .normal) := fun cc =>
    x_set_pq hpar hr he
  simp only [callAt, hlk, hfr, execStmt_of_forall hx d, bind, Except.bind]
  rfl

/-- `Set`'s footprint: the source field alone. -/
theorem set_writes (m : Mem) (o : Path) (v : Value) :
    PWrites (· = fldPath o b.src) m (wrP m o b.src v) :=
  (PWrites.refl (· = fldPath o b.src) m).wrP (q := o) (f := b.src) rfl v

/-- **`Get` after `Set(r)`** returns `r`'s low `w` bits. -/
theorem get_set {p : Program} (hv : b.Valid) (hlk : lookupFun p (b.c.fn "Get") = .ok (getDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.bits)
    (hr : rdP m o b.src = some (ofN b.st s)) (r : Nat) (d : Nat) :
    callAt p d (wrP m o b.src (ofN b.st (setN b s r))) (b.c.fn "Get") (argsV b.c o) =
      .ok (wrP m o b.src (ofN b.st (setN b s r)), some (ofN b.ft (r % 2 ^ b.w))) := by
  rw [← getN_setN b (s := s) (r := r) hv.2.2]
  exact get_spec b hv hlk hown (setN_lt b hv.2.2 hs) (rdP_wrP_self (by rw [hr]; rfl) _) d

end Amcc.Gen.Bitfld
