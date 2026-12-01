import Valloc.C.Sem
import Valloc.Refine.Bits

/-!
# The semantics' operators, one lemma each

So symbolic execution rewrites `binop` without unfolding its match.
-/

namespace Valloc.C

variable {st : St} {w : W} {x y : Nat}

@[simp] theorem binop_add : binop st .add (.int w x) (.int w y) = .ok (.int w (mask w (x + y))) := by
  cases w <;> rfl
theorem binop_add64_lt (h : x + y < 18446744073709551616) :
    binop st .add (.int .w64 x) (.int .w64 y) = .ok (.int .w64 (x + y)) := by
  rw [binop_add]; simp only [mask, W.bits]; rw [Nat.mod_eq_of_lt (by simpa using h)]
@[simp] theorem binop_sub32 :
    binop st .sub (.int .w32 x) (.int .w32 y) = .ok (.int .w32 ((x + 4294967296 - y) % 4294967296)) := by
  simp only [binop, if_pos, mask, W.bits]
@[simp] theorem binop_sub64 : binop st .sub (.int .w64 x) (.int .w64 y) =
    .ok (.int .w64 ((x + 18446744073709551616 - y) % 18446744073709551616)) := by
  simp only [binop, if_pos, mask, W.bits]
theorem binop_sub64_le (h : y ≤ x) (hx : x < 18446744073709551616) :
    binop st .sub (.int .w64 x) (.int .w64 y) = .ok (.int .w64 (x - y)) := by
  rw [binop_sub64]; congr 2; omega
theorem binop_sub32_le (h : y ≤ x) (hx : x < 4294967296) :
    binop st .sub (.int .w32 x) (.int .w32 y) = .ok (.int .w32 (x - y)) := by
  rw [binop_sub32]; congr 2; omega
@[simp] theorem binop_mul : binop st .mul (.int w x) (.int w y) = .ok (.int w (mask w (x * y))) := by
  cases w <;> rfl
@[simp] theorem binop_div (hy : y ≠ 0) : binop st .div (.int w x) (.int w y) = .ok (.int w (x / y)) := by
  cases w <;> simp [binop, hy]
@[simp] theorem binop_mod (hy : y ≠ 0) : binop st .mod (.int w x) (.int w y) = .ok (.int w (x % y)) := by
  cases w <;> simp [binop, hy]
@[simp] theorem binop_band : binop st .band (.int w x) (.int w y) = .ok (.int w (x &&& y)) := by
  cases w <;> rfl
@[simp] theorem binop_bor : binop st .bor (.int w x) (.int w y) = .ok (.int w (x ||| y)) := by
  cases w <;> rfl
theorem binop_add32_lt (h : x + y < 4294967296) :
    binop st .add (.int .w32 x) (.int .w32 y) = .ok (.int .w32 (x + y)) := by
  rw [binop_add]; simp only [mask, W.bits]; rw [Nat.mod_eq_of_lt (by simpa using h)]
theorem binop_mul64_lt (h : x * y < 18446744073709551616) :
    binop st .mul (.int .w64 x) (.int .w64 y) = .ok (.int .w64 (x * y)) := by
  rw [binop_mul]; simp only [mask, W.bits]; rw [Nat.mod_eq_of_lt (by simpa using h)]
theorem binop_mul32_lt (h : x * y < 4294967296) :
    binop st .mul (.int .w32 x) (.int .w32 y) = .ok (.int .w32 (x * y)) := by
  rw [binop_mul]; simp only [mask, W.bits]; rw [Nat.mod_eq_of_lt (by simpa using h)]
@[simp] theorem binop_bxor : binop st .bxor (.int w x) (.int w y) = .ok (.int w (x ^^^ y)) := by
  cases w <;> rfl
theorem binop_shl32 {w' : W} (hy : y < 32) :
    binop st .shl (.int .w32 x) (.int w' y) = .ok (.int .w32 ((x <<< y) % 4294967296)) := by
  cases w' <;> simp [binop, W.bits, mask, hy]
theorem binop_shl64 {w' : W} (hy : y < 64) :
    binop st .shl (.int .w64 x) (.int w' y) = .ok (.int .w64 ((x <<< y) % 18446744073709551616)) := by
  cases w' <;> simp [binop, W.bits, mask, hy]
theorem binop_shr32 {w' : W} (hy : y < 32) :
    binop st .shr (.int .w32 x) (.int w' y) = .ok (.int .w32 (x >>> y)) := by
  cases w' <;> simp [binop, W.bits, hy]
theorem binop_shr64 {w' : W} (hy : y < 64) :
    binop st .shr (.int .w64 x) (.int w' y) = .ok (.int .w64 (x >>> y)) := by
  cases w' <;> simp [binop, W.bits, hy]
@[simp] theorem binop_lt : binop st .lt (.int w x) (.int w y) = .ok (boolVal (decide (x < y))) := by
  cases w <;> rfl
@[simp] theorem binop_le : binop st .le (.int w x) (.int w y) = .ok (boolVal (decide (x ≤ y))) := by
  cases w <;> rfl
@[simp] theorem binop_gt : binop st .gt (.int w x) (.int w y) = .ok (boolVal (decide (y < x))) := by
  cases w <;> rfl
@[simp] theorem binop_ge : binop st .ge (.int w x) (.int w y) = .ok (boolVal (decide (y ≤ x))) := by
  cases w <;> rfl
@[simp] theorem binop_eq : binop st .eq (.int w x) (.int w y) = .ok (boolVal (decide (x = y))) := by
  cases w <;> rfl
@[simp] theorem binop_ne : binop st .ne (.int w x) (.int w y) = .ok (boolVal (decide (x ≠ y))) := by
  cases w <;> rfl

@[simp] theorem binop_eq_ptr_null {r o : Nat} : binop st .eq (.ptr r o) .null = .ok (boolVal false) := rfl
@[simp] theorem binop_ne_ptr_null {r o : Nat} : binop st .ne (.ptr r o) .null = .ok (boolVal true) := rfl
@[simp] theorem binop_eq_null_null : binop st .eq .null .null = .ok (boolVal true) := rfl
@[simp] theorem binop_ne_null_null : binop st .ne .null .null = .ok (boolVal false) := rfl
@[simp] theorem binop_eq_null_ptr {r o : Nat} : binop st .eq .null (.ptr r o) = .ok (boolVal false) := rfl
@[simp] theorem binop_ne_null_ptr {r o : Nat} : binop st .ne .null (.ptr r o) = .ok (boolVal true) := rfl
@[simp] theorem binop_eq_ptr_same {r o o' : Nat} :
    binop st .eq (.ptr r o) (.ptr r o') = .ok (boolVal (decide (o = o'))) := by simp [binop]
@[simp] theorem binop_ne_ptr_same {r o o' : Nat} :
    binop st .ne (.ptr r o) (.ptr r o') = .ok (boolVal (decide (o ≠ o'))) := by simp [binop]
theorem binop_eq_ptr_diff {r r' o o' : Nat} (h : r ≠ r') (h1 : st.wordOk r o = true)
    (h2 : st.wordOk r' o' = true) : binop st .eq (.ptr r o) (.ptr r' o') = .ok (boolVal false) := by
  simp [binop, h, h1, h2]
@[simp] theorem binop_ne_fn_null {f : String} : binop st .ne (.fn f) .null = .ok (boolVal true) := rfl
@[simp] theorem binop_ne_ext_null {k : Nat} : binop st .ne (.ext k) .null = .ok (boolVal true) := rfl

@[simp] theorem unop_bnot32 : unop .bnot (.int .w32 x) = .ok (.int .w32 (4294967295 - x)) := rfl
@[simp] theorem unop_bnot64 : unop .bnot (.int .w64 x) = .ok (.int .w64 (18446744073709551615 - x)) := rfl
@[simp] theorem unop_lnot : unop .lnot (.int w x) = .ok (boolVal (decide (x = 0))) := rfl

@[simp] theorem truthy_bool (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> rfl
@[simp] theorem truthy_int : truthy (.int w x) = .ok (x != 0) := rfl

@[simp] theorem W.bits_32 : W.w32.bits = 32 := rfl
@[simp] theorem W.bits_64 : W.w64.bits = 64 := rfl
@[simp] theorem mask_32 : mask .w32 x = x % 4294967296 := rfl
@[simp] theorem mask_64 : mask .w64 x = x % 18446744073709551616 := rfl

@[simp] theorem Env.set_same {e : Env} {x : String} {v : Val} : (e.set x v) x = v := by simp [Env.set]
theorem Env.set_other {e : Env} {x y : String} {v : Val} (h : y ≠ x) : (e.set x v) y = e y := by
  simp [Env.set, h]

theorem ite_beq_ub_ok {n : Nat} {α : Type} {v : α} (h : n ≠ 0) :
    (if (n == 0) = true then (Res.ub : Res α) else Res.ok v) = Res.ok v := by
  simp [h]

end Valloc.C

namespace Valloc.C

/-! ## Header-word arithmetic, for symbolic execution -/

theorem binop_band_hdr {st : St} {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4) :
    binop st .band (.int .w64 (s + f)) (.int .w64 g) = .ok (.int .w64 (f &&& g)) := by
  rw [binop_band]; congr 2
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  have e : s + f = 2 ^ 2 * (s / 4) ||| f := by
    rw [← Nat.two_pow_add_eq_or_of_lt (by simpa using hf)]; omega
  rw [e, Nat.testBit_or]
  by_cases hi : i < 2
  · have : (2 ^ 2 * (s / 4)).testBit i = false := by rw [Nat.testBit_two_pow_mul]; simp; omega
    rw [this, Bool.false_or]
  · have : g.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg
      (by have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 2 ≤ i by omega); simpa using this))
    simp [this]

theorem binop_band_7 {st : St} {x : Nat} :
    binop st .band (.int .w64 x) (.int .w64 7) = .ok (.int .w64 (x % 8)) := by
  rw [binop_band]; congr 2; exact Nat.and_two_pow_sub_one_eq_mod x 3

theorem binop_band_compl7 {st : St} {x : Nat} (hx : x < 2 ^ 64) :
    binop st .band (.int .w64 x) (.int .w64 (18446744073709551615 - 7)) = .ok (.int .w64 (x / 8 * 8)) := by
  rw [binop_band]; congr 2; exact Valloc.Refine.and_compl_low (k := 3) hx (by omega)

theorem binop_band_flags {st : St} {s f : Nat} (hs : s % 4 = 0) (hf : f < 4) :
    binop st .band (.int .w64 (s + f)) (.int .w64 3) = .ok (.int .w64 f) := by
  rw [binop_band_hdr hs hf (by omega)]; congr 2
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 2) (by simpa using hf)

theorem binop_bor_hdr {st : St} {s f g : Nat} (hs : s % 4 = 0) (hf : f < 4) (hg : g < 4) :
    binop st .bor (.int .w64 (s + f)) (.int .w64 g) = .ok (.int .w64 (s + (f ||| g))) := by
  rw [binop_bor]; congr 2
  have hfg : f ||| g < 4 := Nat.or_lt_two_pow (n := 2) (by simpa using hf) (by simpa using hg)
  have e1 : s + f = 2 ^ 2 * (s / 4) ||| f := by
    rw [← Nat.two_pow_add_eq_or_of_lt (by simpa using hf)]; omega
  have e2 : s + (f ||| g) = 2 ^ 2 * (s / 4) ||| (f ||| g) := by
    rw [← Nat.two_pow_add_eq_or_of_lt (by simpa using hfg)]; omega
  rw [e1, e2, Nat.or_assoc]

theorem binop_bor_low {st : St} {s f : Nat} (hs : s % 4 = 0) (hf : f < 4) :
    binop st .bor (.int .w64 s) (.int .w64 f) = .ok (.int .w64 (s + f)) := by
  rw [binop_bor]; congr 2
  rw [show s = 2 ^ 2 * (s / 4) by omega, Nat.two_pow_add_eq_or_of_lt (by simpa using hf)]

end Valloc.C
