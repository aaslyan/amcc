import Amcc.CSubset.Wf
import Amcc.CSubset.AllocClosure
import Amcc.Gen.BitsetProof

/-!
# A 64-bit bit-scan and mask library (card `csubset-shl`)

Fixed CSubset functions over unsigned words, written once and emitted into any
program that calls them (`withLib`):

* `uint32_t amcc_ctz64(uint64_t x)` — index of the lowest set bit (`64` for `0`);
* `uint32_t amcc_fls64(uint64_t x)` — one past the highest set bit (`0` for `0`);
* `uint64_t amcc_pow2_64(uint32_t k)` — `2^k`, precondition `k < 64`;
* `uint64_t amcc_mask_hi64(uint32_t n)` — top `n` bits set, precondition `n ≤ 64`.

No loops, no memory accesses, no allocations, no calls. Here: the CSubset
functions, the pure model `ctzN` (alongside `Bitset.supN` for `fls64`), and the
bit-level requirement laws (`ctzN_zero`, `ctzN_lt`, `testBit_ctzN`,
`ctzN_least`). The call specifications are in `Amcc/Gen/BitLibProof.lean`.
-/

namespace Amcc.Gen.BitLib

open CSubset

private def rv (x : Ident) : Expr := .rd (.var x)
private def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e

/-! ## The functions -/

/-- One halving step of `amcc_ctz64`: if the low `k` bits of `v` are zero,
advance `n` by `k` and shift `v` right by `k` (skipped at the last step `k = 1`). -/
def ctzStep (k : Nat) (mask : UInt64) (shiftV : Bool) : Stmt :=
  let body :=
    if shiftV then
      Stmt.block [
        setv "n" (.bin .add (rv "n") (.lit (.u32 (UInt32.ofNat k)))),
        setv "v" (.bin .shr (rv "v") (.lit (.u64 (UInt64.ofNat k))))]
    else
      setv "n" (.bin .add (rv "n") (.lit (.u32 (UInt32.ofNat k))))
  .cond (.bin .eq (.bin .band (rv "v") (.lit (.u64 mask))) (.lit (.u64 0))) body .skip

def ctz64Body : List Stmt := [
  .cond (.bin .eq (rv "x") (.lit (.u64 0))) (.ret (some (.lit (.u32 64)))) .skip,
  ctzStep 32 0x00000000FFFFFFFF true,
  ctzStep 16 0x000000000000FFFF true,
  ctzStep 8  0x00000000000000FF true,
  ctzStep 4  0x000000000000000F true,
  ctzStep 2  0x0000000000000003 true,
  ctzStep 1  0x0000000000000001 false,
  .ret (some (rv "n"))]

/-- `uint32_t amcc_ctz64(uint64_t x)`: index of the lowest set bit; `64` when `x = 0`. -/
def ctz64Def : FunDef :=
  { name := "amcc_ctz64", params := [("x", .scalar .u64)], ret := some (.scalar .u32),
    locals := [{ name := "v", ty := .scalar .u64, init := rv "x" },
               LocalDef.zeroed "n" .u32],
    body := Stmt.block ctz64Body }

/-- One halving step of `amcc_fls64`: if `v >> k != 0`, advance `n` by `k`
and shift `v` right by `k` (skipped at the last step `k = 1`). -/
def flsStep (k : Nat) (shiftV : Bool) : Stmt :=
  let body :=
    if shiftV then
      Stmt.block [
        setv "n" (.bin .add (rv "n") (.lit (.u32 (UInt32.ofNat k)))),
        setv "v" (.bin .shr (rv "v") (.lit (.u64 (UInt64.ofNat k))))]
    else
      setv "n" (.bin .add (rv "n") (.lit (.u32 (UInt32.ofNat k))))
  .cond (.bin .ne (.bin .shr (rv "v") (.lit (.u64 (UInt64.ofNat k)))) (.lit (.u64 0))) body .skip

def fls64Body : List Stmt := [
  .cond (.bin .eq (rv "x") (.lit (.u64 0))) (.ret (some (.lit (.u32 0)))) .skip,
  flsStep 32 true,
  flsStep 16 true,
  flsStep 8  true,
  flsStep 4  true,
  flsStep 2  true,
  flsStep 1  false,
  .ret (some (.bin .add (rv "n") (.lit (.u32 1))))]

/-- `uint32_t amcc_fls64(uint64_t x)`: one past the highest set bit; `0` when `x = 0`. -/
def fls64Def : FunDef :=
  { name := "amcc_fls64", params := [("x", .scalar .u64)], ret := some (.scalar .u32),
    locals := [{ name := "v", ty := .scalar .u64, init := rv "x" },
               LocalDef.zeroed "n" .u32],
    body := Stmt.block fls64Body }

def pow2Body : List Stmt := [
  .ret (some (.bin .shl (.lit (.u64 1)) (.cast .u64 (rv "k"))))]

/-- `uint64_t amcc_pow2_64(uint32_t k)`: `2^k` (precondition `k < 64`). -/
def pow2Def : FunDef :=
  { name := "amcc_pow2_64", params := [("k", .scalar .u32)], ret := some (.scalar .u64),
    locals := [], body := Stmt.block pow2Body }

def maskHiBody : List Stmt := [
  .cond (.bin .eq (rv "n") (.lit (.u32 0))) (.ret (some (.lit (.u64 0)))) .skip,
  .ret (some (.bin .shl (.lit (.u64 0xFFFFFFFFFFFFFFFF))
    (.cast .u64 (.bin .sub (.lit (.u32 64)) (rv "n")))))]

/-- `uint64_t amcc_mask_hi64(uint32_t n)`: top `n` bits set (precondition `n ≤ 64`). -/
def maskHiDef : FunDef :=
  { name := "amcc_mask_hi64", params := [("n", .scalar .u32)], ret := some (.scalar .u64),
    locals := [], body := Stmt.block maskHiBody }

/-- The bit library functions. -/
def defs : List FunDef := [ctz64Def, fls64Def, pow2Def, maskHiDef]

/-- **`p` with the bit library functions it calls and does not define**, prepended
so each callee is declared before its callers. -/
def withLib (p : Program) : Program :=
  let called := p.funs.flatMap (·.body.callees)
  { p with funs := defs.filter (fun d =>
      called.contains d.name && !(p.funs.any (·.name == d.name))) ++ p.funs }

/-- checked by: `lake build` -/
example : Wf.check { structs := [], globals := [], funs := defs } = [] := rfl

/-! ## Pure model and requirement laws -/

/-- Number of trailing zero bits of `x` below width `k`; returns `k` when `x % 2^k = 0`. -/
def ctzLo (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if x.testBit 0 then 0 else ctzLo (x / 2) k + 1

/-- Index of the lowest set bit of a 64-bit word `x`; `64` when `x % 2^64 = 0`. -/
def ctzN (x : Nat) : Nat := ctzLo x 64

/-- Top `n` bits of a 64-bit word (`2^64 - 2^(64 - n)`). -/
def maskHiN (n : Nat) : Nat := 2 ^ 64 - 2 ^ (64 - n)

theorem ctzLo_zero (k : Nat) : ctzLo 0 k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ctzLo, ih]

theorem ctzLo_le (x k : Nat) : ctzLo x k ≤ k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [ctzLo]
    split
    · omega
    · have := ih (x / 2); omega

theorem nat_mod_mul (x a b : Nat) : x % (a * b) = x % a + a * ((x / a) % b) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp only [Nat.mul_zero, Nat.mod_zero]
      have := Nat.div_add_mod x a; omega
    · have h1 := Nat.div_add_mod x a
      have h2 := Nat.div_add_mod (x / a) b
      have hmod_a : x % a < a := Nat.mod_lt x (Nat.pos_of_ne_zero ha)
      have hmod_b : x / a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
      have hmul : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a hmod_b
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hlt : x % a + a * (x / a % b) < a * b := by omega
      have hdecomp : x = a * b * ((x / a) / b) + (x % a + a * (x / a % b)) := by
        have h3 : a * (x / a) = a * (b * (x / a / b)) + a * (x / a % b) := by
          rw [← Nat.mul_add, h2]
        rw [Nat.mul_assoc]; omega
      conv => lhs; rw [hdecomp]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem ctzLo_eq_iff (x k : Nat) : ctzLo x k = k ↔ x % 2 ^ k = 0 := by
  induction k generalizing x with
  | zero => simp [ctzLo, Nat.mod_one]
  | succ k ih =>
    simp only [ctzLo, Nat.testBit_zero]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : x % (2 * 2 ^ k) = x % 2 + 2 * ((x / 2) % 2 ^ k) := nat_mod_mul x 2 (2 ^ k)
    by_cases h0 : x % 2 = 1
    · rw [if_pos (by simp [h0])]
      constructor
      · intro h; omega
      · intro h; rw [hpow, hmod, h0] at h; omega
    · have h1 : x % 2 = 0 := by omega
      rw [if_neg (by simp [h0])]
      have := ih (x / 2)
      rw [hpow, hmod, h1]
      omega

theorem ctzLo_lt {x k : Nat} (h : x % 2 ^ k ≠ 0) : ctzLo x k < k := by
  have hle := ctzLo_le x k
  have hne : ctzLo x k ≠ k := fun heq => h ((ctzLo_eq_iff x k).mp heq)
  omega

theorem testBit_ctzLo {x k : Nat} (h : x % 2 ^ k ≠ 0) : x.testBit (ctzLo x k) = true := by
  induction k generalizing x with
  | zero => exact absurd (Nat.mod_one x) h
  | succ k ih =>
    simp only [ctzLo]
    by_cases h0 : x.testBit 0 = true
    · rw [if_pos h0]; exact h0
    · rw [if_neg h0]
      have h1 : x % 2 = 0 := by
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h0; omega
      have hdiv : (x / 2) % 2 ^ k ≠ 0 := by
        intro hd
        apply h
        rw [Nat.pow_succ, Nat.mul_comm, nat_mod_mul, h1, hd]
      have := ih hdiv
      rw [Nat.testBit_succ]
      exact this

theorem ctzLo_least {x k j : Nat} (hj : j < ctzLo x k) : x.testBit j = false := by
  induction k generalizing x j with
  | zero => simp [ctzLo] at hj
  | succ k ih =>
    simp only [ctzLo] at hj
    by_cases h0 : x.testBit 0 = true
    · rw [if_pos h0] at hj; omega
    · rw [if_neg h0] at hj
      cases j with
      | zero => simpa using h0
      | succ j' =>
        rw [Nat.testBit_succ]
        exact ih (by omega)

/-- Splitting law for `ctzLo`: drives the 6 halving steps of `amcc_ctz64`. -/
theorem ctzLo_add (x a b : Nat) :
    ctzLo x (a + b) = if x % 2 ^ a = 0 then a + ctzLo (x / 2 ^ a) b else ctzLo x a := by
  induction a generalizing x with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]
    simp only [ctzLo]
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : x % (2 * 2 ^ a) = x % 2 + 2 * ((x / 2) % 2 ^ a) := nat_mod_mul x 2 (2 ^ a)
    by_cases h0 : x.testBit 0 = true
    · have h1 : x % 2 = 1 := by simpa [Nat.testBit_zero] using h0
      have hne : x % 2 ^ (a + 1) ≠ 0 := by rw [hpow, hmod, h1]; omega
      rw [if_pos h0, if_neg hne, if_pos h0]
    · have h1 : x % 2 = 0 := by
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h0; omega
      rw [if_neg h0, if_neg h0, ih (x / 2)]
      have hdiv : x / 2 ^ (a + 1) = (x / 2) / 2 ^ a := by
        rw [hpow, Nat.div_div_eq_div_mul]
      by_cases ha : (x / 2) % 2 ^ a = 0
      · have ha' : x % 2 ^ (a + 1) = 0 := by rw [hpow, hmod, h1, ha]
        rw [if_pos ha, if_pos ha', hdiv]; omega
      · have ha' : x % 2 ^ (a + 1) ≠ 0 := by rw [hpow, hmod, h1]; omega
        rw [if_neg ha, if_neg ha']

/-- **`ctzN` on zero**: returns 64. -/
theorem ctzN_zero : ctzN 0 = 64 := ctzLo_zero 64

/-- **`ctzN` on a nonzero 64-bit word**: strictly below 64. -/
theorem ctzN_lt {x : Nat} (hx0 : x ≠ 0) (hx : x < 2 ^ 64) : ctzN x < 64 :=
  ctzLo_lt (by rw [Nat.mod_eq_of_lt hx]; exact hx0)

/-- **`ctzN` hits a set bit**: for any nonzero 64-bit word, bit `ctzN x` is set. -/
theorem testBit_ctzN {x : Nat} (hx0 : x ≠ 0) (hx : x < 2 ^ 64) : x.testBit (ctzN x) = true :=
  testBit_ctzLo (by rw [Nat.mod_eq_of_lt hx]; exact hx0)

/-- **`ctzN` is the least set bit**: every bit below `ctzN x` is clear. -/
theorem ctzN_least {x j : Nat} (hj : j < ctzN x) : x.testBit j = false :=
  ctzLo_least hj

/-- **`maskHiN` bit characterization**: bit `j < 64` is set iff `64 - n ≤ j`. -/
theorem testBit_maskHiN {n j : Nat} (hn : n ≤ 64) (hj : j < 64) :
    (maskHiN n).testBit j = decide (64 - n ≤ j) := by
  unfold maskHiN
  have h1 : 2 ^ 64 - 2 ^ (64 - n) = (2 ^ n - 1) * 2 ^ (64 - n) := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le hn]
  rw [h1, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hge : 64 - n ≤ j
  · simp only [hge, decide_true, Bool.true_and]
    rw [Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq]; omega
  · simp [hge]

#guard ctzN 0 = 64 ∧ ctzN 1 = 0 ∧ ctzN 2 = 1 ∧ ctzN (2 ^ 63) = 63
#guard Bitset.supN 0 64 = 0 ∧ Bitset.supN 1 64 = 1 ∧ Bitset.supN 2 64 = 2 ∧ Bitset.supN (2 ^ 63) 64 = 64
#guard maskHiN 0 = 0 ∧ maskHiN 1 = 0x8000000000000000 ∧ maskHiN 64 = 0xFFFFFFFFFFFFFFFF

end Amcc.Gen.BitLib
