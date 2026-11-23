import Amcc.Codegen.Print

/-!
# Integer operators, as C reads the printed ones

`SpanC` reads the span helpers in a model of C17 pointers; this file reads the
printed integer operators in a model of C17's integer rules, and proves that
what C computes is what `evalBin`/`evalUn`/`evalCast` compute. The model is
the trusted part; each definition names the clause it transcribes.

**Target assumptions** (checked by the C compiler in `scripts/u8-fuzz.sh`'s
driver, `_Static_assert`): `CHAR_BIT` is 8; `int` is 32 bits, two's
complement; `uint8_t` is `unsigned char`, `uint32_t` is `unsigned int`
(32 bits) and `uint64_t` an unsigned type of 64 bits and rank above `int`. So
`uint8_t` and `bool` promote to `int` (6.3.1.1p2), `uint32_t` does not (it
would on a target with a wider `int`, where `u32 * u32` could overflow a
signed `int`), and `uint64_t` never does.

* `CVal`: a C value, its type and its mathematical value.
* `promote` (6.3.1.1p2), `common` (6.3.1.8, the usual arithmetic
  conversions, on promoted types), `conv` (6.3.1.2, 6.3.1.3: to an unsigned
  type, reduction modulo 2^N; to `int`, only a value in range is modelled).
* `cBin`, `cUn`, `cCast`: the operators the printer writes (6.5.5–6.5.11,
  6.5.3.3, 6.5.4). Signed overflow, a zero divisor and an out-of-range shift
  are undefined (6.5p5, 6.5.5p5, 6.5.7p3): `none`. `none` is also returned for
  what the subset never needs (a bitwise operator on a negative `int`).
* `Rep c v`: the C value `c` is the subset's value `v`. A `u8` value can be a
  `uint8_t`, an `int` or (a constant `Nu`) an `unsigned int`; a `bool` a
  `bool` or an `int` (a comparison's result, 6.5.8p6).

**The printer's reading** (`printedBin`, `printedUn`): the operator, then the
`(uint8_t)` conversion exactly when `Print.wrapU8` adds it — an arithmetic or
bitwise operator, or `~`, on `u8` operands (`Print.wrapU8_bin`,
`Print.wrapU8_bnot` connect the two). Theorems: on operands that represent
the subset's values, every printed operator is defined in C and represents
the subset's result (`bin_agrees`, `un_agrees`, `cast_agrees`); so, by
induction on the expression, a printed expression has the subset's value.
Without the cast that fails (`old_sub_lt`, `old_add_shr`): C's `int` result
`-2` or `300` represents no `u8` value, and the comparison or shift above it
gives a different answer — the bug the cast fixes.
-/

namespace Codegen
namespace IntC

open CSubset

/-- The C types a printed scalar expression can have. -/
inductive CTy where
  /-- `bool` (`_Bool`). -/
  | bool
  /-- `uint8_t`, `unsigned char`. -/
  | uchar
  /-- `int`, 32 bits. -/
  | int
  /-- `unsigned int`, 32 bits: `uint32_t`, and the type of a constant `Nu`. -/
  | uint
  /-- `uint64_t` (and the type of a constant `123ull`): unsigned, 64 bits, rank above `int`. -/
  | ull
  deriving DecidableEq, Repr

/-- A C integer value: its type and its mathematical value. -/
structure CVal where
  ty : CTy
  v  : Int
  deriving DecidableEq, Repr

/-- Width in bits. -/
def CTy.bits : CTy → Nat
  | .bool => 1 | .uchar => 8 | .int => 32 | .uint => 32 | .ull => 64

/-- 6.3.1.1p2: `bool` and `uint8_t` promote to `int` (every value fits). -/
def promote : CTy → CTy
  | .bool | .uchar => .int
  | t => t

/-- 6.3.1.8, on promoted types: the wider unsigned type wins; `int` with
`unsigned int` (same rank) is `unsigned int`. -/
def common : CTy → CTy → CTy
  | .ull, _ | _, .ull => .ull
  | .uint, _ | _, .uint => .uint
  | _, _ => .int

/-- Conversion of an integer value to a type (6.3.1.2: to `bool`, `≠ 0`;
6.3.1.3p2: to an unsigned type, modulo 2^N; p1/p3: to `int`, kept when in
range, otherwise implementation-defined and not modelled). -/
def conv : CTy → Int → Option Int
  | .bool, x  => some (if x = 0 then 0 else 1)
  | .uchar, x => some (x % 2 ^ 8)
  | .uint, x  => some (x % 2 ^ 32)
  | .ull, x   => some (x % 2 ^ 64)
  | .int, x   => if -2 ^ 31 ≤ x ∧ x < 2 ^ 31 then some x else none

/-- An operator's exact result `x` at its (promoted) type `t`: unsigned
arithmetic wraps (6.2.5p9), signed overflow is undefined (6.5p5). -/
def result (t : CTy) (x : Int) : Option CVal :=
  match t with
  | .int => if -2 ^ 31 ≤ x ∧ x < 2 ^ 31 then some ⟨.int, x⟩ else none
  | t => (conv t x).map (⟨t, ·⟩)

/-- The usual arithmetic conversions of both operands (6.3.1.8). -/
def usual (a b : CVal) : Option (CTy × Int × Int) := do
  let t := common (promote a.ty) (promote b.ty)
  pure (t, ← conv t a.v, ← conv t b.v)

/-- A bitwise operator on non-negative values (6.5.10–6.5.12, on the value
bits; negative operands never occur and are not modelled). -/
def bitw (f : Nat → Nat → Nat) (x y : Int) : Option Int :=
  if 0 ≤ x ∧ 0 ≤ y then some (f x.toNat y.toNat) else none

def cmp (b : Bool) : CVal := ⟨.int, if b then 1 else 0⟩

/-- The binary operators the printer writes infix. `&&`, `||` and the
`cs_*` helper calls are not read here. -/
def cBin : BinOp → CVal → CVal → Option CVal
  | .add, a, b => do let (t, x, y) ← usual a b; result t (x + y)
  | .sub, a, b => do let (t, x, y) ← usual a b; result t (x - y)
  | .mul, a, b => do let (t, x, y) ← usual a b; result t (x * y)
  -- 6.5.5p5–6: a zero divisor is undefined; the quotient truncates.
  | .div, a, b => do
    let (t, x, y) ← usual a b
    if y = 0 then none else result t (x.tdiv y)
  | .mod, a, b => do
    let (t, x, y) ← usual a b
    if y = 0 then none else result t (x.tmod y)
  | .band, a, b => do let (t, x, y) ← usual a b; result t (← bitw (· &&& ·) x y)
  | .bor, a, b  => do let (t, x, y) ← usual a b; result t (← bitw (· ||| ·) x y)
  | .bxor, a, b => do let (t, x, y) ← usual a b; result t (← bitw (· ^^^ ·) x y)
  -- 6.5.7: each operand promoted on its own; the type is the left one's; a
  -- count negative or not below its width is undefined; `E1 >> E2` of a
  -- non-negative `E1` is `E1 / 2^E2` (a negative one is not modelled).
  | .shr, a, b => do
    let t := promote a.ty
    let x ← conv t a.v
    let y ← conv (promote b.ty) b.v
    if y < 0 ∨ (t.bits : Int) ≤ y ∨ x < 0 then none
    else result t ((x.toNat / 2 ^ y.toNat : Nat) : Int)
  -- 6.5.7p4: `E1 << E2` of a non-negative `E1` is `E1 * 2^E2` (modulo 2^bits
  -- if unsigned; representable in `int` if signed, which `result .int` checks).
  | .shl, a, b => do
    let t := promote a.ty
    let x ← conv t a.v
    let y ← conv (promote b.ty) b.v
    if y < 0 ∨ (t.bits : Int) ≤ y ∨ x < 0 then none
    else result t ((x.toNat * 2 ^ y.toNat : Nat) : Int)
  -- 6.5.8p6, 6.5.9p3: an `int`, 1 or 0, after the usual conversions.
  | .eq, a, b => do let (_, x, y) ← usual a b; pure (cmp (x == y))
  | .ne, a, b => do let (_, x, y) ← usual a b; pure (cmp (x != y))
  | .lt, a, b => do let (_, x, y) ← usual a b; pure (cmp (decide (x < y)))
  | .le, a, b => do let (_, x, y) ← usual a b; pure (cmp (decide (x ≤ y)))
  | _, _, _ => none

/-- `~` (6.5.3.3p4: on the promoted operand; on `int`, two's complement) and
`!` (p5: an `int`, 1 or 0). -/
def cUn : UnOp → CVal → Option CVal
  | .bnot, a => do
    let t := promote a.ty
    let x ← conv t a.v
    match t with
    | .int => result .int (-x - 1)
    | t => result t (2 ^ t.bits - 1 - x)
  | .lnot, a => some (cmp (a.v == 0))
  | .isNeg, _ => none

def cTy : ScalarTy → CTy
  | .u8 => .uchar | .u32 => .uint | .u64 => .ull | .bool => .bool

/-- `((T)e)`, 6.5.4p5 with 6.3.1.2–3. -/
def cCast (t : ScalarTy) (a : CVal) : Option CVal :=
  (conv (cTy t) a.v).map (⟨cTy t, ·⟩)

/-- The C value `c` is the subset's value `v`. -/
def Rep (c : CVal) : Value → Prop
  | .u8 a   => (c.ty = .uchar ∨ c.ty = .int ∨ c.ty = .uint) ∧ c.v = a.toNat
  | .u32 a  => c.ty = .uint ∧ c.v = a.toNat
  | .u64 a  => c.ty = .ull ∧ c.v = a.toNat
  | .bool b => (c.ty = .bool ∨ c.ty = .int) ∧ c.v = if b then 1 else 0
  | _       => False

def isU8 : Value → Bool
  | .u8 _ => true
  | _ => false

/-- What the printed `(a o b)` computes: the operator, then `(uint8_t)` when
the printer writes it. -/
def printedBin (wrap : Bool) (o : BinOp) (a b : CVal) : Option CVal :=
  if wrap then (cBin o a b).bind (cCast .u8) else cBin o a b

def printedUn (wrap : Bool) (o : UnOp) (a : CVal) : Option CVal :=
  if wrap then (cUn o a).bind (cCast .u8) else cUn o a

/-! ## The printer adds the cast exactly on `u8` operators -/

theorem wrapU8_bin (env : Print.Env) (o : BinOp) (a b : Expr) :
    Print.wrapU8 env (.bin o a b) =
      (env.castU8 && Print.arithOp o && Print.exTy env (.bin o a b) == some .u8) := rfl

theorem wrapU8_bnot (env : Print.Env) (e : Expr) :
    Print.wrapU8 env (.un .bnot e) = (env.castU8 && Print.exTy env e == some .u8) := rfl

/-- A wrapped expression is printed as its cast to `uint8_t`. -/
theorem expr_bin_wrapped (env : Print.Env) (o : BinOp) (a b : Expr)
    (h : Print.wrapU8 env (.bin o a b) = true) :
    Print.expr env (.bin o a b) =
      Print.u8Cast s!"({Print.expr env a} {Print.binOp o} {Print.expr env b})" := by
  have ho : Print.arithOp o = true := by
    rw [wrapU8_bin] at h; simp only [Bool.and_eq_true] at h; exact h.1.2
  cases o <;> simp_all [Print.expr, Print.arithOp]

/-! ## Agreement -/

/-- Two `u8` operands, after the usual conversions: `int` or `unsigned int`,
with their values unchanged. -/
theorem usual_u8 {ca cb : CVal} {x y : UInt8} (ha : Rep ca (.u8 x)) (hb : Rep cb (.u8 y)) :
    ∃ t : CTy, (t = .int ∨ t = .uint) ∧ usual ca cb = some (t, (x.toNat : Int), (y.toNat : Int)) := by
  obtain ⟨hta, hva⟩ := ha
  obtain ⟨htb, hvb⟩ := hb
  have := x.toNat_lt; have := y.toNat_lt
  rcases hta with h1 | h1 | h1 <;> rcases htb with h2 | h2 | h2 <;>
    simp only [usual, h1, h2, hva, hvb, promote, common, conv] <;>
    first
    | exact ⟨.int, .inl rfl, by simp only [Option.pure_def, Option.bind_eq_bind]; split <;> split <;> simp_all <;> omega⟩
    | exact ⟨.uint, .inr rfl, by simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]; congr <;> omega⟩

theorem usual_u32 {ca cb : CVal} {x y : UInt32} (ha : Rep ca (.u32 x)) (hb : Rep cb (.u32 y)) :
    usual ca cb = some (.uint, (x.toNat : Int), (y.toNat : Int)) := by
  obtain ⟨hta, hva⟩ := ha
  obtain ⟨htb, hvb⟩ := hb
  have := x.toNat_lt; have := y.toNat_lt
  simp only [usual, hta, htb, hva, hvb, promote, common, conv, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  congr <;> omega

theorem usual_u64 {ca cb : CVal} {x y : UInt64} (ha : Rep ca (.u64 x)) (hb : Rep cb (.u64 y)) :
    usual ca cb = some (.ull, (x.toNat : Int), (y.toNat : Int)) := by
  obtain ⟨hta, hva⟩ := ha
  obtain ⟨htb, hvb⟩ := hb
  have := x.toNat_lt; have := y.toNat_lt
  simp only [usual, hta, htb, hva, hvb, promote, common, conv, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  congr <;> omega

/-- A `u8` operand, promoted on its own (`>>`, `~`): `int` or `unsigned int`,
its value unchanged. -/
theorem promote_u8 {c : CVal} {x : UInt8} (h : Rep c (.u8 x)) :
    (promote c.ty = .int ∨ promote c.ty = .uint) ∧ conv (promote c.ty) c.v = some (x.toNat : Int) := by
  obtain ⟨ht, hv⟩ := h
  have := x.toNat_lt
  rcases ht with h1 | h1 | h1 <;> simp only [h1, hv, promote, conv] <;>
    refine ⟨by simp, ?_⟩ <;> (try split) <;> simp_all <;> omega

/-- An operator's exact result at `int` or `unsigned int`, then `(uint8_t)`:
the value modulo 256 (256 divides 2^32). -/
theorem wrap_result {t : CTy} {X : Int} (ht : t = .int ∨ t = .uint)
    (h1 : -2 ^ 31 ≤ X) (h2 : X < 2 ^ 31) :
    (result t X).bind (cCast .u8) = some ⟨.uchar, X % 256⟩ := by
  rcases ht with rfl | rfl
  · simp only [result, if_pos (And.intro h1 h2), Option.bind_some, cCast, cTy, conv, Option.map_some]
    rfl
  · simp only [result, conv, Option.map_some, Option.bind_some, cCast, cTy]
    congr 2; omega

/-- A comparison's operands after the usual conversions are exact, so the
`int` it yields is the subset's `bool`. -/
theorem rep_cmp (b : Bool) : Rep (cmp b) (.bool b) := ⟨.inr rfl, rfl⟩

theorem bin_u8 (o : BinOp) (x y : UInt8) (r : Value) (ca cb : CVal)
    (h : evalBin o (.u8 x) (.u8 y) = .ok r) (ha : Rep ca (.u8 x)) (hb : Rep cb (.u8 y)) :
    ∃ cr, printedBin (Print.arithOp o) o ca cb = some cr ∧ Rep cr r := by
  obtain ⟨t, ht, hu⟩ := usual_u8 ha hb
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hmul : x.toNat * y.toNat < 65536 :=
    Nat.mul_lt_mul'' (by omega : x.toNat < 256) (by omega : y.toNat < 256)
  have hmulI : ((x.toNat : Int) * y.toNat) = ((x.toNat * y.toNat : Nat) : Int) := by
    rw [Int.natCast_mul]
  cases o <;> simp only [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin, reduceCtorEq] at h
  case add =>
    cases h
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_add]; omega⟩
    all_goals omega
  case sub =>
    cases h
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_sub]; omega⟩
    all_goals omega
  case mul =>
    cases h
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, hmulI]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_mul]; omega⟩
    all_goals omega
  case band =>
    cases h
    have := Nat.and_lt_two_pow x.toNat hy
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_and]; omega⟩
    all_goals omega
  case bor =>
    cases h
    have := Nat.or_lt_two_pow hx hy
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_or]; omega⟩
    all_goals omega
  case bxor =>
    cases h
    have := Nat.xor_lt_two_pow hx hy
    simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    rw [wrap_result ht]
    · exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_xor]; omega⟩
    all_goals omega
  case div =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_zero]; omega
      have := Nat.div_le_self x.toNat y.toNat
      have hq : (x.toNat : Int).tdiv y.toNat = ((x.toNat / y.toNat : Nat) : Int) :=
        (Int.ofNat_tdiv _ _).symm
      simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0,
        hq]
      clear hq
      rw [wrap_result ht]
      · refine ⟨_, rfl, .inl rfl, ?_⟩
        simp only [UInt8.toNat_div]
        generalize x.toNat / y.toNat = q at *; omega
      all_goals (generalize x.toNat / y.toNat = q at *; omega)
  case mod =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_zero]; omega
      have := Nat.mod_le x.toNat y.toNat
      have hq : (x.toNat : Int).tmod y.toNat = ((x.toNat % y.toNat : Nat) : Int) :=
        (Int.ofNat_tmod _ _).symm
      simp only [printedBin, Print.arithOp, if_true, cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0,
        hq]
      rw [wrap_result ht]
      · exact ⟨_, rfl, .inl rfl, by simp only [if_false, UInt8.toNat_mod]; omega⟩
      all_goals omega
  case shr =>
    split at h
    · cases h
      rename_i hlt
      have hy8 : y.toNat < 8 := UInt8.lt_iff_toNat_lt.mp hlt
      obtain ⟨hpa, hca⟩ := promote_u8 ha
      obtain ⟨_, hcb⟩ := promote_u8 hb
      have hdiv := Nat.div_le_self x.toNat (2 ^ y.toNat)
      have hbits : (promote ca.ty).bits = 32 := by rcases hpa with h | h <;> rw [h] <;> rfl
      simp only [printedBin, Print.arithOp, if_true, cBin, hca, hcb, Option.bind_eq_bind,
        Option.bind_some, hbits,
        Int.toNat_natCast]
      rw [if_neg (by omega), wrap_result hpa]
      · refine ⟨_, rfl, .inl rfl, ?_⟩
        simp only [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hy8]
        generalize x.toNat / 2 ^ y.toNat = q at *; omega
      all_goals (generalize x.toNat / 2 ^ y.toNat = q at *; omega)
    · cases h
  case shl =>
    split at h
    · cases h
      rename_i hlt
      have hy8 : y.toNat < 8 := UInt8.lt_iff_toNat_lt.mp hlt
      obtain ⟨hpa, hca⟩ := promote_u8 ha
      obtain ⟨_, hcb⟩ := promote_u8 hb
      have hpow : 2 ^ y.toNat ≤ 128 := by
        have : 2 ^ y.toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hmulB : x.toNat * 2 ^ y.toNat < 2 ^ 15 := by
        have := Nat.mul_le_mul (Nat.le_of_lt_succ hx) hpow
        omega
      have hbits : (promote ca.ty).bits = 32 := by rcases hpa with h | h <;> rw [h] <;> rfl
      simp only [printedBin, Print.arithOp, if_true, cBin, hca, hcb, Option.bind_eq_bind,
        Option.bind_some, hbits,
        Int.toNat_natCast]
      rw [if_neg (by omega), wrap_result hpa]
      · refine ⟨_, rfl, .inl rfl, ?_⟩
        simp only [UInt8.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy8]
        generalize x.toNat * 2 ^ y.toNat = q at *; omega
      all_goals (generalize x.toNat * 2 ^ y.toNat = q at *; omega)
    · cases h
  all_goals (cases h; simp only [printedBin, Print.arithOp, Bool.false_eq_true, if_false, cBin, hu,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def])
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) == y.toNat) = (x == y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt8.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) != y.toNat) = (x != y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt8.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) < y.toNat) = decide (x < y) from
        Bool.eq_iff_iff.mpr (by simp [UInt8.lt_iff_toNat_lt])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) ≤ y.toNat) = decide (x ≤ y) from
        Bool.eq_iff_iff.mpr (by simp [UInt8.le_iff_toNat_le])]; exact rep_cmp _⟩

theorem bin_u32 (o : BinOp) (x y : UInt32) (r : Value) (ca cb : CVal)
    (h : evalBin o (.u32 x) (.u32 y) = .ok r) (ha : Rep ca (.u32 x)) (hb : Rep cb (.u32 y)) :
    ∃ cr, cBin o ca cb = some cr ∧ Rep cr r := by
  have hu := usual_u32 ha hb
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hmulI : ((x.toNat : Int) * y.toNat) = ((x.toNat * y.toNat : Nat) : Int) := by
    rw [Int.natCast_mul]
  have hres : ∀ X : Int, result .uint X = some ⟨.uint, X % 2 ^ 32⟩ := fun _ => rfl
  cases o <;> simp only [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin, reduceCtorEq] at h
  case add =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres]
    exact ⟨_, rfl, rfl, by simp only [UInt32.toNat_add]; omega⟩
  case sub =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres]
    exact ⟨_, rfl, rfl, by simp only [UInt32.toNat_sub]; omega⟩
  case mul =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, hmulI]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [UInt32.toNat_mul]
    generalize x.toNat * y.toNat = q at *; omega
  case band =>
    cases h
    have := Nat.and_lt_two_pow x.toNat hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt32.toNat_and]; omega⟩
  case bor =>
    cases h
    have := Nat.or_lt_two_pow hx hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt32.toNat_or]; omega⟩
  case bxor =>
    cases h
    have := Nat.xor_lt_two_pow hx hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt32.toNat_xor]; omega⟩
  case div =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_zero]; omega
      have := Nat.div_le_self x.toNat y.toNat
      have hq : (x.toNat : Int).tdiv y.toNat = ((x.toNat / y.toNat : Nat) : Int) :=
        (Int.ofNat_tdiv _ _).symm
      simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0, hq, hres]
      clear hq
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [if_true, UInt32.toNat_div]
      generalize x.toNat / y.toNat = q at *; omega
  case mod =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_zero]; omega
      have := Nat.mod_le x.toNat y.toNat
      have hq : (x.toNat : Int).tmod y.toNat = ((x.toNat % y.toNat : Nat) : Int) :=
        (Int.ofNat_tmod _ _).symm
      simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0, hq, hres]
      clear hq
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [if_false, UInt32.toNat_mod]
      generalize x.toNat % y.toNat = q at *; omega
  case shr =>
    split at h
    · cases h
      rename_i hlt
      have hyw : y.toNat < 32 := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨hta, hva⟩ := ha
      obtain ⟨htb, hvb⟩ := hb
      have hdiv := Nat.div_le_self x.toNat (2 ^ y.toNat)
      simp only [cBin, hta, htb, hva, hvb, promote, conv, Option.bind_eq_bind,
        Option.bind_some, CTy.bits]
      have e1 : ((x.toNat : Int) % 2 ^ 32) = x.toNat := by omega
      have e2 : ((y.toNat : Int) % 2 ^ 32) = y.toNat := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, if_neg (by omega), hres]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hyw]
      generalize x.toNat / 2 ^ y.toNat = q at *; omega
    · cases h
  case shl =>
    split at h
    · cases h
      rename_i hlt
      have hyw : y.toNat < 32 := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨hta, hva⟩ := ha
      obtain ⟨htb, hvb⟩ := hb
      simp only [cBin, hta, htb, hva, hvb, promote, conv, Option.bind_eq_bind,
        Option.bind_some, CTy.bits]
      have e1 : ((x.toNat : Int) % 2 ^ 32) = x.toNat := by omega
      have e2 : ((y.toNat : Int) % 2 ^ 32) = y.toNat := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, if_neg (by omega), hres]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hyw]
      generalize x.toNat * 2 ^ y.toNat = q at *; omega
    · cases h
  all_goals (cases h; simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) == y.toNat) = (x == y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt32.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) != y.toNat) = (x != y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt32.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) < y.toNat) = decide (x < y) from
        Bool.eq_iff_iff.mpr (by simp [UInt32.lt_iff_toNat_lt])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) ≤ y.toNat) = decide (x ≤ y) from
        Bool.eq_iff_iff.mpr (by simp [UInt32.le_iff_toNat_le])]; exact rep_cmp _⟩

theorem bin_u64 (o : BinOp) (x y : UInt64) (r : Value) (ca cb : CVal)
    (h : evalBin o (.u64 x) (.u64 y) = .ok r) (ha : Rep ca (.u64 x)) (hb : Rep cb (.u64 y))
    (ho : Print.isParenBin o = true) :
    ∃ cr, cBin o ca cb = some cr ∧ Rep cr r := by
  have hu := usual_u64 ha hb
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hmulI : ((x.toNat : Int) * y.toNat) = ((x.toNat * y.toNat : Nat) : Int) := by
    rw [Int.natCast_mul]
  have hres : ∀ X : Int, result .ull X = some ⟨.ull, X % 2 ^ 64⟩ := fun _ => rfl
  cases o <;> simp only [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin, reduceCtorEq] at h
  all_goals (try (exact absurd ho (by decide)))
  case add =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres]
    exact ⟨_, rfl, rfl, by simp only [UInt64.toNat_add]; omega⟩
  case sub =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres]
    exact ⟨_, rfl, rfl, by simp only [UInt64.toNat_sub]; omega⟩
  case mul =>
    cases h
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, hmulI]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [UInt64.toNat_mul]
    generalize x.toNat * y.toNat = q at *; omega
  case band =>
    cases h
    have := Nat.and_lt_two_pow x.toNat hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt64.toNat_and]; omega⟩
  case bor =>
    cases h
    have := Nat.or_lt_two_pow hx hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt64.toNat_or]; omega⟩
  case bxor =>
    cases h
    have := Nat.xor_lt_two_pow hx hy
    simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, hres, bitw,
      if_pos (And.intro (Int.natCast_nonneg x.toNat) (Int.natCast_nonneg y.toNat)),
      Int.toNat_natCast]
    exact ⟨_, rfl, rfl, by simp only [UInt64.toNat_xor]; omega⟩
  case div =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero]; omega
      have := Nat.div_le_self x.toNat y.toNat
      have hq : (x.toNat : Int).tdiv y.toNat = ((x.toNat / y.toNat : Nat) : Int) :=
        (Int.ofNat_tdiv _ _).symm
      simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0, hq, hres]
      clear hq
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [if_true, UInt64.toNat_div]
      generalize x.toNat / y.toNat = q at *; omega
  case mod =>
    split at h
    · cases h
    · cases h
      have hy0 : (y.toNat : Int) ≠ 0 := by
        intro h0; apply ‹¬y = 0›; apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero]; omega
      have := Nat.mod_le x.toNat y.toNat
      have hq : (x.toNat : Int).tmod y.toNat = ((x.toNat % y.toNat : Nat) : Int) :=
        (Int.ofNat_tmod _ _).symm
      simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, if_neg hy0, hq, hres]
      clear hq
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [if_false, UInt64.toNat_mod]
      generalize x.toNat % y.toNat = q at *; omega
  case shr =>
    split at h
    · cases h
      rename_i hlt
      have hyw : y.toNat < 64 := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨hta, hva⟩ := ha
      obtain ⟨htb, hvb⟩ := hb
      have hdiv := Nat.div_le_self x.toNat (2 ^ y.toNat)
      simp only [cBin, hta, htb, hva, hvb, promote, conv, Option.bind_eq_bind,
        Option.bind_some, CTy.bits]
      have e1 : ((x.toNat : Int) % 2 ^ 64) = x.toNat := by omega
      have e2 : ((y.toNat : Int) % 2 ^ 64) = y.toNat := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, if_neg (by omega), hres]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hyw]
      generalize x.toNat / 2 ^ y.toNat = q at *; omega
    · cases h
  case shl =>
    split at h
    · cases h
      rename_i hlt
      have hyw : y.toNat < 64 := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨hta, hva⟩ := ha
      obtain ⟨htb, hvb⟩ := hb
      simp only [cBin, hta, htb, hva, hvb, promote, conv, Option.bind_eq_bind,
        Option.bind_some, CTy.bits]
      have e1 : ((x.toNat : Int) % 2 ^ 64) = x.toNat := by omega
      have e2 : ((y.toNat : Int) % 2 ^ 64) = y.toNat := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, if_neg (by omega), hres]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hyw]
      generalize x.toNat * 2 ^ y.toNat = q at *; omega
    · cases h
  all_goals (cases h; simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) == y.toNat) = (x == y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt64.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show ((x.toNat : Int) != y.toNat) = (x != y) from
        Bool.eq_iff_iff.mpr (by simp [Int.natCast_inj, UInt64.toNat_inj])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) < y.toNat) = decide (x < y) from
        Bool.eq_iff_iff.mpr (by simp [UInt64.lt_iff_toNat_lt])]; exact rep_cmp _⟩
  · exact ⟨_, rfl, by
      rw [show decide ((x.toNat : Int) ≤ y.toNat) = decide (x ≤ y) from
        Bool.eq_iff_iff.mpr (by simp [UInt64.le_iff_toNat_le])]; exact rep_cmp _⟩

theorem bin_bool (o : BinOp) (x y : Bool) (r : Value) (ca cb : CVal)
    (h : evalBin o (.bool x) (.bool y) = .ok r) (ha : Rep ca (.bool x)) (hb : Rep cb (.bool y)) :
    ∃ cr, cBin o ca cb = some cr ∧ Rep cr r := by
  obtain ⟨hta, hva⟩ := ha
  obtain ⟨htb, hvb⟩ := hb
  have hu : usual ca cb = some (.int, ca.v, cb.v) := by
    rcases hta with h1 | h1 <;> rcases htb with h2 | h2 <;>
      simp only [usual, h1, h2, promote, common, conv, Option.pure_def, Option.bind_eq_bind] <;>
      cases x <;> cases y <;> simp_all
  cases o <;> simp only [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin, reduceCtorEq] at h <;>
    cases h <;> simp only [cBin, hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def] <;>
    refine ⟨_, rfl, ?_⟩ <;> rw [hva, hvb] <;> cases x <;> cases y <;> exact rep_cmp _

/-- Every infix operator the printer writes, on scalar operands: C computes the
subset's result, the `(uint8_t)` cast included exactly where the printer puts
it (on an arithmetic operator over `u8`). -/
theorem bin_agrees (o : BinOp) (a b r : Value) (ca cb : CVal)
    (ho : Print.isParenBin o = true) (hl : o ≠ .land ∧ o ≠ .lor)
    (h : evalBin o a b = .ok r) (ha : Rep ca a) (hb : Rep cb b) :
    ∃ cr, printedBin (Print.arithOp o && isU8 a) o ca cb = some cr ∧ Rep cr r := by
  cases a <;> cases b <;> simp only [Rep] at ha hb <;> try exact absurd ha id
  all_goals try exact absurd hb id
  case u8.u8 x y => simpa [isU8] using bin_u8 o x y r ca cb h ha hb
  case u32.u32 x y =>
    simpa [isU8, printedBin] using bin_u32 o x y r ca cb h ha hb
  case u64.u64 x y =>
    simpa [isU8, printedBin] using bin_u64 o x y r ca cb h ha hb ho
  case bool.bool x y =>
    simpa [isU8, printedBin] using bin_bool o x y r ca cb h ha hb
  all_goals (exfalso; cases o <;> simp [evalBin, evalDivMod, evalShr, evalShl, evalSignedBin] at h hl)

/-- `~` and `!`: the cast on `~` over `u8`, as the printer writes it. -/
theorem un_agrees (o : UnOp) (a r : Value) (ca : CVal) (ho : o ≠ .isNeg)
    (h : evalUn o a = .ok r) (ha : Rep ca a) :
    ∃ cr, printedUn (o == .bnot && isU8 a) o ca = some cr ∧ Rep cr r := by
  cases o
  · cases a <;> simp only [evalUn, reduceCtorEq] at h
    cases h
    obtain ⟨_, hv⟩ := ha
    refine ⟨_, rfl, ?_⟩
    rename_i b
    rw [hv]; cases b <;> exact ⟨.inr rfl, by simp [cmp]⟩
  · cases a <;> simp only [evalUn, reduceCtorEq] at h <;> cases h
    · rename_i x
      obtain ⟨hp, hc⟩ := promote_u8 ha
      have := x.toNat_lt
      simp only [printedUn, isU8, cUn, hc,
        Option.bind_eq_bind, Option.bind_some]
      rcases hp with hp | hp <;> simp only [hp]
      · rw [wrap_result (.inl rfl) (by omega) (by omega)]
        exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_not, UInt8.size]; omega⟩
      · simp only [result, conv, CTy.bits, Option.map_some, Option.bind_some, cCast, cTy]
        exact ⟨_, rfl, .inl rfl, by simp only [UInt8.toNat_not, UInt8.size]; omega⟩
    · rename_i x
      obtain ⟨ht, hv⟩ := ha
      have := x.toNat_lt
      simp only [printedUn, isU8, Bool.and_false, Bool.false_eq_true, if_false, cUn, ht, hv,
        promote, conv, Option.bind_eq_bind, Option.bind_some]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt32.toNat_not, UInt32.size, CTy.bits]; omega
    · rename_i x
      obtain ⟨ht, hv⟩ := ha
      have := x.toNat_lt
      simp only [printedUn, isU8, Bool.and_false, Bool.false_eq_true, if_false, cUn, ht, hv,
        promote, conv, Option.bind_eq_bind, Option.bind_some]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [UInt64.toNat_not, UInt64.size, CTy.bits]; omega
  · exact absurd rfl ho

/-- `((T)e)`. -/
theorem cast_agrees (t : ScalarTy) (a r : Value) (ca : CVal)
    (h : evalCast t a = .ok r) (ha : Rep ca a) :
    ∃ cr, cCast t ca = some cr ∧ Rep cr r := by
  cases t <;> cases a <;> simp only [evalCast, reduceCtorEq] at h <;> cases h <;>
    simp only [Rep] at ha <;> obtain ⟨-, hv⟩ := ha <;>
    simp only [cCast, cTy, conv, hv, Option.map_some] <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [Rep, true_or, true_and, UInt8.toNat_toUInt32, UInt8.toNat_toUInt64,
      UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  all_goals first
    | (rename_i b; cases b <;> simp <;> done)
    | (rename_i x; have := x.toNat_lt; omega)
    | (rename_i x; by_cases hx : x = 0
       · subst hx; simp
       · have : x.toNat ≠ 0 := fun h0 => hx (UInt8.toNat_inj.mp (by simpa using h0))
         simp [hx]; omega)
    | (rename_i x; by_cases hx : x = 0
       · subst hx; simp
       · have : x.toNat ≠ 0 := fun h0 => hx (UInt32.toNat_inj.mp (by simpa using h0))
         simp [hx]; omega)
    | (rename_i x; by_cases hx : x = 0
       · subst hx; simp
       · have : x.toNat ≠ 0 := fun h0 => hx (UInt64.toNat_inj.mp (by simpa using h0))
         simp [hx]; omega)

/-! ## The old printing, without the cast

Before the cast, a `u8` operator printed as the bare C operator: `printedBin
false`. Its `int` result need not represent the subset's `u8` at all, and the
enclosing operator then answers differently. -/

/-- `a - b` for `a = 3`, `b = 5` is the `int` `-2`, which is no byte. -/
theorem old_sub_not_rep : printedBin false .sub ⟨.uchar, 3⟩ ⟨.uchar, 5⟩ = some ⟨.int, -2⟩ ∧
    ∀ v, ¬ Rep ⟨.int, -2⟩ (.u8 v) := by
  refine ⟨rfl, fun v ⟨_, h⟩ => ?_⟩
  simp only at h; omega

/-- `(a - b) < c` with `c = 3`: C said true, the subset false; the printed
cast makes C say false. -/
theorem old_sub_lt :
    ((printedBin false .sub ⟨.uchar, 3⟩ ⟨.uchar, 5⟩).bind fun d => cBin .lt d ⟨.uchar, 3⟩)
      = some (cmp true) ∧
    ((printedBin true .sub ⟨.uchar, 3⟩ ⟨.uchar, 5⟩).bind fun d => cBin .lt d ⟨.uchar, 3⟩)
      = some (cmp false) ∧
    ((evalBin .sub (.u8 3) (.u8 5)).bind fun d => evalBin .lt d (.u8 3)) = .ok (.bool false) :=
  ⟨rfl, rfl, rfl⟩

/-- `(a + b) >> 1` with `a = 200`, `b = 100`: C said 150, the subset 22. -/
theorem old_add_shr :
    ((printedBin false .add ⟨.uchar, 200⟩ ⟨.uchar, 100⟩).bind fun d =>
        printedBin false .shr d ⟨.uint, 1⟩) = some ⟨.int, 150⟩ ∧
    ((printedBin true .add ⟨.uchar, 200⟩ ⟨.uchar, 100⟩).bind fun d =>
        printedBin true .shr d ⟨.uint, 1⟩) = some ⟨.uchar, 22⟩ ∧
    ((evalBin .add (.u8 200) (.u8 100)).bind fun d => evalBin .shr d (.u8 1)) = .ok (.u8 22) :=
  ⟨rfl, rfl, rfl⟩

/-- `(a << 1) >> 1` with `a = 128`: without the cast, C kept bit 8 in `int` and said 128; the subset wraps to 0. -/
theorem old_shl_shr :
    ((printedBin false .shl ⟨.uchar, 128⟩ ⟨.uint, 1⟩).bind fun d =>
        printedBin false .shr d ⟨.uint, 1⟩) = some ⟨.int, 128⟩ ∧
    ((printedBin true .shl ⟨.uchar, 128⟩ ⟨.uint, 1⟩).bind fun d =>
        printedBin true .shr d ⟨.uint, 1⟩) = some ⟨.uchar, 0⟩ ∧
    ((evalBin .shl (.u8 128) (.u8 1)).bind fun d => evalBin .shr d (.u8 1)) = .ok (.u8 0) :=
  ⟨rfl, rfl, rfl⟩

end IntC
end Codegen
