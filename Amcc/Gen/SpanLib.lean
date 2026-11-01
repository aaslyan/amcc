import Amcc.CSubset.Wf
import Amcc.CSubset.AllocClosure

/-!
# A library over read-only byte spans (card `span-lib`)

Fixed CSubset functions over spans, written once and printed into any
program that calls them (`withLib`): `span_eq`, `span_find_byte`, and the
decimal parsers `span_parse_u64_ok`/`span_parse_u64` and
`span_parse_i64_ok`/`span_parse_i64`. They read only through spans: no
writes, no allocation, no calls; every loop is a `forN` over the span's
length.

A parser is two functions, a predicate and a value, because CSubset returns
only scalars, has no address of a local, and no `u64` is free to be a
sentinel. Both run one loop, `digitsLoop`.

Here: the functions, their pure models on `List UInt8` (`findByte`,
`stepLim`, `digits`, `parseU64`, `parseI64`), and the requirement
properties, stated in `Nat`/`Int` from what the functions are for, not from
the loop (`parseU64_eq`, `parseI64_eq`, `findByte_*`, `eq_iff`). The call
specifications are in `Amcc/View/SpanLib.lean`.
-/

namespace Amcc.Gen.SpanLib

open CSubset

private def rv (x : Ident) : Expr := .rd (.var x)
private def setv (x : Ident) (e : Expr) : Stmt := .assign (.var x) e

/-! ## The functions -/

/-- `span_eq`'s body. -/
def eqBody : List Stmt := [
  setv "n" (.spanLen (rv "a")),
  .cond (.bin .ne (rv "n") (.spanLen (rv "b"))) (.ret (some (.lit (.bool false)))) .skip,
  .forN "i" (.var "n") (Stmt.block [
    .cond (.bin .ne (.spanAt (rv "a") (rv "i")) (.spanAt (rv "b") (rv "i")))
      (setv "ok" (.lit (.bool false))) .skip]),
  .ret (some (rv "ok"))]

/-- `bool span_eq(amcc_span a, amcc_span b)`: same length, same bytes. -/
def eqDef : FunDef :=
  { name := "span_eq", params := [("a", .span), ("b", .span)], ret := some (.scalar .bool),
    locals := [{ name := "ok", ty := .scalar .bool, init := .lit (.bool true) },
               LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32],
    body := Stmt.block eqBody }

/-- `span_find_byte`'s body: `r` stays `n` until the first hit. -/
def findBody : List Stmt := [
  setv "n" (.spanLen (rv "s")),
  setv "r" (rv "n"),
  .forN "i" (.var "n") (Stmt.block [
    .cond (.bin .eq (rv "r") (rv "n"))
      (.cond (.bin .eq (.spanAt (rv "s") (rv "i")) (rv "c")) (setv "r" (rv "i")) .skip) .skip]),
  .ret (some (rv "r"))]

/-- `uint32_t span_find_byte(amcc_span s, uint8_t c)`: the index of the first
`c`, or the length. -/
def findByteDef : FunDef :=
  { name := "span_find_byte", params := [("s", .span), ("c", .scalar .u8)],
    ret := some (.scalar .u32),
    locals := [LocalDef.zeroed "r" .u32, LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32],
    body := Stmt.block findBody }

/-- A parse fails: `ok = false; acc = 0;`. -/
def failS : Stmt := Stmt.block [setv "ok" (.lit (.bool false)), setv "acc" (.lit (.u64 0))]

/-- One byte of the digit loop, while `ok`. -/
def digitBody : List Stmt := [
  setv "c" (.spanAt (rv "t") (rv "i")),
  .cond (.bin .lt (rv "c") (.lit (.u8 48))) failS
    (.cond (.bin .lt (.lit (.u8 57)) (rv "c")) failS
      (Stmt.block [
        setv "d" (.bin .sub (.cast .u64 (rv "c")) (.lit (.u64 48))),
        .cond (.bin .lt (.bin .div (.bin .sub (rv "lim") (rv "d")) (.lit (.u64 10))) (rv "acc"))
          failS
          (setv "acc" (.bin .add (.bin .mul (rv "acc") (.lit (.u64 10))) (rv "d")))]))]

/-- **The digit loop** over the span `t`, values at most `lim`: on exit `ok`
says whether `t` is one or more digits of value `≤ lim`, and `acc` holds
the value (`0` if not). -/
def digitsLoop : List Stmt := [
  setv "n" (.spanLen (rv "t")),
  setv "ok" (.bin .lt (.lit (.u32 0)) (rv "n")),
  .forN "i" (.var "n") (Stmt.block [.cond (rv "ok") (Stmt.block digitBody) .skip])]

/-- `UINT64_MAX`. -/
def u64Max : UInt64 := 18446744073709551615

/-- The parsers' locals; `lim` starts at `lim0`. -/
def parseLocals (lim0 : UInt64) : List LocalDef :=
  [{ name := "t", ty := .span, init := rv "s" }, LocalDef.zeroed "n" .u32,
   LocalDef.zeroed "i" .u32, LocalDef.zeroed "c" .u8, LocalDef.zeroed "d" .u64,
   LocalDef.zeroed "acc" .u64, { name := "lim", ty := .scalar .u64, init := .lit (.u64 lim0) },
   LocalDef.zeroed "ok" .bool]

/-- `bool span_parse_u64_ok(amcc_span s)`: `s` is one or more decimal digits
of value below 2^64. -/
def parseU64OkDef : FunDef :=
  { name := "span_parse_u64_ok", params := [("s", .span)], ret := some (.scalar .bool),
    locals := parseLocals u64Max, body := Stmt.block (digitsLoop ++ [.ret (some (rv "ok"))]) }

/-- `uint64_t span_parse_u64(amcc_span s)`: that value, `0` if not. -/
def parseU64Def : FunDef :=
  { name := "span_parse_u64", params := [("s", .span)], ret := some (.scalar .u64),
    locals := parseLocals u64Max, body := Stmt.block (digitsLoop ++ [.ret (some (rv "acc"))]) }

/-- The sign of `span_parse_i64*`: a leading `-` moves `t` past it and
allows `2^63`; `lim = 2^63` is how the value function knows the sign. -/
def signPrefix : List Stmt := [
  .cond (.bin .lt (.lit (.u32 0)) (.spanLen (rv "s")))
    (.cond (.bin .eq (.spanAt (rv "s") (.lit (.u32 0))) (.lit (.u8 45)))
      (Stmt.block [
        setv "t" (.spanSub (rv "s") (.lit (.u32 1))
          (.bin .sub (.spanLen (rv "s")) (.lit (.u32 1)))),
        setv "lim" (.lit (.u64 9223372036854775808))]) .skip) .skip]

/-- `bool span_parse_i64_ok(amcc_span s)`: `s` is an optional `-` and one
or more digits, of value in `[-2^63, 2^63)`. -/
def parseI64OkDef : FunDef :=
  { name := "span_parse_i64_ok", params := [("s", .span)], ret := some (.scalar .bool),
    locals := parseLocals 9223372036854775807,
    body := Stmt.block (signPrefix ++ digitsLoop ++ [.ret (some (rv "ok"))]) }

/-- `uint64_t span_parse_i64(amcc_span s)`: that value in two's complement,
`0` if not. -/
def parseI64Def : FunDef :=
  { name := "span_parse_i64", params := [("s", .span)], ret := some (.scalar .u64),
    locals := parseLocals 9223372036854775807,
    body := Stmt.block (signPrefix ++ digitsLoop ++ [
      .cond (.bin .eq (rv "lim") (.lit (.u64 9223372036854775808)))
        (setv "acc" (.bin .sub (.lit (.u64 0)) (rv "acc"))) .skip,
      .ret (some (rv "acc"))]) }

/-- The library. -/
def defs : List FunDef :=
  [eqDef, findByteDef, parseU64OkDef, parseU64Def, parseI64OkDef, parseI64Def]

/-- **`p` with the library functions it calls and does not define**, first,
since a function is declared before its callers. The library functions call
nothing, so one pass is enough. -/
def withLib (p : Program) : Program :=
  let called := p.funs.flatMap (·.body.callees)
  { p with funs := defs.filter (fun d =>
      called.contains d.name && !(p.funs.any (·.name == d.name))) ++ p.funs }

/-- checked by: `lake build` -/
example : Wf.check { structs := [], globals := [], funs := defs } = [] := rfl

/-! ## The models -/

/-- The bytes a span `(P, o, n)` sees over an array holding `bs`. -/
def win (bs : List UInt8) (o n : Nat) : List UInt8 := (bs.drop o).take n

/-- The index of the first `c` in `w`, `w.length` if there is none. -/
def findByte (c : UInt8) : List UInt8 → Nat
  | [] => 0
  | x :: xs => if x = c then 0 else findByte c xs + 1

/-- One byte of the digit loop, with the machine's operations: a non-digit
or a value past `L` fails, and failure stays. -/
def stepLim (L : UInt64) : Option UInt64 → UInt8 → Option UInt64
  | none, _ => none
  | some a, c =>
    if c < 48 then none
    else if 57 < c then none
    else if (L - (c.toUInt64 - 48)) / 10 < a then none
    else some (a * 10 + (c.toUInt64 - 48))

/-- The digit loop: `none` on the empty span. -/
def digits (L : UInt64) (w : List UInt8) : Option UInt64 :=
  if w = [] then none else w.foldl (stepLim L) (some 0)

/-- What `span_parse_u64*` compute. -/
def parseU64 (w : List UInt8) : Option UInt64 := digits u64Max w

/-- What `span_parse_i64*` compute: the two's complement `u64`. -/
def parseI64 : List UInt8 → Option UInt64
  | 45 :: t => (digits 9223372036854775808 t).map (0 - ·)
  | w => digits 9223372036854775807 w

/-! ## The requirement, in `Nat` and `Int` -/

/-- An ASCII decimal digit. -/
def isDigit (c : UInt8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The decimal value of a digit string, from `a`, in `Nat`. -/
def decFrom (a : Nat) (w : List UInt8) : Nat := w.foldl (fun a c => 10 * a + (c.toNat - 48)) a

/-- The decimal value of a digit string, in `Nat`. -/
def decVal (w : List UInt8) : Nat := decFrom 0 w

/-- A `u64` read as a signed 64-bit integer (two's complement). -/
def toInt64 (v : UInt64) : Int := if v.toNat < 2 ^ 63 then v.toNat else v.toNat - 2 ^ 64

/-- **What `span_parse_i64` is for**: an optional `-`, then one or more
digits, of value in `[-2^63, 2^63)`. -/
def i64Req : List UInt8 → Option Int
  | 45 :: t =>
    if t ≠ [] ∧ (∀ c ∈ t, isDigit c = true) ∧ -2 ^ 63 ≤ -(decVal t : Int) ∧
      -(decVal t : Int) < 2 ^ 63 then some (-(decVal t : Int)) else none
  | w =>
    if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ -2 ^ 63 ≤ (decVal w : Int) ∧
      (decVal w : Int) < 2 ^ 63 then some (decVal w : Int) else none

#guard parseU64 "18446744073709551615".toUTF8.toList = some 18446744073709551615
#guard parseU64 "18446744073709551616".toUTF8.toList = none
#guard parseU64 "000123".toUTF8.toList = some 123
#guard parseU64 [] = none
#guard parseU64 "12a".toUTF8.toList = none
#guard (parseI64 "-9223372036854775808".toUTF8.toList).map toInt64 = some (-9223372036854775808)
#guard parseI64 "-9223372036854775809".toUTF8.toList = none
#guard parseI64 "9223372036854775808".toUTF8.toList = none
#guard parseI64 "-".toUTF8.toList = none
#guard findByte 3 [1, 2, 3, 3] = 2 ∧ findByte 9 [1, 2] = 2

/-! ## The requirement properties -/

theorem decFrom_cons (a : Nat) (c : UInt8) (w : List UInt8) :
    decFrom a (c :: w) = decFrom (10 * a + (c.toNat - 48)) w := by
  simp only [decFrom, List.foldl_cons]

theorem decFrom_ge (a : Nat) (w : List UInt8) : a ≤ decFrom a w := by
  induction w generalizing a with
  | nil => exact Nat.le_refl _
  | cons c w ih =>
    rw [decFrom_cons]
    exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left a (by decide)) (Nat.le_add_right _ _))
      (ih _)

/-- One step of the digit loop, in `Nat`. -/
theorem stepLim_some {L : UInt64} (hL : 9 ≤ L.toNat) (a : UInt64) (c : UInt8) :
    stepLim L (some a) c = if isDigit c = true ∧ 10 * a.toNat + (c.toNat - 48) ≤ L.toNat
      then some (UInt64.ofNat (10 * a.toNat + (c.toNat - 48))) else none := by
  have hc := c.toNat_lt
  have hLt := L.toNat_lt
  have hat := a.toNat_lt
  simp only [stepLim, isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt,
    UInt64.lt_iff_toNat_lt]
  by_cases h1 : c.toNat < 48
  · simp only [show (48 : UInt8).toNat = 48 from rfl, h1, if_true]
    rw [if_neg (by omega)]
  by_cases h2 : 57 < c.toNat
  · simp only [show (48 : UInt8).toNat = 48 from rfl, show (57 : UInt8).toNat = 57 from rfl,
      h1, h2, if_false, if_true]
    rw [if_neg (by omega)]
  simp only [show (48 : UInt8).toNat = 48 from rfl, show (57 : UInt8).toNat = 57 from rfl,
    h1, h2, if_false]
  have hd : (c.toUInt64 - 48).toNat = c.toNat - 48 := by
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le]; simp [UInt8.toNat_toUInt64]; omega)]
    simp [UInt8.toNat_toUInt64]
  have hq : ((L - (c.toUInt64 - 48)) / 10).toNat = (L.toNat - (c.toNat - 48)) / 10 := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hd]; omega),
      hd]
    rfl
  rw [hq]
  by_cases h3 : (L.toNat - (c.toNat - 48)) / 10 < a.toNat
  · rw [if_pos h3, if_neg (by omega)]
  · rw [if_neg h3, if_pos (by omega)]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_mul, hd, UInt64.toNat_ofNat']
    rw [show (10 : UInt64).toNat = 10 from rfl,
      Nat.mod_eq_of_lt (show a.toNat * 10 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat * 10 + (c.toNat - 48) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 10 * a.toNat + (c.toNat - 48) < 2 ^ 64 by omega)]
    omega

theorem foldl_stepLim_none (L : UInt64) (w : List UInt8) : w.foldl (stepLim L) none = none := by
  induction w with
  | nil => rfl
  | cons c w ih => exact ih

/-- The digit loop from `a`, in `Nat`. -/
theorem foldl_stepLim {L : UInt64} (hL : 9 ≤ L.toNat) (w : List UInt8) (a : Nat)
    (ha : a ≤ L.toNat) :
    w.foldl (stepLim L) (some (UInt64.ofNat a)) =
      if (∀ c ∈ w, isDigit c = true) ∧ decFrom a w ≤ L.toNat
      then some (UInt64.ofNat (decFrom a w)) else none := by
  have hLt := L.toNat_lt
  induction w generalizing a with
  | nil => simp [decFrom, ha]
  | cons c w ih =>
    rw [List.foldl_cons, stepLim_some hL, decFrom_cons]
    have hat : (UInt64.ofNat a).toNat = a := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [hat]
    by_cases h : isDigit c = true ∧ 10 * a + (c.toNat - 48) ≤ L.toNat
    · rw [if_pos h, ih _ h.2]
      simp only [List.mem_cons, forall_eq_or_imp, h.1, true_and]
    · rw [if_neg h, foldl_stepLim_none, if_neg]
      intro ⟨h1, h2⟩
      exact h ⟨h1 c (List.mem_cons_self ..), Nat.le_trans (decFrom_ge _ _) h2⟩

/-- **The digit loop, in `Nat`**: one or more digits of value at most `L`. -/
theorem digits_eq {L : UInt64} (hL : 9 ≤ L.toNat) (w : List UInt8) :
    digits L w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w ≤ L.toNat
      then some (UInt64.ofNat (decVal w)) else none := by
  unfold digits
  by_cases hw : w = []
  · simp [hw]
  · rw [if_neg hw, show (0 : UInt64) = UInt64.ofNat 0 from rfl, foldl_stepLim hL w 0 (by omega)]
    simp only [decVal, ne_eq, hw, not_false_eq_true, true_and]

/-- **`span_parse_u64`'s requirement**: it succeeds exactly on one or more
decimal digits of value below 2^64, with that value. -/
theorem parseU64_eq (w : List UInt8) :
    parseU64 w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w < 2 ^ 64
      then some (UInt64.ofNat (decVal w)) else none := by
  rw [parseU64, digits_eq (by decide)]
  simp only [show u64Max.toNat = 2 ^ 64 - 1 from rfl]
  by_cases h : w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w < 2 ^ 64
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, by omega⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1, by omega⟩)]

theorem parseU64_some {w : List UInt8} {v : UInt64} (h : parseU64 w = some v) :
    v.toNat = decVal w := by
  rw [parseU64_eq] at h
  split at h
  · next hc =>
    cases h; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hc.2.2
  · cases h

theorem parseU64_none (w : List UInt8) :
    parseU64 w = none ↔ w = [] ∨ (∃ c ∈ w, isDigit c = false) ∨ 2 ^ 64 ≤ decVal w := by
  rw [parseU64_eq]
  split
  · next hc =>
    simp only [reduceCtorEq, false_iff]
    rintro (h | ⟨c, hc', hd⟩ | h)
    · exact hc.1 h
    · rw [hc.2.1 c hc'] at hd; cases hd
    · omega
  · next hc =>
    simp only [true_iff]
    by_cases h1 : w = []
    · exact .inl h1
    by_cases h2 : ∀ c ∈ w, isDigit c = true
    · exact .inr (.inr (by
        apply Nat.le_of_not_lt; intro h3; exact hc ⟨h1, h2, h3⟩))
    · refine .inr (.inl ?_)
      simp only [Classical.not_forall] at h2
      obtain ⟨c, hc', hd⟩ := h2
      exact ⟨c, hc', by simpa using hd⟩

theorem toInt64_ofNat {v : Nat} (h : v < 2 ^ 63) : toInt64 (UInt64.ofNat v) = v := by
  unfold toInt64
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos h]

theorem toInt64_neg {v : Nat} (h : v ≤ 2 ^ 63) : toInt64 (0 - UInt64.ofNat v) = -(v : Int) := by
  unfold toInt64
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rfl
  have hv' : (UInt64.ofNat v).toNat = v := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have e : (0 - UInt64.ofNat v).toNat = 2 ^ 64 - v := by
    simp only [UInt64.toNat_sub, hv', UInt64.toNat_zero]
    omega
  rw [e, if_neg (by omega)]
  omega

/-- **`span_parse_i64`'s requirement**: read as a signed integer, it is the
value of an optional `-` and one or more digits, when that value lies in
`[-2^63, 2^63)`; it fails otherwise. -/
theorem parseI64_eq (w : List UInt8) : (parseI64 w).map toInt64 = i64Req w := by
  have hneg : ∀ t : List UInt8, (parseI64 (45 :: t)).map toInt64 = i64Req (45 :: t) := by
    intro t
    simp only [parseI64, i64Req]
    rw [digits_eq (by decide)]
    simp only [show (9223372036854775808 : UInt64).toNat = 2 ^ 63 from rfl]
    by_cases h : t ≠ [] ∧ (∀ c ∈ t, isDigit c = true) ∧ decVal t ≤ 2 ^ 63
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, by omega, by omega⟩]
      simp only [Option.map_some, toInt64_neg h.2.2]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1, by omega⟩)]
      rfl
  have hpos : ∀ w : List UInt8, (∀ t, w ≠ 45 :: t) →
      (parseI64 w).map toInt64 = i64Req w := by
    intro w hw
    have e1 : parseI64 w = digits 9223372036854775807 w := by
      unfold parseI64; split
      · next t => exact absurd rfl (hw t)
      · rfl
    have e2 : i64Req w = if w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧
        -2 ^ 63 ≤ (decVal w : Int) ∧ (decVal w : Int) < 2 ^ 63 then some (decVal w : Int)
        else none := by
      unfold i64Req; split
      · next t => exact absurd rfl (hw t)
      · simp
    rw [e1, e2, digits_eq (by decide)]
    simp only [show (9223372036854775807 : UInt64).toNat = 2 ^ 63 - 1 from rfl]
    by_cases h : w ≠ [] ∧ (∀ c ∈ w, isDigit c = true) ∧ decVal w ≤ 2 ^ 63 - 1
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, by omega, by omega⟩]
      simp only [Option.map_some, toInt64_ofNat (show decVal w < 2 ^ 63 by omega)]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1, by omega⟩)]
      rfl
  rcases w with _ | ⟨c, t⟩
  · exact hpos [] (fun _ h => List.noConfusion h)
  · by_cases hc : c = 45
    · subst hc; exact hneg t
    · exact hpos _ (fun _ h => hc (List.cons.inj h).1)

/-! ## `span_find_byte` and `span_eq` -/

theorem findByte_le (c : UInt8) (w : List UInt8) : findByte c w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih => unfold findByte; split <;> simp; omega

/-- **The byte found is `c`.** -/
theorem findByte_getElem {c : UInt8} {w : List UInt8} (h : findByte c w < w.length) :
    w[findByte c w]? = some c := by
  induction w with
  | nil => cases h
  | cons x w ih =>
    unfold findByte at h ⊢
    split
    · next hx => simp [hx]
    · next hx =>
      rw [if_neg hx] at h
      simpa using ih (by simp at h; omega)

/-- **No earlier byte is `c`.** -/
theorem findByte_first {c : UInt8} {w : List UInt8} {j : Nat} (h : j < findByte c w) :
    w[j]? ≠ some c := by
  induction w generalizing j with
  | nil => cases h
  | cons x w ih =>
    unfold findByte at h
    split at h
    · cases h
    · next hx =>
      cases j with
      | zero => simpa using hx
      | succ j => simpa using ih (by omega)

/-- **It is the length exactly when `c` is absent.** -/
theorem findByte_eq_length {c : UInt8} {w : List UInt8} : findByte c w = w.length ↔ c ∉ w := by
  induction w with
  | nil => simp [findByte]
  | cons x w ih =>
    unfold findByte
    split
    · next hx => simp [hx]
    · next hx =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, ih, List.mem_cons, not_or]
      exact ⟨fun h => ⟨fun e => hx e.symm, h⟩, fun h => h.2⟩

/-- **`span_eq`'s requirement**: same length and the same byte at every index. -/
theorem eq_iff (a b : List UInt8) :
    decide (a = b) = true ↔ a.length = b.length ∧ ∀ i < a.length, a[i]? = b[i]? := by
  simp only [decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hl, h⟩
    apply List.ext_getElem? 
    intro i
    by_cases hi : i < a.length
    · exact h i hi
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Amcc.Gen.SpanLib
