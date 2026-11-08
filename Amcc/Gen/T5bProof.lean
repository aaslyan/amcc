import Amcc.Gen.T5b
import Amcc.Gen.SsimPrint
import Amcc.Gen.BitfldProof

/-!
# `fdec`, `numstr`, `substr`: the call specifications (card `t5b`)

Memory level, as `Smallstr`'s and `ssim-read`'s: the row at `o` holds the
field; each theorem says what the call returns and what it writes.

* `numstr`: the string `w` (`Smallstr.Rep`); `Getnum` returns `numV z w` (the
  parse, `0` when it fails), `GetnumOk` returns `numOk z w`; `numOk_iff`
  says what that means in `Nat`; `SetnumMaybe` writes `numText z rhs` when it
  fits (`setnum_spec`), and `getnum_setnum` reads it back.
-/

namespace Amcc.Gen.T5b

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.SpanLib (parseU64 parseI64 parseU64Def parseU64OkDef parseI64Def parseI64OkDef win isDigit decVal)

/-! ## `numstr` -/

section numstr

variable (z : Ns)

/-- What the checker guarantees: a `u32` or `u64` number, `i64` stored as `u64`. -/
def Ns.Valid : Prop := (z.t = .u32 ∨ z.t = .u64) ∧ (z.signed = true → z.t = .u64)

instance : Decidable z.Valid := by unfold Ns.Valid; infer_instance

def Ns.parseDef : FunDef := if z.signed then parseI64Def else parseU64Def
def Ns.okDef : FunDef := if z.signed then parseI64OkDef else parseU64OkDef

/-- The parse of the string (span-lib's models). -/
def Ns.parse (w : List UInt8) : Option UInt64 := if z.signed then parseI64 w else parseU64 w

/-- The number's value, as the type's value. -/
def Ns.valOf (x : UInt64) : Value := if z.t = .u64 then .u64 x else .u32 x.toUInt32

/-- **What `Getnum` returns**: the parse, `0` when it fails. -/
def numV (w : List UInt8) : Value := z.valOf ((z.parse w).getD 0)

/-- **What `GetnumOk` returns**: the string is empty, or parses to a value of the type. -/
def numOk (w : List UInt8) : Bool :=
  w.isEmpty || (match z.parse w with
    | some x => z.t != .u32 || decide (x.toNat ≤ 2 ^ 32 - 1)
    | none => false)

variable {z} {p : Program} {m : Mem} {o : Path} {w : List UInt8}

theorem parse_call (hP : lookupFun p z.parseFn = .ok z.parseDef) (hR : Smallstr.Rep z.fld z.N m o w)
    (loc : Env) (hrow : loc.get? "row" = some (.ptr o)) (d : Nat) :
    ME m loc z.span (.span (fldPath o z.fld) 0 w.length) ∧
    callAt p d m z.parseFn [.span (fldPath o z.fld) 0 w.length] = .ok (m, some (.u64 ((z.parse w).getD 0))) := by
  obtain ⟨bsf, h1, h2, h3, hwin, hsp⟩ := SsimPrint.me_strSpan (owner := z.owner) hrow hR
  refine ⟨hsp, ?_⟩
  have hn : w.length < 4294967296 := by have := Smallstr.rep_bound hR; omega
  unfold Ns.parseFn Ns.parseDef at hP
  unfold Ns.parseFn Ns.parse
  cases hs : z.signed <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at hP ⊢
  · have := SpanLibMem.parseU64_mspec (d := d) (o := 0) (n := w.length) hP h1 (by omega) hn
    rwa [hwin] at this
  · have := SpanLibMem.parseI64_mspec (d := d) (o := 0) (n := w.length) hP h1 (by omega) hn
    rwa [hwin] at this

theorem ok_call (hP : lookupFun p z.okFn = .ok z.okDef) (hR : Smallstr.Rep z.fld z.N m o w)
    (d : Nat) :
    callAt p d m z.okFn [.span (fldPath o z.fld) 0 w.length] = .ok (m, some (.bool (z.parse w).isSome)) := by
  obtain ⟨bsf, h1, h2, h3, hwin, -⟩ := SsimPrint.me_strSpan (owner := z.owner) (loc := [("row", .ptr o)]) rfl hR
  have hn : w.length < 4294967296 := by have := Smallstr.rep_bound hR; omega
  unfold Ns.okFn Ns.okDef at hP
  unfold Ns.okFn Ns.parse
  cases hs : z.signed <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at hP ⊢
  · have := SpanLibMem.parseU64Ok_mspec (d := d) (o := 0) (n := w.length) hP h1 (by omega) hn
    rwa [hwin] at this
  · have := SpanLibMem.parseI64Ok_mspec (d := d) (o := 0) (n := w.length) hP h1 (by omega) hn
    rwa [hwin] at this

theorem me_ofV (hv : z.Valid) {loc : Env} {e : Expr} {x : UInt64} (he : ME m loc e (.u64 x)) :
    ME m loc (z.ofV e) (z.valOf x) := by
  unfold Ns.ofV Ns.valOf
  rcases hv.1 with h | h <;> simp only [h, beq_self_eq_true, if_true, reduceCtorEq, if_false]
  · exact me_cast he rfl
  · exact he

/-- **`Getnum()`**: the parse of the string (`numV`); memory unchanged. -/
theorem getnum_spec (hv : z.Valid) (hlk : lookupFun p (z.fn "Getnum") = .ok (getnumDef z))
    (hP : lookupFun p z.parseFn = .ok z.parseDef) (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
    callAt p (d + 1) m (z.fn "Getnum") [.ptr o] = .ok (m, some (numV z w)) := by
  obtain ⟨hsp, hc⟩ := parse_call hP hR [("row", .ptr o), ("v", .u64 0)] rfl d
  refine mr_callR (fr := [("row", .ptr o), ("v", .u64 0)]) hlk rfl rfl ?_
  refine mr_call (x := "v") rfl (mapM_evalExpr_cons hsp mapM_evalExpr_nil) hc ?_
  exact mr_ret (me_ofV hv (ev_var rfl)) rfl

/-- The count byte: `0` exactly for the empty string. -/
theorem me_cnt0 (hR : Smallstr.Rep z.fld z.N m o w) {loc : Env} (hrow : loc.get? "row" = some (.ptr o)) :
    ME m loc (eq (.rd (rowF ("n_" ++ z.fld))) (u8l 0)) (.bool w.isEmpty) := by
  obtain ⟨bs, k, -, hc, hI, rfl⟩ := hR
  refine me_bin (by decide) (by decide) (ev_pq hrow hc) rfl ?_
  have hl := Smallstr.absRpascal_length hI
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq]
  cases hw : (Templates.Smallstr.absRpascal bs k.toNat) with
  | nil => rw [hw] at hl; simp at hl; simp [← UInt8.toNat_inj, hl.symm]
  | cons a t =>
    rw [hw] at hl; simp at hl
    simp only [List.isEmpty_cons]
    cases h : (k == Nat.toUInt8 0)
    · rfl
    · have := congrArg UInt8.toNat (beq_iff_eq.mp h); simp at this; omega

/-- **`GetnumOk()`**: whether the string is empty or a number of the type
(`numOk`); memory unchanged. -/
theorem getnumOk_spec (hv : z.Valid) (hlk : lookupFun p (z.fn "GetnumOk") = .ok (getnumOkDef z))
    (hO : lookupFun p z.okFn = .ok z.okDef) (hP : lookupFun p z.parseFn = .ok z.parseDef)
    (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
    callAt p (d + 1) m (z.fn "GetnumOk") [.ptr o] = .ok (m, some (.bool (numOk z w))) := by
  rcases hv with ⟨ht | ht, hsg⟩
  · have hs : z.signed = false := by cases h : z.signed; rfl; exact absurd (hsg h) (by rw [ht]; decide)
    have hfr : buildFrame m (getnumOkDef z) [.ptr o] = .ok [("row", .ptr o), ("b", .bool false), ("v", .u64 0)] := by
      simp [buildFrame, getnumOkDef, ht, bindParams, rowP, boolL, u64L, LocalDef.zeroed]; rfl
    refine mr_callR hlk hfr (by simp only [getnumOkDef, ht]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    refine mr_cond (me_cnt0 hR rfl) ?_
    by_cases he : w.isEmpty
    · rw [he]; simp only [if_true]
      exact mr_blk (mr_ret rfl (by rw [show numOk z w = true by simp [numOk, he]]; rfl))
    · rw [Bool.not_eq_true] at he; rw [he]; simp only [Bool.false_eq_true, if_false]
      refine mr_skip ?_
      have hc := (parse_call hP hR [("row", .ptr o)] rfl d).2
      unfold Ns.parseFn Ns.parse at hc; rw [hs] at hc
      refine mr_call (x := "b") rfl (mapM_evalExpr_cons (parse_call hP hR _ rfl d).1 mapM_evalExpr_nil)
        (ok_call hO hR d) ?_
      refine mr_call (x := "v") rfl (mapM_evalExpr_cons (parse_call hP hR _ rfl d).1 mapM_evalExpr_nil) hc ?_
      refine mr_ret (me_land (ev_var rfl) (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
      simp only [outV, Option.some.injEq, Value.bool.injEq, numOk, he, Bool.false_or, ht]
      have hp' : z.parse w = parseU64 w := by simp [Ns.parse, hs]
      rw [hp']
      cases parseU64 w <;> simp [UInt64.le_iff_toNat_le]
  · have hfr : buildFrame m (getnumOkDef z) [.ptr o] = .ok [("row", .ptr o), ("b", .bool false)] := by
      simp [buildFrame, getnumOkDef, ht, bindParams, rowP, boolL, LocalDef.zeroed]; rfl
    refine mr_callR hlk hfr (by simp only [getnumOkDef, ht]; rfl) ?_
    simp only [List.cons_append, List.nil_append]
    refine mr_cond (me_cnt0 hR rfl) ?_
    by_cases he : w.isEmpty
    · rw [he]; simp only [if_true]
      exact mr_blk (mr_ret rfl (by rw [show numOk z w = true by simp [numOk, he]]; rfl))
    · rw [Bool.not_eq_true] at he; rw [he]; simp only [Bool.false_eq_true, if_false]
      refine mr_skip ?_
      refine mr_call (x := "b") rfl (mapM_evalExpr_cons (parse_call hP hR _ rfl d).1 mapM_evalExpr_nil)
        (ok_call hO hR d) ?_
      refine mr_ret (ev_var rfl) ?_
      simp only [outV, Option.some.injEq, Value.bool.injEq, numOk, he, Bool.false_or, ht]
      cases z.parse w <;> simp

/-- The value as `i64`: the `u64`, or the `u32` widened. -/
def Ns.wide (x : UInt64) : UInt64 := if z.t = .u64 then x else x.toUInt32.toUInt64

/-- **`Geti64()`**: `Getnum`'s value as `i64`; memory unchanged. -/
theorem geti64_spec (hv : z.Valid) (hlk : lookupFun p (z.fn "Geti64") = .ok (geti64Def z))
    (hG : lookupFun p (z.fn "Getnum") = .ok (getnumDef z))
    (hP : lookupFun p z.parseFn = .ok z.parseDef) (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
    callAt p (d + 2) m (z.fn "Geti64") [.ptr o] = .ok (m, some (.u64 (z.wide ((z.parse w).getD 0)))) := by
  have hc := getnum_spec hv hG hP hR d
  rcases hv with ⟨ht | ht, hsg⟩
  · refine mr_callR (fr := [("row", .ptr o), ("v", .u32 0)]) hlk
      (by simp [buildFrame, geti64Def, ht, bindParams, rowP, LocalDef.zeroed]; rfl)
      (by simp only [geti64Def]; rfl) ?_
    refine mr_call (x := "v") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hc ?_
    simp only [numV, Ns.valOf, ht, reduceCtorEq, if_false]
    refine mr_ret (me_cast (ev_var rfl) rfl) ?_
    simp [Ns.wide, ht]; rfl
  · refine mr_callR (fr := [("row", .ptr o), ("v", .u64 0)]) hlk
      (by simp [buildFrame, geti64Def, ht, bindParams, rowP, LocalDef.zeroed]; rfl)
      (by simp only [geti64Def]; rfl) ?_
    refine mr_call (x := "v") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hc ?_
    simp only [numV, Ns.valOf, ht, if_true]
    refine mr_ret (by simp only [beq_self_eq_true, if_true]; exact ev_var rfl) ?_
    simp [Ns.wide, ht]; rfl

/-- **`GetnumDflt(dflt)`**: the value when it is valid, `dflt` otherwise;
memory unchanged. -/
theorem getnumDflt_spec (hv : z.Valid) (hlk : lookupFun p (z.fn "GetnumDflt") = .ok (getnumDfltDef z))
    (hG : lookupFun p (z.fn "Getnum") = .ok (getnumDef z)) (hK : lookupFun p (z.fn "GetnumOk") = .ok (getnumOkDef z))
    (hO : lookupFun p z.okFn = .ok z.okDef) (hP : lookupFun p z.parseFn = .ok z.parseDef)
    (hR : Smallstr.Rep z.fld z.N m o w) (dflt : Value) (d : Nat) :
    callAt p (d + 2) m (z.fn "GetnumDflt") [.ptr o, dflt] =
      .ok (m, some (if numOk z w then numV z w else dflt)) := by
  have hc := getnum_spec hv hG hP hR d
  have hk := getnumOk_spec hv hK hO hP hR d
  rcases hv with ⟨ht | ht, hsg⟩
  · refine mr_callR (fr := [("row", .ptr o), ("dflt", dflt), ("b", .bool false), ("v", .u32 0)]) hlk
      (by simp [buildFrame, getnumDfltDef, ht, bindParams, rowP, boolL, LocalDef.zeroed]; rfl)
      (by simp only [getnumDfltDef]; rfl) ?_
    refine mr_call (x := "b") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hk ?_
    refine mr_call (x := "v") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hc ?_
    exact mr_ret (SsimPrint.me_condE (ev_var rfl) (ev_var rfl) (ev_var rfl)) rfl
  · refine mr_callR (fr := [("row", .ptr o), ("dflt", dflt), ("b", .bool false), ("v", .u64 0)]) hlk
      (by simp [buildFrame, getnumDfltDef, ht, bindParams, rowP, boolL, LocalDef.zeroed]; rfl)
      (by simp only [getnumDfltDef]; rfl) ?_
    refine mr_call (x := "b") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hk ?_
    refine mr_call (x := "v") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil) hc ?_
    exact mr_ret (SsimPrint.me_condE (ev_var rfl) (ev_var rfl) (ev_var rfl)) rfl

end numstr

end Amcc.Gen.T5b

namespace Amcc.Gen.T5b

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.Bitfld (ofN)

/-! ## `fdec`: `GetScale`, `GetInt` -/

section fdec

variable (q : Fd)

/-- The field's width. -/
def Fd.w : Nat := Dmmeta.bitfldBits q.t

/-- What the checker guarantees: a `u32` or `u64` field (`i64` is `u64`),
`1 ≤ nplace` and `10^nplace` within the reader's limit. -/
def Fd.Valid : Prop :=
  (q.t = .u32 ∨ q.t = .u64) ∧ (q.signed = true → q.t = .u64) ∧ 1 ≤ q.np ∧ q.S ≤ q.L

instance : Decidable q.Valid := by unfold Fd.Valid Fd.S Fd.L; infer_instance

/-- The integer part of the field's value `s` (its two's complement for `i64`,
truncated toward zero), as the field's type holds it. -/
def intPart (s : Nat) : Nat :=
  if q.signed ∧ 2 ^ 63 ≤ s then (2 ^ 64 - (2 ^ 64 - s) / q.S) % 2 ^ 64 else s / q.S

variable {q} {p : Program} {m : Mem} {o : Path}

theorem Fd.S_pos : 0 < q.S := Nat.pow_pos (by decide)

theorem Fd.L_lt (hv : q.Valid) : q.L < 2 ^ q.w := by
  obtain ⟨ht | ht, hs, -⟩ := hv <;> unfold Fd.L Fd.w <;> rw [ht]
  · have : q.signed = false := by cases h : q.signed; rfl; exact absurd (hs h) (by rw [ht]; decide)
    simp [this, Dmmeta.bitfldBits]
  · cases q.signed <;> simp [Dmmeta.bitfldBits]

theorem Fd.S_lt (hv : q.Valid) : q.S < 2 ^ q.w := Nat.lt_of_le_of_lt hv.2.2.2 (Fd.L_lt hv)

theorem Fd.t_ne (hv : q.Valid) : q.t ≠ .bool := by rcases hv.1 with h | h <;> rw [h] <;> decide

/-- **`GetScale()`**: `10^nplace`. -/
theorem getScale_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "GetScale") = .ok (getScaleDef q)) (d : Nat) :
    callAt p d m (q.fn "GetScale") [] = .ok (m, some (ofN q.t q.S)) :=
  callAt_ret_read hlk rfl rfl (Bitfld.ev_litOf (Fd.t_ne hv) _) d

/-- **`GetInt()`**: the integer part (`intPart`); memory unchanged. -/
theorem getInt_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "GetInt") = .ok (getIntDef q))
    {s : Nat} (hs : s < 2 ^ q.w) (hr : rdP m o q.fld = some (ofN q.t s)) (d : Nat) :
    callAt p d m (q.fn "GetInt") [.ptr o] = .ok (m, some (ofN q.t (intPart q s))) := by
  have hrow : Env.get? [("row", Value.ptr o)] "row" = some (.ptr o) := rfl
  refine callAt_ret_read hlk rfl rfl ?_ d
  have hS := Fd.S_lt hv
  have hS0 := Fd.S_pos (q := q)
  cases hsg : q.signed
  · rw [if_neg (by decide)]
    refine ev_bin_ok (by decide) (by decide) (ev_pq hrow hr) (Bitfld.ev_litOf (Fd.t_ne hv) _) ?_
    rw [Bitfld.div_ofN (Fd.t_ne hv) hs hS hS0]
    simp [intPart, hsg]
  · have ht : q.t = .u64 := hv.2.1 hsg
    have hw : q.w = 64 := by unfold Fd.w; rw [ht]; rfl
    rw [ht] at hr; rw [hw] at hS hs
    rw [if_pos rfl]
    have hc := SsimPrint.me_condE (m := m) (loc := [("row", .ptr o)])
      (c := lt (.rd (rowF q.fld)) (u64l (2 ^ 63))) (β := decide (s < 2 ^ 63))
      (a := .bin .div (.rd (rowF q.fld)) (u64l q.S))
      (b := sub (u64l 0) (.bin .div (sub (u64l 0) (.rd (rowF q.fld))) (u64l q.S)))
      (va := .u64 (s.toUInt64 / q.S.toUInt64))
      (vb := .u64 (0 - (0 - s.toUInt64) / q.S.toUInt64))
      (me_bin (by decide) (by decide) (ev_pq hrow hr) rfl (by
        simp [evalBin, ofN, UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt hs]))
      (me_bin (by decide) (by decide) (ev_pq hrow hr) rfl (by
        have : q.S.toUInt64 ≠ 0 := by
          intro h; have := congrArg UInt64.toNat h; simp [Nat.mod_eq_of_lt hS] at this; omega
        simp [evalBin, evalDivMod, ofN, u64l, this]))
      (me_bin (by decide) (by decide) rfl (me_bin (w := .u64 ((0 - s.toUInt64) / q.S.toUInt64))
        (by decide) (by decide)
        (me_bin (w := .u64 (0 - s.toUInt64)) (by decide) (by decide) rfl (ev_pq hrow hr) (by simp [evalBin, ofN]))
        rfl (by
          have : q.S.toUInt64 ≠ 0 := by
            intro h; have := congrArg UInt64.toNat h; simp [Nat.mod_eq_of_lt hS] at this; omega
          simp [evalBin, evalDivMod, this])) (by simp [evalBin]))
    refine hc.trans ?_
    congr 1
    simp only [intPart, hsg, true_and, ofN, ht]
    have hSm : q.S % 2 ^ 64 = q.S := Nat.mod_eq_of_lt hS
    by_cases h : s < 2 ^ 63
    · rw [decide_eq_true h, if_pos rfl, if_neg (by omega)]
      congr 1; apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_div, Nat.mod_eq_of_lt hs, hSm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs)]
    · rw [decide_eq_false h, if_neg (by decide), if_pos (by omega)]
      congr 1; apply UInt64.toNat_inj.mp
      have h1 : (0 - s.toUInt64).toNat = 2 ^ 64 - s := by
        rw [UInt64.toNat_sub, UInt64.toNat_zero]; simp [Nat.mod_eq_of_lt hs]; omega
      have h2 : ((0 - s.toUInt64) / q.S.toUInt64).toNat = (2 ^ 64 - s) / q.S := by
        rw [UInt64.toNat_div, h1]; simp [hSm]
      rw [UInt64.toNat_sub, UInt64.toNat_zero, h2]
      simp

end fdec

end Amcc.Gen.T5b

namespace Amcc.Gen.T5b

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.SpanLib (win)
open Amcc.View (byteAt)

/-! ## `substr`: `Pathcomp` on indices -/

section substr

/-- One index of a step's search: `j` is in the window and holds `c`, and
(from the left) nothing was found before it. -/
def scanAcc (v : List UInt8) (st en c : Nat) (fromR : Bool) (acc : Option Nat) (j : Nat) : Option Nat :=
  if st ≤ j ∧ j < en ∧ (fromR = true ∨ acc = none) ∧ v.getD j 0 = c.toUInt8 then some j else acc

/-- A step's search over the first `i` indices. -/
def scanTo (v : List UInt8) (st en c : Nat) (fromR : Bool) (i : Nat) : Option Nat :=
  (List.range i).foldl (scanAcc v st en c fromR) none

/-- **A step's search**: the first (from the left) or last (from the right)
index of `c` in the window `st … en - 1`, if any. -/
def scan (v : List UInt8) (st en c : Nat) (fromR : Bool) : Option Nat := scanTo v st en c fromR v.length

/-- **One step of `Pathcomp`** on the window `(st, en)`: the part left or
right of the byte found; not found, the byte is taken to be at the far end
(`amc`'s rule), so the left part from the left is everything, the right part
nothing, and the other way round from the right. -/
def step1 (v : List UInt8) (se : Nat × Nat) (s : Nat × Bool × Bool) : Nat × Nat :=
  match scan v se.1 se.2 s.1 s.2.1 with
  | some k => if s.2.2 then (k + 1, se.2) else (se.1, k)
  | none => if s.2.1 then (if s.2.2 then se else (se.1, se.1)) else (if s.2.2 then (se.2, se.2) else se)

/-- **`Pathcomp(v, steps)`, as a window** `(st, en)` of `v`. -/
def pcomp (v : List UInt8) (steps : List (Nat × Bool × Bool)) : Nat × Nat :=
  steps.foldl (step1 v) (0, v.length)

theorem scanTo_succ (v : List UInt8) (st en c : Nat) (fromR : Bool) (i : Nat) :
    scanTo v st en c fromR (i + 1) = scanAcc v st en c fromR (scanTo v st en c fromR i) i := by
  simp [scanTo, List.range_succ, List.foldl_append]

theorem scanTo_mem (v : List UInt8) (st en c : Nat) (fromR : Bool) :
    ∀ i x, scanTo v st en c fromR i = some x → st ≤ x ∧ x < en
  | 0, x, h => by simp [scanTo] at h
  | i + 1, x, h => by
    rw [scanTo_succ] at h
    unfold scanAcc at h
    split at h
    · next hc => cases h; omega
    · exact scanTo_mem v st en c fromR i x h

theorem step1_le (v : List UInt8) {st en : Nat} (h : st ≤ en) (s : Nat × Bool × Bool) :
    (step1 v (st, en) s).1 ≤ (step1 v (st, en) s).2 ∧ (step1 v (st, en) s).2 ≤ en := by
  unfold step1
  cases hs : scan v st en s.1 s.2.1 with
  | some k =>
    have := scanTo_mem v st en s.1 s.2.1 _ k hs
    simp only
    split <;> simp <;> omega
  | none => simp only; split <;> split <;> simp <;> omega

theorem pcomp_le (v : List UInt8) : ∀ (steps : List (Nat × Bool × Bool)) (st en : Nat), st ≤ en →
    (steps.foldl (step1 v) (st, en)).1 ≤ (steps.foldl (step1 v) (st, en)).2 ∧
    (steps.foldl (step1 v) (st, en)).2 ≤ en
  | [], st, en, h => by simp [h]
  | s :: ss, st, en, h => by
    simp only [List.foldl_cons]
    have h1 := step1_le v h s
    have := pcomp_le v ss (step1 v (st, en) s).1 (step1 v (st, en) s).2 h1.1
    exact ⟨this.1, Nat.le_trans this.2 h1.2⟩

#guard pcomp "a.b.c".toUTF8.toList [(46, true, false)] = (0, 3)
#guard pcomp "a.b.c".toUTF8.toList [(46, true, true)] = (4, 5)
#guard pcomp "abc".toUTF8.toList [(46, false, true)] = (3, 3)
#guard pcomp "a/b.c".toUTF8.toList [(47, false, true), (46, false, false)] = (2, 3)

/-! ### The steps, on memory -/

/-- `Get2`'s frame. -/
def gFrame (sv nV stV enV iV kV fdV : Value) : Env :=
  [("s", sv), ("n", nV), ("st", stV), ("en", enV), ("i", iV), ("k", kV), ("fd", fdV)]

abbrev u32v (x : Nat) : Value := .u32 (UInt32.ofNat x)

variable {q : Program} {cl : Cl} {m : Mem}

theorem u32v_toNat {x : Nat} (h : x < 4294967296) : (UInt32.ofNat x).toNat = x := UInt32.toNat_ofNat_of_lt' h

theorem me_le32 {loc : Env} {a b : Expr} {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296)
    (ha : ME m loc a (u32v x)) (hb : ME m loc b (u32v y)) : ME m loc (le a b) (.bool (decide (x ≤ y))) :=
  me_bin (by decide) (by decide) ha hb (by simp [evalBin, UInt32.le_iff_toNat_le, u32v_toNat hx, u32v_toNat hy])

theorem me_lt32 {loc : Env} {a b : Expr} {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296)
    (ha : ME m loc a (u32v x)) (hb : ME m loc b (u32v y)) : ME m loc (lt a b) (.bool (decide (x < y))) :=
  me_bin (by decide) (by decide) ha hb (by simp [evalBin, UInt32.lt_iff_toNat_lt, u32v_toNat hx, u32v_toNat hy])

theorem me_from {loc : Env} (fromR fd : Bool) (h : ME m loc (rv "fd") (.bool fd)) :
    ME m loc (if fromR then bl true else lnot (rv "fd")) (.bool (fromR || !fd)) := by
  cases fromR
  · exact me_lnot h
  · rfl

theorem me_condF {loc : Env} {c a b : Expr} {vb : Value} (hc : ME m loc c (.bool false)) (hb : ME m loc b vb) :
    ME m loc (.cond c a b) vb := by
  unfold ME at *; simp only [evalExpr, hc, bind, Except.bind]; exact hb

theorem me_far {loc : Env} (fromR : Bool) {st en : Nat} (hs : loc.get? "st" = some (u32v st))
    (he : loc.get? "en" = some (u32v en)) :
    ME m loc (if fromR then rv "st" else rv "en") (u32v (if fromR then st else en)) := by
  cases fromR
  · exact ev_var he
  · exact ev_var hs

theorem getD_win {bs : List UInt8} {o n j : Nat} (hin : o + n ≤ bs.length) (hj : j < n) :
    (win bs o n).getD j 0 = byteAt bs (o + j) := by
  rw [List.getD_eq_getElem?_getD, Amcc.View.SpanLib.win_getElem? hin hj]; rfl

/-- **One step**, from the window `(st, en)`: the window `step1` gives. -/
theorem step_mr {P : Path} {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : o + n ≤ bs.length) (hn : n < 4294967296) (s : Nat × Bool × Bool) {st en : Nat}
    (hse : st ≤ en) (hen : en ≤ n) {iV kV fdV : Value} {as : List Stmt} {Q : Env → Outcome → Prop}
    (hk : ∀ iV kV fdV, MR q cl as m (gFrame (.span P o n) (u32v n) (u32v (step1 (win bs o n) (st, en) s).1)
      (u32v (step1 (win bs o n) (st, en) s).2) iV kV fdV) Q) :
    MR q cl (stepS s ++ as) m (gFrame (.span P o n) (u32v n) (u32v st) (u32v en) iV kV fdV) Q := by
  obtain ⟨c, fromR, toR⟩ := s
  simp only [stepS, List.cons_append, List.nil_append]
  refine mr_svar rfl rfl ?_
  have hb : evalIndex (m.toStore ((gFrame (.span P o n) (u32v n) (u32v st) (u32v en) iV kV fdV).set "fd"
      (.bool false))) (.var "n") = .ok n := by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [u32v_toNat hn]
  have hvl : (win bs o n).length = n := Amcc.View.SpanLib.win_length hin
  have hvg : ∀ j, j < n → (win bs o n).getD j 0 = byteAt bs (o + j) := fun j hj => getD_win hin hj
  generalize win bs o n = v at hk hvl hvg
  refine mr_forN (n := n) hb
    (fun j loc => ∃ iV kV, loc = gFrame (.span P o n) (u32v n) (u32v st) (u32v en) iV kV
        (.bool (scanTo v st en c fromR j).isSome) ∧ ∀ x, scanTo v st en c fromR j = some x → kV = u32v x)
    ⟨iV, kV, rfl, by simp [scanTo]⟩ (fun j loc hj ⟨iV, kV, hloc, hkx⟩ => ?_) (fun loc ⟨iV, kV, hloc, hkx⟩ => ?_)
  · subst hloc
    have hj32 : j < 4294967296 := by omega
    have hst : st < 4294967296 := by omega
    have hen' : en < 4294967296 := by omega
    have hbyte : ME m (gFrame (.span P o n) (u32v n) (u32v st) (u32v en) (u32v j) kV
          (.bool (scanTo v st en c fromR j).isSome))
        (eq (.spanAt (rv "s") (rv "i")) (u8l c)) (.bool (byteAt bs (o + j) == c.toUInt8)) := by
      refine me_bin (by decide) (by decide) (me_spanAt (ev_var rfl) (ev_var rfl) hB hin ?_) rfl ?_
      · rw [u32v_toNat hj32]; exact hj
      · rw [u32v_toNat hj32]; simp [evalBin]
    have hcond := me_land (me_land (me_le32 (a := rv "st") (b := rv "i") hst hj32 (ev_var rfl) (ev_var rfl))
        (me_lt32 (a := rv "i") (b := rv "en") hj32 hen' (ev_var rfl) (ev_var rfl)))
      (me_land (me_from fromR _ (ev_var rfl)) hbyte)
    have hv := hvg j hj
    by_cases h : st ≤ j ∧ j < en ∧ (fromR = true ∨ scanTo v st en c fromR j = none) ∧ byteAt bs (o + j) = c.toUInt8
    · have htrue : (decide (st ≤ j) && decide (j < en) &&
          ((fromR || !(scanTo v st en c fromR j).isSome) && (byteAt bs (o + j) == c.toUInt8))) = true := by
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp only [h1, h2, h4, decide_true, Bool.true_and, beq_self_eq_true, Bool.and_true]
        rcases h3 with h3 | h3 <;> simp [h3]
      rw [htrue] at hcond
      refine mr_cond hcond ?_
      simp only [if_true]
      mstep
      mstep
      mstep
      have : scanTo v st en c fromR (j + 1) = some j := by
        rw [scanTo_succ]; unfold scanAcc; rw [if_pos (by rw [hv]; exact h)]
      refine mr_nil ⟨rfl, u32v j, u32v j, by rw [this]; rfl, fun x hx => ?_⟩
      rw [this] at hx; cases hx; rfl
    · have hfalse : (decide (st ≤ j) && decide (j < en) &&
          ((fromR || !(scanTo v st en c fromR j).isSome) && (byteAt bs (o + j) == c.toUInt8))) = false := by
        cases hb1 : (decide (st ≤ j) && decide (j < en) &&
          ((fromR || !(scanTo v st en c fromR j).isSome) && (byteAt bs (o + j) == c.toUInt8)))
        · rfl
        · exfalso; apply h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, beq_iff_eq] at hb1
          exact ⟨hb1.1.1, hb1.1.2, hb1.2.1, hb1.2.2⟩
      rw [hfalse] at hcond
      refine mr_cond hcond ?_
      simp only [Bool.false_eq_true, if_false]
      mstep
      have : scanTo v st en c fromR (j + 1) = scanTo v st en c fromR j := by
        rw [scanTo_succ]; unfold scanAcc; rw [if_neg (by rw [hv]; exact h)]
      refine mr_nil ⟨rfl, u32v j, kV, by rw [this]; rfl, fun x hx => hkx x (this ▸ hx)⟩
  · subst hloc
    have hsc : scanTo v st en c fromR n = scan v st en c fromR := by
      simp only [scan, hvl]
    rw [hsc] at hkx ⊢
    have hst : st < 4294967296 := by omega
    have hen' : en < 4294967296 := by omega
    cases hs : scan v st en c fromR with
    | some x =>
      have hx := scanTo_mem v st en c fromR n x (hsc ▸ hs)
      have hkV := hkx x hs
      subst hkV
      simp only [hs, Option.isSome_some]
      cases toR
      · refine mr_svar rfl (SsimPrint.me_condE (ev_var rfl) (ev_var rfl) (me_far fromR rfl rfl)) ?_
        have e : step1 v (st, en) (c, fromR, false) = (st, x) := by simp [step1, hs]
        simp only [if_true]
        have := hk (u32v n) (u32v x) (.bool true)
        rw [e] at this
        exact this
      · refine mr_svar rfl (SsimPrint.me_condE (ev_var rfl)
          (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl) (me_far fromR rfl rfl)) ?_
        have e : step1 v (st, en) (c, fromR, true) = (x + 1, en) := by simp [step1, hs]
        simp only [if_true]
        have := hk (u32v n) (u32v x) (.bool true)
        rw [e] at this
        have h1 : UInt32.ofNat x + 1 = UInt32.ofNat (x + 1) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, u32v_toNat (by omega), u32v_toNat (by omega)]; simp; omega
        simp only [evalBin] at *
        rw [show (UInt32.ofNat x + UInt32.ofNat 1) = UInt32.ofNat (x + 1) by rw [← h1]; rfl]
        exact this
    | none =>
      simp only [hs, Option.isSome_none]
      cases fromR <;> cases toR
      all_goals
        refine mr_svar rfl (me_condF (ev_var rfl) (ev_var rfl)) ?_
        have := hk (u32v n) kV (.bool false)
        simp only [step1, hs] at this
        exact this

/-- **The steps**, from the window `(st, en)`. -/
theorem steps_mr {P : Path} {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : o + n ≤ bs.length) (hn : n < 4294967296) {as : List Stmt} {Q : Env → Outcome → Prop} :
    ∀ (ss : List (Nat × Bool × Bool)) (st en : Nat) (iV kV fdV : Value), st ≤ en → en ≤ n →
    (∀ iV kV fdV, MR q cl as m (gFrame (.span P o n) (u32v n) (u32v (ss.foldl (step1 (win bs o n)) (st, en)).1)
      (u32v (ss.foldl (step1 (win bs o n)) (st, en)).2) iV kV fdV) Q) →
    MR q cl (ss.flatMap stepS ++ as) m (gFrame (.span P o n) (u32v n) (u32v st) (u32v en) iV kV fdV) Q
  | [], st, en, iV, kV, fdV, _, _, hk => by simpa using hk iV kV fdV
  | s :: ss, st, en, iV, kV, fdV, hse, hen, hk => by
    rw [List.flatMap_cons, List.append_assoc]
    have h1 := step1_le (win bs o n) hse s
    exact step_mr hB hin hn s hse hen (fun iV kV fdV =>
      steps_mr hB hin hn ss _ _ iV kV fdV h1.1 (Nat.le_trans h1.2 hen) (by simpa using hk))

variable (b : Sb)

/-- **`Get2(s)`**: the window `pcomp` names, as a span of `s`'s array;
memory unchanged. -/
theorem get2_spec (hlk : lookupFun q (b.fn "Get2") = .ok (get2Def b)) {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (d : Nat) :
    callAt q d m (b.fn "Get2") [.span P o n] =
      .ok (m, some (.span P (o + (pcomp (win bs o n) b.steps).1)
        ((pcomp (win bs o n) b.steps).2 - (pcomp (win bs o n) b.steps).1))) := by
  have hvl : (win bs o n).length = n := Amcc.View.SpanLib.win_length hin
  refine mr_callR (fr := gFrame (.span P o n) (.u32 0) (.u32 0) (.u32 0) (.u32 0) (.u32 0) (.bool false)) hlk rfl
    (by simp only [get2Def]; rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine mr_svar rfl (me_spanLen (ev_var rfl)) ?_
  refine mr_svar rfl (ev_var rfl) ?_
  have hpl := pcomp_le (win bs o n) b.steps 0 n (Nat.zero_le _)
  exact steps_mr hB hin hn b.steps 0 n (.u32 0) (.u32 0) (.bool false) (Nat.zero_le _) (Nat.le_refl _)
    (fun iV kV fdV => by
      have e : pcomp (win bs o n) b.steps = b.steps.foldl (step1 (win bs o n)) (0, n) := by
        simp only [pcomp, hvl]
      rw [← e] at hpl ⊢
      have hst : (pcomp (win bs o n) b.steps).1 < 4294967296 := by omega
      have hen : (pcomp (win bs o n) b.steps).2 < 4294967296 := by omega
      refine mr_ret (me_spanSub (ev_var rfl) (ev_var rfl)
        (me_bin (w := u32v ((pcomp (win bs o n) b.steps).2 - (pcomp (win bs o n) b.steps).1))
          (by decide) (by decide) (ev_var rfl) (ev_var rfl) ?_) ?_) ?_
      · simp only [evalBin, u32v, Except.ok.injEq, Value.u32.injEq]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, u32v_toNat hst, u32v_toNat hen]; omega),
          u32v_toNat hst, u32v_toNat hen, u32v_toNat (by omega)]
      · rw [u32v_toNat hst, u32v_toNat (by omega)]; omega
      · rw [u32v_toNat hst, u32v_toNat (by omega)]; rfl)

/-- **`Get()`**: the window `pcomp` names of the source string `w`, as a span
of the source's array; memory unchanged. -/
theorem get_spec (hlk : lookupFun q (b.fn "Get") = .ok (getDef b)) (hG : lookupFun q (b.fn "Get2") = .ok (get2Def b))
    {N : Nat} {o : Path} {w : List UInt8} (hR : Smallstr.Rep b.src N m o w) (d : Nat) :
    callAt q (d + 1) m (b.fn "Get") [.ptr o] =
      .ok (m, some (.span (fldPath o b.src) (pcomp w b.steps).1 ((pcomp w b.steps).2 - (pcomp w b.steps).1))) := by
  obtain ⟨bsf, h1, h2, h3, hwin, hsp⟩ := SsimPrint.me_strSpan (owner := b.owner) (loc := [("row", .ptr o)]) rfl hR
  have hn : w.length < 4294967296 := by have := Smallstr.rep_bound hR; omega
  have hc := get2_spec b hG (m := m) (P := fldPath o b.src) (bs := bsf) (o := 0) (n := w.length) h1
    (by omega) hn d
  rw [hwin, Nat.zero_add] at hc
  have hfr : buildFrame m (getDef b) [.ptr o] = .ok [("row", .ptr o), ("r", .span (fldPath o b.src) 0 w.length)] := by
    simp only [buildFrame, getDef, bindParams, rowP, List.foldlM_cons, List.foldlM_nil]
    simp only [bind, Except.bind]
    unfold ME at hsp
    rw [hsp]; rfl
  refine mr_callR hlk hfr (by simp only [getDef]; rfl) ?_
  obtain ⟨-, -, -, -, -, hsp2⟩ := SsimPrint.me_strSpan (owner := b.owner)
    (loc := [("row", .ptr o), ("r", .span (fldPath o b.src) 0 w.length)]) rfl hR
  refine mr_call (x := "r") rfl (mapM_evalExpr_cons hsp2 mapM_evalExpr_nil) hc ?_
  exact mr_ret (ev_var rfl) rfl

end substr

end Amcc.Gen.T5b
