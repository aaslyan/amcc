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
    (hP : lookupFun p z.parseFn = .ok z.parseDef) {m : Mem} {o : Path} {w : List UInt8}
    (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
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
    {m : Mem} {o : Path} {w : List UInt8} (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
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
    (hP : lookupFun p z.parseFn = .ok z.parseDef) {m : Mem} {o : Path} {w : List UInt8}
    (hR : Smallstr.Rep z.fld z.N m o w) (d : Nat) :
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
    {m : Mem} {o : Path} {w : List UInt8} (hR : Smallstr.Rep z.fld z.N m o w) (dflt : Value) (d : Nat) :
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
  (q.t = .u32 ∨ q.t = .u64) ∧ (q.signed = true → q.t = .u64) ∧ 1 ≤ q.np ∧ q.np ≤ 18 ∧ q.S ≤ q.L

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

theorem Fd.S_lt (hv : q.Valid) : q.S < 2 ^ q.w := Nat.lt_of_le_of_lt hv.2.2.2.2 (Fd.L_lt hv)

theorem Fd.t_ne (hv : q.Valid) : q.t ≠ .bool := by rcases hv.1 with h | h <;> rw [h] <;> decide

/-- **`GetScale()`**: `10^nplace`. -/
theorem getScale_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "GetScale") = .ok (getScaleDef q)) {m : Mem} (d : Nat) :
    callAt p d m (q.fn "GetScale") [] = .ok (m, some (ofN q.t q.S)) :=
  callAt_ret_read hlk rfl rfl (Bitfld.ev_litOf (Fd.t_ne hv) _) d

/-- **`GetInt()`**: the integer part (`intPart`); memory unchanged. -/
theorem getInt_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "GetInt") = .ok (getIntDef q))
    {m : Mem} {o : Path} {s : Nat} (hs : s < 2 ^ q.w) (hr : rdP m o q.fld = some (ofN q.t s)) (d : Nat) :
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
theorem get2_spec (hlk : lookupFun q (b.fn "Get2") = .ok (get2Def b)) {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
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
    {m : Mem} {N : Nat} {o : Path} {w : List UInt8} (hR : Smallstr.Rep b.src N m o w) (d : Nat) :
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

namespace Amcc.Gen.T5b

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.Bitfld (ofN)
open Amcc.Gen.SsimLib (decStr decNZ wr lineTy)
open Amcc.Gen.SsimPrint (wrM wr_wr wr_length putU64_spec readMem_wrM_self pwrites_wrM)

/-! ## `fdec`: `Print` -/

section fdecPrint

/-- `k` decimal digits of `f`, leading zeros kept (`f < 10^k`). -/
def padDec : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, f => padDec k (f / 10) ++ [UInt8.ofNat (f % 10 + 48)]

theorem padDec_length : ∀ k f, (padDec k f).length = k
  | 0, _ => rfl
  | k + 1, f => by simp [padDec, padDec_length k]

/-- **`10^k + f` in decimal is `1` and `f`'s `k` digits.** -/
theorem decStr_pow_add : ∀ (k f : Nat), f < 10 ^ k → decStr (10 ^ k + f) = 49 :: padDec k f
  | 0, f, h => by
    have : f = 0 := by simpa using h
    subst this
    simp only [Nat.pow_zero, Nat.add_zero, padDec]
    unfold decStr; rw [if_neg (by decide), SsimLib.decNZ, if_neg (by decide), SsimLib.decNZ, if_pos rfl]; rfl
  | k + 1, f, h => by
    have hne : 10 ^ (k + 1) + f ≠ 0 := by have := Nat.pow_pos (n := k + 1) (show 0 < 10 by decide); omega
    have hd : (10 ^ (k + 1) + f) / 10 = 10 ^ k + f / 10 := by
      rw [Nat.pow_succ]; omega
    have hm : (10 ^ (k + 1) + f) % 10 = f % 10 := by rw [Nat.pow_succ]; omega
    have hlt : f / 10 < 10 ^ k := by rw [Nat.pow_succ] at h; omega
    have hih := decStr_pow_add k (f / 10) hlt
    have hne' : 10 ^ k + f / 10 ≠ 0 := by have := Nat.pow_pos (n := k) (show 0 < 10 by decide); omega
    unfold decStr at hih ⊢
    rw [if_neg hne, SsimLib.decNZ, if_neg hne, hd, hm]
    rw [if_neg hne'] at hih
    rw [hih]; rfl

/-- One step of the trailing-zero strip: `(f, k)` to `(f / 10, k - 1)` when the last digit is `0`. -/
def stripStep (x : Nat × Nat) : Nat × Nat := if x.1 % 10 = 0 then (x.1 / 10, x.2 - 1) else x

/-- `j` steps of the strip. -/
def stripZ : Nat → Nat × Nat → Nat × Nat
  | 0, x => x
  | j + 1, x => stripStep (stripZ j x)

variable (q : Fd)

/-- The fraction `f` (`< 10^nplace`) as printed: `.` and all `nplace` digits
(`fixedfmt:Y`); without its trailing zeros, and nothing at all for `0`
(`fixedfmt:N`). -/
def fracText (f : Nat) : List UInt8 :=
  if q.fixed then 46 :: padDec q.np f
  else if f = 0 then []
  else 46 :: padDec (stripZ q.np (f, q.np)).2 (stripZ q.np (f, q.np)).1

/-- The sign and the magnitude of the field's value `s`. -/
def Fd.neg (s : Nat) : Bool := q.signed && decide (2 ^ 63 ≤ s)
def Fd.mag (s : Nat) : Nat := if q.neg s then 2 ^ 64 - s else s

/-- **What `Print` writes for the value `s`**: `-` for a negative `i64`, the
integer part, then the fraction (`fracText`). -/
def decText (s : Nat) : List UInt8 :=
  (if q.neg s then [45] else []) ++ decStr (q.mag s / q.S) ++ fracText q (q.mag s % q.S)

#guard decText { owner := "", fld := "", t := .u64, signed := true, np := 2, fixed := false } 12345 = "123.45".toUTF8.toList
#guard decText { owner := "", fld := "", t := .u64, signed := true, np := 2, fixed := false } 12300 = "123".toUTF8.toList
#guard decText { owner := "", fld := "", t := .u64, signed := true, np := 2, fixed := false } (2 ^ 64 - 5) = "-0.05".toUTF8.toList
#guard decText { owner := "", fld := "", t := .u32, signed := false, np := 3, fixed := true } 1230 = "1.230".toUTF8.toList
#guard decText { owner := "", fld := "", t := .u32, signed := false, np := 3, fixed := true } 0 = "0.000".toUTF8.toList
#guard decText { owner := "", fld := "", t := .u32, signed := false, np := 1, fixed := false } 0 = "0".toUTF8.toList

/-! ### The strip, in `Nat` -/

theorem stripZ_inv (f k : Nat) (hf : f ≠ 0) (hk : f < 10 ^ k) :
    ∀ j, (stripZ j (f, k)).1 ≠ 0 ∧ (stripZ j (f, k)).1 < 10 ^ (stripZ j (f, k)).2
  | 0 => ⟨hf, hk⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := stripZ_inv f k hf hk j
    simp only [stripZ, stripStep]
    split
    · next h =>
      have hk1 : 1 ≤ (stripZ j (f, k)).2 := by
        rcases Nat.eq_zero_or_pos (stripZ j (f, k)).2 with e | e
        · rw [e] at h2; simp at h2; omega
        · exact e
      refine ⟨by omega, ?_⟩
      have : 10 ^ (stripZ j (f, k)).2 = 10 ^ ((stripZ j (f, k)).2 - 1) * 10 := by
        rw [← Nat.pow_succ]; congr 1; omega
      simp only
      omega
    · exact ⟨h1, h2⟩

theorem stripZ_le (f k : Nat) : ∀ j, (stripZ j (f, k)).2 ≤ k
  | 0 => Nat.le_refl _
  | j + 1 => by
    have := stripZ_le f k j
    simp only [stripZ, stripStep]; split <;> simp <;> omega

theorem pow_div10 {k : Nat} (h : 1 ≤ k) : 10 ^ k / 10 = 10 ^ (k - 1) := by
  have : 10 ^ k = 10 ^ (k - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [this]; simp

/-! ### The call -/

variable {q} {p : Program} {m : Mem} {o : Path}

/-- `Print`'s frame. -/
def prF (o Q : Path) (posV vV frV pV kV rV : Value) (tl : Env) : Env :=
  [("row", .ptr o), ("out", .ptr Q), ("pos", posV), ("v", vV), ("fr", frV), ("p", pV), ("k", kV), ("r", rV)] ++ tl

theorem ex_sv {c : Cl} {as : List Stmt} {Q : CSubset.Store → Outcome → Prop} {loc : Env} {x : Ident}
    {e : Expr} {v0 w : Value} (hx : loc.get? x = some v0) (he : ME m loc e w)
    (k : Ex p c as (m.toStore (loc.set x w)) Q) : Ex p c (.assign (.var x) e :: as) (m.toStore loc) Q :=
  ex_cons (x_set_var hx he) k

theorem u64_ofNat_toNat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' h

/-- The writes after the integer part: `.` and the fraction's `k` digits of
`f`, as `10^k + f` with its `1` overwritten. -/
theorem print_tail (hlk64 : lookupFun p "ssim_put_u64" = .ok SsimLib.putU64Def) {d : Nat}
    {Q : Path} {bs : List UInt8} {m1 : Mem} (hQ : readMem m1 Q = some (.arr (bs.map .u8)))
    (hb : bs.length < 4294967296) {r f k : Nat} (hf : f < 10 ^ k) (hk : k ≤ 18)
    (hr : r + 1 + k ≤ bs.length) {o : Path} {posV vV kV : Value} {tl : Env}
    {R : Mem → Option Value → Prop}
    (hR : ∀ m', readMem m' Q = some (.arr ((wr bs r (46 :: padDec k f)).map .u8)) → PWrites (· = Q) m1 m' →
      R m' (some (u32v (r + 1 + k)))) :
    Ex p (cl p (d + 1)) [set (lv "k") (rv "r"), callTo "r" "ssim_put_u64" [rv "out", rv "r", add (rv "fr") (rv "p")],
        putAt "k" (u8l 46), ret (rv "r")]
      (m1.toStore (prF o Q posV vV (.u64 (UInt64.ofNat f)) (.u64 (UInt64.ofNat (10 ^ k))) kV (u32v r) tl))
      (fun σ o => R σ.toMem (outV o)) := by
  have hpk : 10 ^ k ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hk
  have hsum : 10 ^ k + f < 2 ^ 64 := by have : (10 : Nat) ^ 18 < 2 ^ 63 := by decide
                                        omega
  have hds := decStr_pow_add k f hf
  have hdl : (decStr (10 ^ k + f)).length = k + 1 := by rw [hds]; simp [padDec_length]
  refine ex_sv rfl (ev_var rfl) ?_
  obtain ⟨m2, hc2, hQ2, hW2⟩ := putU64_spec (q := p) (d := d) hlk64 hQ (pos := r) (v := UInt64.ofNat (10 ^ k + f))
    (by rw [u64_ofNat_toNat hsum, hdl]; omega) hb
  have hadd : evalBin .add (.u64 (UInt64.ofNat f)) (.u64 (UInt64.ofNat (10 ^ k))) = .ok (.u64 (UInt64.ofNat (10 ^ k + f))) := by
    simp only [evalBin, Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, u64_ofNat_toNat (by omega), u64_ofNat_toNat (by omega), u64_ofNat_toNat hsum]
    omega
  refine ex_cons (x_call_some (x := "r") rfl
    (mapM_evalExpr_cons (ev_var rfl) (mapM_evalExpr_cons (ev_var rfl)
      (mapM_evalExpr_cons (me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) hadd) mapM_evalExpr_nil))) hc2) ?_
  rw [u64_ofNat_toNat hsum] at hQ2 hc2
  rw [hdl] at hc2
  have hr32 : (UInt32.ofNat r).toNat = r := u32v_toNat (by omega)
  have hlen : (wr bs r (decStr (10 ^ k + f))).length = bs.length := wr_length (by rw [hdl]; omega)
  refine ex_cons (SsimPrint.x_set_didx (x := "out") (i := "k") rfl hQ2 rfl
    (by rw [hr32, List.length_map, hlen]; omega) rfl) ?_
  refine ex_ret (x_ret_some (ev_var rfl)) ?_
  simp only [Mem.toStore_toMem, outV]
  rw [u64_ofNat_toNat hsum, hdl, show r + (k + 1) = r + 1 + k by omega]
  refine hR _ ?_ (hW2.trans ?_)
  · rw [readMem_wrM_self hQ2, hr32, ← List.map_set, hds]
    congr 2
    unfold wr
    have hT : (bs.take r).length = r := by simp; omega
    rw [List.append_assoc, List.set_append_right _ _ (by omega), hT, Nat.sub_self]
    simp [List.length_cons]
  · exact pwrites_wrM (W := fun x => x = Q) (PWrites.refl _ _) rfl _

theorem decStr_len_le (n : Nat) (h : n < 2 ^ 64) : (decStr n).length ≤ 20 :=
  SsimPrint.decStr_len_lt (k := 20) (by omega) (by decide)

/-- From the value `v` on: the integer part, then the fraction. -/
theorem print_from (hv : q.Valid) (hlk64 : lookupFun p "ssim_put_u64" = .ok SsimLib.putU64Def) {d : Nat}
    {Q : Path} {bs : List UInt8} {m1 : Mem} (hQ : readMem m1 Q = some (.arr (bs.map .u8)))
    (hb : bs.length < 4294967296) {pos v : Nat} (hv64 : v < 2 ^ 64)
    (hpos : pos + (decStr (v / q.S) ++ fracText q (v % q.S)).length ≤ bs.length) {o : Path} {tl : Env}
    (htl : tl = if q.fixed then [] else [("j", .u32 0)]) {R : Mem → Option Value → Prop}
    (hR : ∀ m', readMem m' Q = some (.arr ((wr bs pos (decStr (v / q.S) ++ fracText q (v % q.S))).map .u8)) →
      PWrites (· = Q) m1 m' → R m' (some (u32v (pos + (decStr (v / q.S) ++ fracText q (v % q.S)).length)))) :
    Ex p (cl p (d + 1)) (printRest q)
      (m1.toStore (prF o Q (u32v pos) (.u64 (UInt64.ofNat v)) (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl))
      (fun σ o => R σ.toMem (outV o)) := by
  obtain ⟨-, -, hnp1, hnp18, hSL⟩ := hv
  have hS := Fd.S_pos (q := q)
  have hL : q.L ≤ 2 ^ 64 - 1 := by unfold Fd.L; split; omega; split <;> omega
  have hSlt : q.S < 2 ^ 64 := by omega
  have hSu : (Nat.toUInt64 q.S).toNat = q.S := u64_ofNat_toNat hSlt
  have hS0 : Nat.toUInt64 q.S ≠ 0 := by intro h; rw [h] at hSu; simp at hSu; omega
  have hmod : ∀ a, a < 2 ^ 64 → evalBin .mod (.u64 (UInt64.ofNat a)) (.u64 (Nat.toUInt64 q.S)) =
      .ok (.u64 (UInt64.ofNat (a % q.S))) := fun a ha => by
    simp only [evalBin, evalDivMod, hS0, if_false, Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp
    simp only [Bool.false_eq_true, if_false]
    rw [UInt64.toNat_mod, u64_ofNat_toNat ha, hSu, u64_ofNat_toNat (by have := Nat.mod_lt a hS; omega)]
  have hdiv : evalBin .div (.u64 (UInt64.ofNat v)) (.u64 (Nat.toUInt64 q.S)) =
      .ok (.u64 (UInt64.ofNat (v / q.S))) := by
    simp only [evalBin, evalDivMod, hS0, if_false, Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp
    simp only [if_true]
    rw [UInt64.toNat_div, u64_ofNat_toNat hv64, hSu, u64_ofNat_toNat (by have := Nat.div_le_self v q.S; omega)]
  have hdl := decStr_len_le (v / q.S) (by have := Nat.div_le_self v q.S; omega)
  have hfS : v % q.S < 10 ^ q.np := Nat.mod_lt _ hS
  unfold printRest
  simp only [List.cons_append, List.nil_append]
  refine ex_sv rfl (me_bin (by decide) (by decide) (ev_var rfl) rfl (hmod v hv64)) ?_
  obtain ⟨m2, hc2, hQ2, hW2⟩ := putU64_spec (q := p) (d := d) hlk64 hQ (pos := pos) (v := UInt64.ofNat (v / q.S))
    (by rw [u64_ofNat_toNat (by have := Nat.div_le_self v q.S; omega)]; simp at hpos; omega) hb
  rw [u64_ofNat_toNat (by have := Nat.div_le_self v q.S; omega)] at hc2 hQ2
  refine ex_cons (x_call_some (x := "r") rfl
    (mapM_evalExpr_cons (ev_var rfl) (mapM_evalExpr_cons (ev_var rfl)
      (mapM_evalExpr_cons (me_bin (by decide) (by decide) (ev_var rfl) rfl hdiv) mapM_evalExpr_nil))) hc2) ?_
  refine ex_sv rfl rfl ?_
  have hl2 : (wr bs pos (decStr (v / q.S))).length = bs.length := wr_length (by simp at hpos; omega)
  -- the rest, from the fraction `f` with `k` digits
  have fin : ∀ (f k : Nat) (tl' : Env), f < 10 ^ k → k ≤ 18 → 46 :: padDec k f = fracText q (v % q.S) →
      ∀ m3, readMem m3 Q = some (.arr ((wr bs pos (decStr (v / q.S))).map .u8)) → PWrites (· = Q) m1 m3 →
      Ex p (cl p (d + 1)) [set (lv "k") (rv "r"), callTo "r" "ssim_put_u64" [rv "out", rv "r", add (rv "fr") (rv "p")],
        putAt "k" (u8l 46), ret (rv "r")]
        (m3.toStore (prF o Q (u32v pos) (.u64 (UInt64.ofNat v)) (.u64 (UInt64.ofNat f)) (.u64 (UInt64.ofNat (10 ^ k)))
          (.u32 0) (u32v (pos + (decStr (v / q.S)).length)) tl'))
        (fun σ o => R σ.toMem (outV o)) := by
    intro f k tl' hf hk hft m3 hQ3 hW3
    have hfl : (fracText q (v % q.S)).length = k + 1 := by rw [← hft]; simp [padDec_length]
    refine print_tail hlk64 hQ3 (by rw [hl2]; exact hb) hf hk
      (by rw [hl2]; simp at hpos; omega) (fun m' h1 h2 => ?_)
    have e := hR m' (by
      rw [h1, hft, ← wr_wr (by rw [hfl]; simp at hpos; omega)]) (hW3.trans h2)
    rw [List.length_append, hfl, show pos + ((decStr (v / q.S)).length + (k + 1)) =
      pos + (decStr (v / q.S)).length + 1 + k by omega] at e
    exact e
  cases hfx : q.fixed
  · -- `fixedfmt:N`
    simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
    simp only [hfx, Bool.false_eq_true, if_false] at htl
    subst htl
    have h0 : ∀ x : Nat, x < 2 ^ 64 → evalBin .eq (.u64 (UInt64.ofNat x)) (.u64 (Nat.toUInt64 0)) =
        .ok (.bool (decide (x = 0))) := fun x hx => by
      simp only [evalBin, Except.ok.injEq, Value.bool.injEq]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg UInt64.toNat h; rw [u64_ofNat_toNat hx] at this; simpa using this
      · intro h; subst h; rfl
    have hfl64 : v % q.S < 2 ^ 64 := by have := Nat.mod_lt v hS; omega
    by_cases hf0 : v % q.S = 0
    · refine ex_cond (β := true) (me_bin (by decide) (by decide) (ev_var rfl) rfl
        (by rw [h0 _ hfl64, hf0]; rfl)) ?_
      simp only [if_true]
      refine ex_blk (ex_ret (x_ret_some (ev_var rfl)) ?_)
      simp only [Mem.toStore_toMem, outV]
      have hft : fracText q (v % q.S) = [] := by simp [fracText, hfx, hf0]
      rw [hft, List.append_nil] at hR
      exact hR m2 hQ2 hW2
    · refine ex_cond (β := false) (me_bin (by decide) (by decide) (ev_var rfl) rfl
        (by rw [h0 _ hfl64]; simp [hf0])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      have hinv := stripZ_inv (v % q.S) q.np hf0 hfS
      refine ex_forN_inv (n := q.np) rfl
        (fun j σ => ∃ jV, σ = m2.toStore (prF o Q (u32v pos) (.u64 (UInt64.ofNat v))
          (.u64 (UInt64.ofNat (stripZ j (v % q.S, q.np)).1)) (.u64 (UInt64.ofNat (10 ^ (stripZ j (v % q.S, q.np)).2)))
          (.u32 0) (u32v (pos + (decStr (v / q.S)).length)) [("j", jV)]))
        (fun j σ hj ⟨jV, hσ⟩ => ?_) ⟨.u32 0, rfl⟩ (fun σ ⟨jV, hσ⟩ => ?_)
      · subst hσ
        obtain ⟨h1, h2⟩ := hinv j
        have hle := stripZ_le (v % q.S) q.np j
        have hpk : 10 ^ (stripZ j (v % q.S, q.np)).2 ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
        have hp18 : (10 : Nat) ^ 18 < 2 ^ 64 := by decide
        simp only [show stripZ (j + 1) (v % q.S, q.np) = stripStep (stripZ j (v % q.S, q.np)) from rfl]
        generalize stripZ j (v % q.S, q.np) = x at h1 h2 hle hpk ⊢
        obtain ⟨F, K⟩ := x
        simp only at h1 h2 hle hpk
        have hF : F < 2 ^ 64 := by omega
        have hm10 : evalBin .mod (.u64 (UInt64.ofNat F)) (.u64 (Nat.toUInt64 10)) = .ok (.u64 (UInt64.ofNat (F % 10))) := by
          simp only [evalBin, evalDivMod]
          rw [if_neg (by decide)]; simp only [Bool.false_eq_true, if_false, Except.ok.injEq, Value.u64.injEq]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mod, u64_ofNat_toNat hF, u64_ofNat_toNat (by omega)]; rw [u64_ofNat_toNat (by omega)]
        have hd10 : ∀ x : Nat, x < 2 ^ 64 → evalBin .div (.u64 (UInt64.ofNat x)) (.u64 (Nat.toUInt64 10)) =
            .ok (.u64 (UInt64.ofNat (x / 10))) := fun x hx => by
          simp only [evalBin, evalDivMod]
          rw [if_neg (by decide)]; simp only [if_true, Except.ok.injEq, Value.u64.injEq]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_div, u64_ofNat_toNat hx, u64_ofNat_toNat (by have := Nat.div_le_self x 10; omega),
            u64_ofNat_toNat (by have := Nat.div_le_self x 10; omega)]
        rw [toStore_setLocal]
        by_cases hz : F % 10 = 0
        · have hK1 : 1 ≤ K := by
            rcases Nat.eq_zero_or_pos K with e | e
            · rw [e] at h2; simp at h2; omega
            · exact e
          refine ex_cond (β := true) (me_bin (by decide) (by decide)
            (me_bin (by decide) (by decide) (ev_var rfl) rfl hm10) rfl (by rw [h0 _ (by omega), hz]; rfl)) ?_
          simp only [if_true]
          refine ex_blk (ex_sv rfl (me_bin (by decide) (by decide) (ev_var rfl) rfl (hd10 F hF)) ?_)
          refine ex_sv rfl (me_bin (by decide) (by decide) (ev_var rfl) rfl (hd10 _ (by omega))) ?_
          refine ex_nil ⟨rfl, u32v j, ?_⟩
          simp only [stripStep, hz, if_true, pow_div10 hK1]
          rfl
        · refine ex_cond (β := false) (me_bin (by decide) (by decide)
            (me_bin (by decide) (by decide) (ev_var rfl) rfl hm10) rfl (by rw [h0 _ (by omega)]; simp [hz])) ?_
          simp only [Bool.false_eq_true, if_false]
          refine ex_cons rfl (ex_nil ⟨rfl, u32v j, ?_⟩)
          simp only [stripStep, hz, if_false]
          rfl
      · subst hσ
        rw [toStore_setLocal]
        obtain ⟨h1, h2⟩ := hinv q.np
        exact fin _ _ _ h2 (Nat.le_trans (stripZ_le _ _ _) hnp18) (by simp [fracText, hfx, hf0]) m2 hQ2 hW2
  · simp only [if_true, List.nil_append]
    exact fin (v % q.S) q.np _ hfS hnp18 (by simp [fracText, hfx]) m2 hQ2 hW2

theorem me_val (hv : q.Valid) {loc : Env} (hrow : loc.get? "row" = some (.ptr o)) {s : Nat} (hs : s < 2 ^ q.w)
    (hr : rdP m o q.fld = some (ofN q.t s)) : ME m loc q.val (.u64 (UInt64.ofNat s)) := by
  unfold Fd.val
  rcases hv.1 with h | h
  · rw [if_neg (by rw [h]; decide)]
    refine me_cast (ev_pq hrow hr) ?_
    rw [Bitfld.cast_ofN (s := q.t) .u64 (by unfold Fd.w at hs; rw [h] at hs ⊢; exact hs)]; rfl
  · rw [if_pos (by rw [h]; rfl)]
    have := ev_pq (m := m) hrow hr
    rw [h] at this; exact this

/-- **`Print(out, pos)`**: the field's value `s` in decimal (`decText`) at
`pos` of the caller's line, the position after it returned; only the line
written. -/
theorem print_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "Print") = .ok (printDef q))
    (hlk64 : lookupFun p "ssim_put_u64" = .ok SsimLib.putU64Def)
    {m : Mem} {o : Path} {s : Nat} (hs : s < 2 ^ q.w) (hr : rdP m o q.fld = some (ofN q.t s))
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8)))
    {pos : Nat} (hpos : pos + (decText q s).length ≤ bs.length) (hb : bs.length < 4294967296) (d : Nat) :
    ∃ m', callAt p (d + 1) m (q.fn "Print") [.ptr o, .ptr Q, u32v pos] =
        .ok (m', some (u32v (pos + (decText q s).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos (decText q s)).map .u8)) ∧ PWrites (· = Q) m m' := by
  have hw64 : 2 ^ q.w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide)
    (by unfold Fd.w; rcases hv.1 with h | h <;> rw [h] <;> decide)
  have hs64 : s < 2 ^ 64 := by omega
  let tl : Env := if q.fixed then [] else [("j", .u32 0)]
  have hfr : buildFrame m (printDef q) [.ptr o, .ptr Q, u32v pos] =
      .ok (prF o Q (u32v pos) (.u64 0) (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl) := by
    simp only [tl]; cases h : q.fixed <;>
      simp [buildFrame, printDef, printLocals, h, bindParams, rowP, u64L, u32L, LocalDef.zeroed, prF] <;> rfl
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d + 1) (fr := prF o Q (u32v pos) (.u64 0) (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl)
    (R := fun m' rv => rv = some (u32v (pos + (decText q s).length)) ∧
      readMem m' Q = some (.arr ((wr bs pos (decText q s)).map .u8)) ∧ PWrites (· = Q) m m')
    hlk hfr rfl (by
      refine ex_sv rfl (me_val hv rfl hs hr) ?_
      unfold printSign
      cases hsg : q.signed
      · simp only [Bool.false_eq_true, if_false, List.nil_append]
        have hd : decText q s = decStr (s / q.S) ++ fracText q (s % q.S) := by
          simp [decText, Fd.neg, Fd.mag, hsg]
        rw [hd] at hpos ⊢
        show Ex p (cl p (d + 1)) (printRest q) (m.toStore (prF o Q (u32v pos) (.u64 (UInt64.ofNat s))
          (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl)) _
        exact print_from (o := o) (pos := pos) (v := s) (tl := tl) hv hlk64 hQ hb hs64 hpos rfl
          (R := fun m' rv => rv = some (u32v (pos + (decStr (s / q.S) ++ fracText q (s % q.S)).length)) ∧
            readMem m' Q = some (.arr ((wr bs pos (decStr (s / q.S) ++ fracText q (s % q.S))).map .u8)) ∧
            PWrites (· = Q) m m')
          (fun m' h1 h2 => ⟨rfl, h1, h2⟩)
      · simp only [if_true, List.cons_append, List.nil_append]
        have hcmp : evalBin .le (.u64 (Nat.toUInt64 (2 ^ 63))) (.u64 (UInt64.ofNat s)) =
            .ok (.bool (decide (2 ^ 63 ≤ s))) := by
          simp [evalBin, UInt64.le_iff_toNat_le, u64_ofNat_toNat hs64]
        by_cases hneg : 2 ^ 63 ≤ s
        · refine ex_cond (β := true) (me_bin (by decide) (by decide) rfl (ev_var rfl)
            (by rw [hcmp, decide_eq_true hneg])) ?_
          simp only [if_true]
          refine ex_blk ?_
          simp only [List.cons_append, List.nil_append]
          have hd : decText q s = 45 :: (decStr ((2 ^ 64 - s) / q.S) ++ fracText q ((2 ^ 64 - s) % q.S)) := by
            simp [decText, Fd.neg, Fd.mag, hsg, hneg]
          rw [hd] at hpos ⊢
          simp only [List.length_cons] at hpos
          have hp32 : (UInt32.ofNat pos).toNat = pos := u32v_toNat (by omega)
          refine ex_cons (SsimPrint.x_set_didx (x := "out") (i := "pos") rfl hQ rfl
            (by rw [hp32, List.length_map]; omega) rfl) ?_
          refine ex_sv rfl (me_bin (w := u32v (pos + 1)) (by decide) (by decide) (ev_var rfl) rfl (by
            simp only [evalBin, Except.ok.injEq, Value.u32.injEq]
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, hp32, u32v_toNat (by omega)]; simp)) ?_
          refine ex_sv rfl (me_bin (w := .u64 (UInt64.ofNat (2 ^ 64 - s))) (by decide) (by decide) rfl (ev_var rfl) (by
            simp only [evalBin, Except.ok.injEq, Value.u64.injEq]
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_sub, u64_ofNat_toNat hs64, u64_ofNat_toNat (by omega)]; simp)) ?_
          have hbs1 : (bs.map Value.u8).set (UInt32.ofNat pos).toNat (.u8 (Nat.toUInt8 45)) =
              (wr bs pos [45]).map Value.u8 := by
            have := SsimPrint.wr_snoc (bs := bs) (pos := pos) (w := []) (by simp; omega) 45
            simp only [List.length_nil, Nat.add_zero, SsimPrint.wr_nil, List.nil_append] at this
            rw [hp32, ← this, List.map_set]; rfl
          have hQ1 := readMem_wrM_self hQ (.arr ((bs.map Value.u8).set (UInt32.ofNat pos).toNat (.u8 (Nat.toUInt8 45))))
          rw [hbs1] at hQ1 ⊢
          have hl1 : (wr bs pos [45]).length = bs.length := wr_length (by simp; omega)
          show Ex p (cl p (d + 1)) (printRest q) ((wrM m Q (.arr ((wr bs pos [45]).map Value.u8))).toStore
            (prF o Q (u32v (pos + 1)) (.u64 (UInt64.ofNat (2 ^ 64 - s))) (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl)) _
          refine print_from (o := o) (pos := pos + 1) (v := 2 ^ 64 - s) (tl := tl) hv hlk64 hQ1 (by rw [hl1]; exact hb)
            (by omega) (by rw [hl1]; simp only [List.length_append] at hpos ⊢; omega) rfl
            (R := fun m' rv => rv = some (u32v (pos + (45 :: (decStr ((2 ^ 64 - s) / q.S) ++
                fracText q ((2 ^ 64 - s) % q.S))).length)) ∧
              readMem m' Q = some (.arr ((wr bs pos (45 :: (decStr ((2 ^ 64 - s) / q.S) ++
                fracText q ((2 ^ 64 - s) % q.S)))).map .u8)) ∧ PWrites (· = Q) m m')
            (fun m' h1 h2 => ⟨?_, ?_, (pwrites_wrM (W := fun x => x = Q) (PWrites.refl _ _) rfl _).trans h2⟩)
          · simp only [List.length_cons]; congr 2; omega
          · rw [h1, show pos + 1 = pos + [(45 : UInt8)].length from rfl,
              wr_wr (by simp only [List.length_append, List.length_singleton] at hpos ⊢; omega)]; rfl
        · refine ex_cond (β := false) (me_bin (by decide) (by decide) rfl (ev_var rfl)
            (by rw [hcmp, decide_eq_false hneg])) ?_
          simp only [Bool.false_eq_true, if_false]
          refine ex_cons rfl ?_
          have hd : decText q s = decStr (s / q.S) ++ fracText q (s % q.S) := by
            simp [decText, Fd.neg, Fd.mag, hsg, hneg]
          rw [hd] at hpos ⊢
          show Ex p (cl p (d + 1)) (printRest q) (m.toStore (prF o Q (u32v pos) (.u64 (UInt64.ofNat s))
            (.u64 0) (.u64 0) (.u32 0) (.u32 0) tl)) _
          exact print_from (o := o) (pos := pos) (v := s) (tl := tl) hv hlk64 hQ hb hs64 hpos rfl
            (R := fun m' rv => rv = some (u32v (pos + (decStr (s / q.S) ++ fracText q (s % q.S)).length)) ∧
              readMem m' Q = some (.arr ((wr bs pos (decStr (s / q.S) ++ fracText q (s % q.S))).map .u8)) ∧
              PWrites (· = Q) m m')
            (fun m' h1 h2 => ⟨rfl, h1, h2⟩))
  exact ⟨m', by rw [hc, h1], h2, h3⟩

end fdecPrint

end Amcc.Gen.T5b

namespace Amcc.Gen.T5b

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.Bitfld (ofN)
open Amcc.Gen.SpanLib (win)
open Amcc.View (byteAt)

/-! ## `fdec`: `ReadStrptrMaybe` -/

section fdecRead

/-- The reader's state: still valid, a `.` seen, fraction digits kept, the value. -/
structure RS where
  ok : Bool
  dot : Bool
  nf : Nat
  val : Nat
  deriving DecidableEq, Repr

/-- `val * 10 + d` when it stays `≤ L`; invalid otherwise. -/
def addD (L d : Nat) (s : RS) : RS :=
  if s.val ≤ (L - d) / 10 then { s with val := s.val * 10 + d } else { s with ok := false }

variable (q : Fd)

/-- One byte after the sign: a `.` (at most one), a digit (kept while fewer
than `nplace` fraction digits are), anything else invalid. -/
def rbyte (s : RS) (c : UInt8) : RS :=
  if c = 46 then { s with ok := s.ok && !s.dot, dot := true }
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
    if s.nf < q.np then
      if s.dot then { addD q.L (c.toNat - 48) s with nf := s.nf + 1 } else addD q.L (c.toNat - 48) s
    else s
  else { s with ok := false }

/-- The missing fraction digits, as zeros. -/
def rpad (s : RS) (i : Nat) : RS := if s.nf ≤ i then addD q.L 0 s else s

/-- The sign: whether it is `-`, and where the digits start. -/
def rsign : List UInt8 → Bool × Nat
  | c :: _ => if c = 43 ∨ c = 45 then (decide (c = 45), 1) else (false, 0)
  | [] => (false, 0)

def rs0 : RS := ⟨true, false, 0, 0⟩

/-- **The reader on the bytes `w`**: the sign, and the state after the bytes and the padding. -/
def rscan (w : List UInt8) : Bool × RS :=
  ((rsign w).1, (List.range q.np).foldl (rpad q) ((w.drop (rsign w).2).foldl (rbyte q) rs0))

/-- Whether `w` reads: valid, and no `-` on an unsigned field. -/
def readOk (w : List UInt8) : Bool := (rscan q w).2.ok && (q.signed || !(rscan q w).1)

/-- The value `w` reads (the field's two's complement for a negative `i64`). -/
def readVal (w : List UInt8) : Nat :=
  if (rscan q w).1 then (if q.signed then (2 ^ 64 - (rscan q w).2.val) % 2 ^ 64 else 0) else (rscan q w).2.val

private def fdI : Fd := { owner := "", fld := "", t := .u64, signed := true, np := 2, fixed := false }
private def fdU : Fd := { owner := "", fld := "", t := .u32, signed := false, np := 3, fixed := true }
#guard (readOk fdI "12.345".toUTF8.toList, readVal fdI "12.345".toUTF8.toList) = (true, 1234)
#guard (readOk fdI "-1.5".toUTF8.toList, readVal fdI "-1.5".toUTF8.toList) = (true, 2 ^ 64 - 150)
#guard readOk fdI "1.2.3".toUTF8.toList = false
#guard readOk fdI "92233720368547758.08".toUTF8.toList = false
#guard (readOk fdI "92233720368547758.07".toUTF8.toList, readVal fdI "92233720368547758.07".toUTF8.toList) = (true, 2 ^ 63 - 1)
#guard readOk fdU "4294967.296".toUTF8.toList = false
#guard readOk fdU "-0".toUTF8.toList = false
#guard (readOk fdU "".toUTF8.toList, readVal fdU "".toUTF8.toList) = (true, 0)

theorem addD_le {L d : Nat} {s : RS} (hd : d ≤ L) (h : s.val ≤ L) : (addD L d s).val ≤ L := by
  unfold addD; split
  · next h' => simp only; have := Nat.div_mul_le_self (L - d) 10; omega
  · exact h

theorem addD_nf (L d : Nat) (s : RS) : (addD L d s).nf = s.nf := by unfold addD; split <;> rfl
theorem addD_dot (L d : Nat) (s : RS) : (addD L d s).dot = s.dot := by unfold addD; split <;> rfl

/-! ### The scan, on memory -/

/-- The reader's frame. -/
def rF (inV nV iV cV stV negV dotV nfV valV dV okV : Value) : Env :=
  [("in", inV), ("n", nV), ("i", iV), ("c", cV), ("st", stV), ("neg", negV), ("dot", dotV), ("nf", nfV),
   ("val", valV), ("d", dV), ("ok", okV)]

/-- The state, in the frame. -/
def rFs (inV nV iV cV stV negV dV : Value) (s : RS) : Env :=
  rF inV nV iV cV stV negV (.bool s.dot) (u32v s.nf) (.u64 (UInt64.ofNat s.val)) dV (.bool s.ok)

variable {q} {p : Program} {cl : Cl} {m : Mem}

theorem u64v_toNat {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := UInt64.toNat_ofNat_of_lt' h

theorem Fd.L_le' : q.L ≤ 2 ^ 64 - 1 := by unfold Fd.L; split; omega; split <;> omega
theorem Fd.L_ge : 2 ^ 32 - 1 ≤ q.L := by unfold Fd.L; split; omega; split <;> omega

/-- `addDigit` on memory: `addD`. -/
theorem addDigit_mr {inV nV iV cV stV negV dV : Value} {d : Expr} {dn : Nat} (hd9 : dn ≤ 9) {s : RS}
    (hsv : s.val ≤ q.L) (hdE : ME m (rFs inV nV iV cV stV negV dV s) d (.u64 (UInt64.ofNat dn)))
    {as : List Stmt} {Q : Env → Outcome → Prop}
    (hk : MR p cl as m (rFs inV nV iV cV stV negV dV (addD q.L dn s)) Q) :
    MR p cl (addDigit q.L d :: as) m (rFs inV nV iV cV stV negV dV s) Q := by
  have hL := Fd.L_le' (q := q)
  have hL0 := Fd.L_ge (q := q)
  have hLd : (Nat.toUInt64 q.L - UInt64.ofNat dn).toNat = q.L - dn := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, u64v_toNat (by omega)]; simp; omega)]
    simp [u64v_toNat (show dn < 2 ^ 64 by omega)]; omega
  have hcmp : ME m (rFs inV nV iV cV stV negV dV s) (le (rv "val") (.bin .div (sub (u64l q.L) d) (u64l 10)))
      (.bool (decide (s.val ≤ (q.L - dn) / 10))) := by
    refine me_bin (by decide) (by decide) (ev_var rfl)
      (me_bin (w := .u64 ((Nat.toUInt64 q.L - UInt64.ofNat dn) / 10)) (by decide) (by decide)
        (me_bin (by decide) (by decide) rfl hdE rfl) rfl (by simp [evalBin, evalDivMod])) ?_
    simp only [evalBin, Except.ok.injEq, Value.bool.injEq, UInt64.le_iff_toNat_le, UInt64.toNat_div, hLd,
      u64v_toNat (show s.val < 2 ^ 64 by omega)]
    rfl
  refine mr_cond hcmp ?_
  by_cases h : s.val ≤ (q.L - dn) / 10
  · have ha : addD q.L dn s = { s with val := s.val * 10 + dn } := by simp [addD, h]
    rw [ha] at hk
    simp only [decide_eq_true h, if_true]
    have hm : s.val * 10 + dn ≤ q.L := by have := Nat.div_mul_le_self (q.L - dn) 10; omega
    refine mr_blk (mr_svar rfl (me_bin (w := .u64 (UInt64.ofNat (s.val * 10 + dn))) (by decide) (by decide)
      (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl) hdE ?_) hk)
    simp only [evalBin, Except.ok.injEq, Value.u64.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_mul, u64v_toNat (show s.val < 2 ^ 64 by omega),
      u64v_toNat (show dn < 2 ^ 64 by omega), u64v_toNat (show s.val * 10 + dn < 2 ^ 64 by omega)]
    simp; omega
  · have ha : addD q.L dn s = { s with ok := false } := by simp [addD, h]
    rw [ha] at hk
    simp only [decide_eq_false h, Bool.false_eq_true, if_false]
    exact mr_blk (mr_svar rfl rfl hk)

theorem u32_succ' {x : Nat} (h : x + 1 < 4294967296) :
    evalBin .add (u32v x) (.u32 (Nat.toUInt32 1)) = .ok (u32v (x + 1)) := by
  simp only [evalBin, Except.ok.injEq, Value.u32.injEq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, u32v_toNat (by omega), u32v_toNat h]; simp; omega

/-- One byte of the reader: `rbyte`. -/
theorem byte_mr (hv : q.Valid) {P : Path} {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : o + n ≤ bs.length) {i st : Nat} (hi : i < n) (hn : n < 4294967296)
    {nV cV negV dV : Value} {s : RS} (hsv : s.val ≤ q.L) (hnf : s.nf ≤ q.np)
    {as : List Stmt} {Q : Env → Outcome → Prop}
    (hk : ∀ cV dV, MR p cl as m (rFs (.span P o n) nV (u32v i) cV (u32v st) negV dV (rbyte q s (byteAt bs (o + i)))) Q) :
    MR p cl (readByte q ++ as) m (rFs (.span P o n) nV (u32v i) cV (u32v st) negV dV s) Q := by
  have hi32 : i < 4294967296 := by omega
  have hnp := hv.2.2.2.1
  simp only [readByte, List.cons_append, List.nil_append]
  refine mr_svar rfl (me_spanAt (ev_var rfl) (ev_var rfl) hB hin (by rw [u32v_toNat hi32]; exact hi)) ?_
  rw [u32v_toNat hi32]
  generalize hb : byteAt bs (o + i) = b at hk ⊢
  have hbeq : ∀ k : Nat, k < 256 → (b == Nat.toUInt8 k) = decide (b.toNat = k) := fun k hk => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; subst h; simp; omega
    · intro h; apply UInt8.toNat_inj.mp; simp; omega
  refine mr_cond (me_bin (by decide) (by decide) (ev_var rfl) rfl (by simp only [evalBin]; rw [hbeq 46 (by decide)])) ?_
  by_cases h46 : b.toNat = 46
  · have hb46 : b = 46 := UInt8.toNat_inj.mp (by simp [h46])
    simp only [decide_eq_true h46, if_true]
    refine mr_blk (mr_svar rfl (me_land (ev_var rfl) (me_lnot (ev_var rfl))) (mr_svar rfl rfl ?_))
    have := hk (.u8 b) dV
    rw [show rbyte q s b = { s with ok := s.ok && !s.dot, dot := true } by simp [rbyte, hb46]] at this
    exact this
  · have hb46 : b ≠ 46 := fun e => h46 (by rw [e]; rfl)
    simp only [decide_eq_false h46, Bool.false_eq_true, if_false]
    have hle : ∀ x y : UInt8, decide (x ≤ y) = decide (x.toNat ≤ y.toNat) := fun x y => by
      simp [UInt8.le_iff_toNat_le]
    refine mr_cond (me_land (me_bin (by decide) (by decide) rfl (ev_var rfl) rfl)
      (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
    simp only [evalBin, hle] at *
    by_cases hdg : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have e : (decide ((Nat.toUInt8 48).toNat ≤ b.toNat) && decide (b.toNat ≤ (Nat.toUInt8 57).toNat)) = true := by
        simp; omega
      rw [e]; simp only [if_true]
      refine mr_blk (mr_cond (me_lt32 (a := rv "nf") (b := u32l q.np) (by omega) (by omega) (ev_var rfl) rfl) ?_)
      by_cases hlt : s.nf < q.np
      · simp only [decide_eq_true hlt, if_true]
        refine mr_blk (mr_svar rfl (me_bin (w := .u64 (UInt64.ofNat (b.toNat - 48))) (by decide) (by decide)
          (me_cast (ev_var rfl) rfl) rfl ?_) ?_)
        · simp only [evalBin, Except.ok.injEq, Value.u64.injEq]
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
          simp; exact (Nat.mod_eq_of_lt (by have := UInt8.toNat_lt b; omega)).symm
        · refine addDigit_mr (dn := b.toNat - 48) (by omega) hsv (ev_var rfl) ?_
          refine mr_cond (ev_var (by simp [rFs, rF, addD_dot]; rfl)) ?_
          by_cases hdot : s.dot
          · simp only [addD_dot, hdot, if_true]
            refine mr_blk (mr_svar rfl (me_bin (by decide) (by decide) (ev_var rfl) rfl
              (by rw [addD_nf]; exact u32_succ' (x := s.nf) (by omega))) ?_)
            have := hk (.u8 b) (.u64 (UInt64.ofNat (b.toNat - 48)))
            simp only [rbyte, hb46, if_false, hdg, and_self, if_true, hlt, hdot] at this
            simp only [rFs, rF, addD_nf] at this ⊢
            exact this
          · simp only [addD_dot, hdot, Bool.false_eq_true, if_false]
            refine mr_skip ?_
            have := hk (.u8 b) (.u64 (UInt64.ofNat (b.toNat - 48)))
            simp only [rbyte, hb46, if_false, hdg, and_self, if_true, hlt, hdot, Bool.false_eq_true] at this
            exact this
      · simp only [decide_eq_false hlt, Bool.false_eq_true, if_false]
        refine mr_skip ?_
        have := hk (.u8 b) dV
        simp only [rbyte, hb46, if_false, hdg, and_self, if_true, hlt] at this
        exact this
    · have e : (decide ((Nat.toUInt8 48).toNat ≤ b.toNat) && decide (b.toNat ≤ (Nat.toUInt8 57).toNat)) = false := by
        simp; omega
      rw [e]; simp only [Bool.false_eq_true, if_false]
      refine mr_blk (mr_svar rfl rfl ?_)
      have := hk (.u8 b) dV
      simp only [rbyte, hb46, if_false, hdg] at this
      exact this

theorem rbyte_inv (hv : q.Valid) {s : RS} (hsv : s.val ≤ q.L) (hnf : s.nf ≤ q.np) (c : UInt8) :
    (rbyte q s c).val ≤ q.L ∧ (rbyte q s c).nf ≤ q.np := by
  have hL0 := Fd.L_ge (q := q)
  unfold rbyte
  split
  · exact ⟨hsv, hnf⟩
  · split
    · split
      · next h1 h2 =>
        have := addD_le (L := q.L) (d := c.toNat - 48) (s := s) (by omega) hsv
        have hn := addD_nf q.L (c.toNat - 48) s
        split
        · exact ⟨this, by simp; omega⟩
        · exact ⟨this, by omega⟩
      · exact ⟨hsv, hnf⟩
    · exact ⟨hsv, hnf⟩

theorem foldl_rbyte_inv (hv : q.Valid) : ∀ (l : List UInt8) (s : RS), s.val ≤ q.L → s.nf ≤ q.np →
    (l.foldl (rbyte q) s).val ≤ q.L ∧ (l.foldl (rbyte q) s).nf ≤ q.np
  | [], s, h1, h2 => ⟨h1, h2⟩
  | c :: l, s, h1, h2 => by
    have := rbyte_inv hv h1 h2 c
    exact foldl_rbyte_inv hv l _ this.1 this.2

theorem foldl_rpad_inv : ∀ (j : Nat) (s : RS), s.val ≤ q.L →
    ((List.range j).foldl (rpad q) s).val ≤ q.L
  | 0, s, h => h
  | j + 1, s, h => by
    rw [List.range_succ, List.foldl_append]
    have ih := foldl_rpad_inv j s h
    simp only [List.foldl_cons, List.foldl_nil, rpad]
    split
    · exact addD_le (by have := Fd.L_ge (q := q); omega) ih
    · exact ih

theorem rpad_nf (s : RS) (i : Nat) : (rpad q s i).nf = s.nf := by
  unfold rpad; split
  · exact addD_nf _ _ _
  · rfl

theorem foldl_rpad_nf : ∀ (j : Nat) (s : RS), ((List.range j).foldl (rpad q) s).nf = s.nf
  | 0, _ => rfl
  | j + 1, s => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, rpad_nf, foldl_rpad_nf j s]

theorem rpad_eq (s : RS) (i : Nat) : rpad q s i = if s.nf ≤ i then addD q.L 0 s else s := rfl

theorem take_drop_succ {w : List UInt8} {st j : Nat} (h : st ≤ j) (hj : j < w.length) :
    (w.take (j + 1)).drop st = (w.take j).drop st ++ [w.getD j 0] := by
  rw [List.take_succ, List.drop_append_of_le_length (by simp; omega)]
  simp [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD]

theorem take_drop_nil {w : List UInt8} {st j : Nat} (h : j ≤ st) : (w.take j).drop st = [] := by
  simp; omega

/-- **The reader's scan**: the sign, then `rscan`'s state. -/
theorem scan_mr (hv : q.Valid) {P : Path} {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : o + n ≤ bs.length) (hn : n < 4294967296) {as : List Stmt} {Q : Env → Outcome → Prop}
    (hk : ∀ iV cV dV, MR p cl as m (rFs (.span P o n) (u32v n) iV cV (u32v (rsign (win bs o n)).2)
      (.bool (rsign (win bs o n)).1) dV (rscan q (win bs o n)).2) Q) :
    MR p cl (readScan q ++ as) m (rF (.span P o n) (.u32 0) (.u32 0) (.u8 0) (.u32 0) (.bool false) (.bool false)
      (.u32 0) (.u64 0) (.u64 0) (.bool false)) Q := by
  have hvl : (win bs o n).length = n := Amcc.View.SpanLib.win_length hin
  have hnp := hv.2.2.2.1
  simp only [readScan, List.cons_append, List.nil_append]
  refine mr_svar rfl (me_spanLen (ev_var rfl)) ?_
  refine mr_svar rfl rfl ?_
  -- the loops, from the sign on
  have loops : ∀ (st : Nat) (neg : Bool) (cV : Value), st ≤ 1 → (rsign (win bs o n)) = (neg, st) →
      MR p cl (.forN "i" (.var "n") (blk [when (le (rv "st") (rv "i")) (readByte q)])
        :: .forN "i" (.lit q.np) (blk [when (le (rv "nf") (rv "i")) [addDigit q.L (u64l 0)]]) :: as) m
        (rFs (.span P o n) (u32v n) (.u32 0) cV (u32v st) (.bool neg) (.u64 0) rs0) Q := by
    intro st neg cV hst hsg
    rw [hsg] at hk
    have hb : evalIndex (m.toStore (rFs (.span P o n) (u32v n) (.u32 0) cV (u32v st) (.bool neg) (.u64 0) rs0))
        (.var "n") = .ok n := by
      show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
      rw [u32v_toNat hn]
    refine mr_forN (n := n) hb
      (fun j loc => ∃ iV cV dV, loc = rFs (.span P o n) (u32v n) iV cV (u32v st) (.bool neg) dV
        (((win bs o n).take j |>.drop st).foldl (rbyte q) rs0))
      ⟨.u32 0, cV, .u64 0, by simp⟩ (fun j loc hj ⟨iV, cV, dV, hloc⟩ => ?_) (fun loc ⟨iV, cV, dV, hloc⟩ => ?_)
    · subst hloc
      have hI := foldl_rbyte_inv hv (((win bs o n).take j).drop st) rs0 (by simp [rs0]) (by simp [rs0])
      refine mr_cond (me_le32 (a := rv "st") (b := rv "i") (by omega) (by omega) (ev_var rfl) (ev_var rfl)) ?_
      by_cases hsj : st ≤ j
      · simp only [decide_eq_true hsj, if_true]
        refine mr_blk (byte_mr hv hB hin hj hn hI.1 hI.2 (fun cV dV => mr_nil ⟨rfl, ⟨u32v j, cV, dV, ?_⟩⟩))
        rw [take_drop_succ hsj (by omega), List.foldl_append, getD_win hin hj]; rfl
      · simp only [decide_eq_false hsj, Bool.false_eq_true, if_false]
        refine mr_skip (mr_nil ⟨rfl, ⟨u32v j, cV, dV, ?_⟩⟩)
        rw [take_drop_nil (by omega : j + 1 ≤ st), take_drop_nil (by omega : j ≤ st)]; rfl
    · subst hloc
      rw [show (win bs o n).take n = win bs o n from List.take_of_length_le (by omega)]
      generalize hs1 : ((win bs o n).drop st).foldl (rbyte q) rs0 = s1
      have hI := foldl_rbyte_inv hv ((win bs o n).drop st) rs0 (by simp [rs0]) (by simp [rs0])
      rw [hs1] at hI
      have hb2 : evalIndex (m.toStore ((rFs (.span P o n) (u32v n) iV cV (u32v st) (.bool neg) dV s1).set "i" (u32v n)))
          (.lit q.np) = .ok q.np := rfl
      refine mr_forN (n := q.np) hb2
        (fun j loc => ∃ iV dV, loc = rFs (.span P o n) (u32v n) iV cV (u32v st) (.bool neg) dV
          ((List.range j).foldl (rpad q) s1))
        ⟨u32v n, dV, rfl⟩ (fun j loc hj ⟨iV, dV, hloc⟩ => ?_) (fun loc ⟨iV, dV, hloc⟩ => ?_)
      · subst hloc
        have hnf : ((List.range j).foldl (rpad q) s1).nf = s1.nf := foldl_rpad_nf j s1
        have hvl2 := foldl_rpad_inv (q := q) j s1 hI.1
        refine mr_cond (me_le32 (a := rv "nf") (b := rv "i") (by rw [hnf]; omega) (by omega) (ev_var rfl) (ev_var rfl)) ?_
        by_cases hle : ((List.range j).foldl (rpad q) s1).nf ≤ j
        · simp only [decide_eq_true hle, if_true]
          refine mr_blk (addDigit_mr (dn := 0) (by omega) hvl2 rfl (mr_nil ⟨rfl, ⟨u32v j, dV, ?_⟩⟩))
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, rpad_eq _ j, if_pos hle]
        · simp only [decide_eq_false hle, Bool.false_eq_true, if_false]
          refine mr_skip (mr_nil ⟨rfl, ⟨u32v j, dV, ?_⟩⟩)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, rpad_eq _ j, if_neg hle]; rfl
      · subst hloc
        have := hk (u32v q.np) cV dV
        simp only [rscan, hsg, hs1] at this
        exact this
  refine mr_cond (me_lt32 (a := u32l 0) (b := rv "n") (by decide) hn rfl (ev_var rfl)) ?_
  by_cases hn0 : 0 < n
  · simp only [decide_eq_true hn0, if_true]
    have hwc := Amcc.View.SpanLib.win_cons hin hn0
    refine mr_blk (mr_svar rfl (me_spanAt (ev_var rfl) rfl hB hin (by simpa using hn0)) ?_)
    simp only [show (UInt32.ofNat 0).toNat = 0 from rfl, Nat.add_zero]
    generalize hb0 : byteAt bs o = b0 at hwc
    have hbeq : ∀ k : Nat, k < 256 → (b0 == Nat.toUInt8 k) = decide (b0 = UInt8.ofNat k) := fun k _ => by
      simp [beq_iff_eq]; rfl
    refine mr_cond (me_lor (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl)
      (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
    by_cases hs : b0 = 43 ∨ b0 = 45
    · have e : ((b0 == Nat.toUInt8 43) || (b0 == Nat.toUInt8 45)) = true := by
        rcases hs with h | h <;> subst h <;> decide
      simp only [evalBin, e, if_true]
      refine mr_blk (mr_svar rfl (me_bin (by decide) (by decide) (ev_var rfl) rfl rfl) (mr_svar rfl rfl ?_))
      have hsg : rsign (win bs o n) = (decide (b0 = 45), 1) := by rw [hwc]; simp [rsign, hs]
      have := loops 1 (decide (b0 = 45)) (.u8 b0) (by omega) hsg
      have e2 : (b0 == Nat.toUInt8 45) = decide (b0 = 45) := by simp [beq_iff_eq]; rfl
      rw [e2]
      exact this
    · have e : ((b0 == Nat.toUInt8 43) || (b0 == Nat.toUInt8 45)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩
      simp only [evalBin, e, Bool.false_eq_true, if_false]
      refine mr_skip ?_
      have hsg : rsign (win bs o n) = (false, 0) := by rw [hwc]; simp [rsign, hs]
      exact loops 0 false (.u8 b0) (by omega) hsg
  · simp only [decide_eq_false hn0, Bool.false_eq_true, if_false]
    refine mr_skip ?_
    have hn00 : n = 0 := by omega
    have hsg : rsign (win bs o n) = (false, 0) := by
      have : win bs o n = [] := by rw [← List.length_eq_zero_iff, hvl, hn00]
      rw [this]; rfl
    exact loops 0 false (.u8 0) (by omega) hsg

theorem me_ofV' (hv : q.Valid) {loc : Env} {x : Nat} (he : ME m loc (rv "val") (.u64 (UInt64.ofNat x))) :
    ME m loc (if q.t == .u64 then rv "val" else .cast q.t (rv "val"))
      (if q.t = .u64 then .u64 (UInt64.ofNat x) else .u32 (UInt64.ofNat x).toUInt32) := by
  rcases hv.1 with h | h <;> simp only [h, beq_self_eq_true, if_true, reduceCtorEq, if_false]
  · exact me_cast he rfl
  · exact he

/-- **`ReadOk(in)`** (internal): whether the window reads (`readOk`); memory unchanged. -/
theorem readOk_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "ReadOk") = .ok (readOkDef q)) {m : Mem} {P : Path}
    {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length)
    (hn : n < 4294967296) (d : Nat) :
    callAt p d m (q.fn "ReadOk") [.span P o n] = .ok (m, some (.bool (readOk q (win bs o n)))) :=
  mr_callR (fr := rF (.span P o n) (.u32 0) (.u32 0) (.u8 0) (.u32 0) (.bool false) (.bool false)
      (.u32 0) (.u64 0) (.u64 0) (.bool false)) hlk rfl rfl
    (scan_mr hv hB hin hn (fun _ _ _ => mr_ret (me_land (ev_var rfl) (me_lor rfl (me_lnot (ev_var rfl)))) rfl))

theorem rscan_le (hv : q.Valid) (w : List UInt8) : (rscan q w).2.val ≤ q.L := by
  have hI := foldl_rbyte_inv hv (w.drop (rsign w).2) rs0 (by simp [rs0]) (by simp [rs0])
  exact foldl_rpad_inv (q := q) q.np _ hI.1

/-- **`ReadVal(in)`** (internal): the value the window reads (`readVal`), as
the field's type; memory unchanged. -/
theorem readVal_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "ReadVal") = .ok (readValDef q)) {m : Mem} {P : Path}
    {bs : List UInt8} {o n : Nat} (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length)
    (hn : n < 4294967296) (d : Nat) :
    callAt p d m (q.fn "ReadVal") [.span P o n] = .ok (m, some (ofN q.t (readVal q (win bs o n)))) := by
  refine mr_callR (fr := rF (.span P o n) (.u32 0) (.u32 0) (.u8 0) (.u32 0) (.bool false) (.bool false)
      (.u32 0) (.u64 0) (.u64 0) (.bool false)) hlk rfl rfl (scan_mr hv hB hin hn (fun iV cV dV => ?_))
  have hL := Fd.L_le' (q := q)
  have hsv : (rscan q (win bs o n)).2.val < 2 ^ 64 := by have := rscan_le hv (win bs o n); omega
  have hr1 : (rscan q (win bs o n)).1 = (rsign (win bs o n)).1 := rfl
  unfold readVal
  rw [hr1]
  generalize (rscan q (win bs o n)).2 = s at hsv ⊢
  cases hsg : q.signed
  · simp only [hsg, Bool.false_eq_true, if_false]
    refine mr_ret (SsimPrint.me_condE (ev_var rfl) (Bitfld.ev_litOf (Fd.t_ne hv) 0)
      (me_ofV' (q := q) hv (ev_var rfl))) ?_
    cases (rsign (win bs o n)).1
    · rcases hv.1 with h | h
      · simp only [h, outV, Bool.false_eq_true, if_false, reduceCtorEq, ofN, Option.some.injEq, Value.u32.injEq]
        apply UInt32.toNat_inj.mp; simp [u64v_toNat hsv]
      · simp only [h, outV, Bool.false_eq_true, if_false, if_true, ofN]
    · simp [outV]
  · have ht := hv.2.1 hsg
    simp only [hsg, if_true]
    refine mr_ret (SsimPrint.me_condE (ev_var rfl) (me_bin (by decide) (by decide) rfl (ev_var rfl) rfl) (ev_var rfl)) ?_
    rw [ht]
    cases (rsign (win bs o n)).1
    · simp only [outV, Bool.false_eq_true, if_false, ofN]
    · simp only [outV, if_true, ofN, Option.some.injEq, Value.u64.injEq]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, u64v_toNat hsv]; simp

/-- **`ReadStrptrMaybe(in)`**: when the window reads (`readOk`), the field holds
its value (`readVal`) and `true` is returned; otherwise nothing is written and
`false` is returned. -/
theorem readStrptr_spec (hv : q.Valid) (hlk : lookupFun p (q.fn "ReadStrptrMaybe") = .ok (readDef q))
    (hO : lookupFun p (q.fn "ReadOk") = .ok (readOkDef q)) (hV : lookupFun p (q.fn "ReadVal") = .ok (readValDef q))
    {m : Mem} {o : Path} {w0 : Value} (hr : rdP m o q.fld = some w0) {P : Path}
    {bs : List UInt8} {on n : Nat} (hB : readMem m P = some (.arr (bs.map .u8))) (hin : on + n ≤ bs.length)
    (hn : n < 4294967296) (d : Nat) :
    callAt p (d + 1) m (q.fn "ReadStrptrMaybe") [.ptr o, .span P on n] =
      .ok (if readOk q (win bs on n) then wrP m o q.fld (ofN q.t (readVal q (win bs on n))) else m,
        some (.bool (readOk q (win bs on n)))) := by
  have hfr : buildFrame m (readDef q) [.ptr o, .span P on n] =
      .ok [("row", .ptr o), ("in", .span P on n), ("ok", .bool false), ("x", ofN q.t 0)] := by
    rcases hv.1 with h | h <;> simp [buildFrame, readDef, bindParams, rowP, boolL, LocalDef.zeroed, h, ofN] <;> rfl
  obtain ⟨m', rv, hc, h1, h2⟩ := callAt_ex (d := d + 1) (fr := [("row", .ptr o), ("in", .span P on n), ("ok", .bool false), ("x", ofN q.t 0)])
    (R := fun m' rv => m' = (if readOk q (win bs on n) then wrP m o q.fld (ofN q.t (readVal q (win bs on n))) else m) ∧
      rv = some (.bool (readOk q (win bs on n))))
    hlk hfr rfl (by
      refine ex_cons (x_call_some (x := "ok") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
        (readOk_spec hv hO hB hin hn d)) ?_
      refine ex_cond (ev_var rfl) ?_
      cases hk : readOk q (win bs on n)
      · simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl (ex_ret (x_ret_some (ev_var rfl)) ⟨by simp, rfl⟩)
      · simp only [if_true]
        refine ex_blk (ex_cons (x_call_some (x := "x") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
          (readVal_spec hv hV hB hin hn d)) ?_)
        refine ex_cons (x_set_pq (x := "row") rfl hr (ev_var rfl)) ?_
        exact ex_ret (x_ret_some (ev_var rfl)) ⟨by simp, rfl⟩)
  rw [hc, h1, h2]

end fdecRead

end Amcc.Gen.T5b
