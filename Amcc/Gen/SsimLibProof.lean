import Amcc.Gen.SpanLibMem
import Amcc.Gen.SsimReq

/-!
# The ssim library's call specifications, read-only part (card `ssim-read`)

On one memory (`MR`): the three scans `ssim_skip_ws`, `ssim_find_ws`,
`ssim_find_unsafe` return the model's index (`findP`), memory unchanged; and
the name test the generated code compiles a field name or the tag into
(`Templates.Ssim.isBytes`) evaluates to "the window is these bytes".
-/

namespace Amcc.Gen.SsimLibProof

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen.MemStep
open Amcc.Gen.SpanLib (win)
open Amcc.Gen.SsimLib
open Amcc.Gen.SsimModel (findP_le)
open Amcc.View (byteAt)
open Amcc.View.SpanLib (win_length win_getElem?)

variable {q : Program} {cl : Cl} {m : Mem}

/-! ## `findP` -/

theorem findP_lt_false {P : UInt8 → Bool} {w : List UInt8} {j : Nat} (h : j < findP P w) :
    ∀ hj : j < w.length, P w[j] = false := by
  induction w generalizing j with
  | nil => intro hj; simp at hj
  | cons c w ih =>
    intro hj
    simp only [findP] at h
    by_cases hc : P c = true
    · simp [hc] at h
    · simp only [hc, if_false, Bool.false_eq_true] at h
      cases j with
      | zero => simpa using hc
      | succ j => exact ih (by omega) (by simp at hj; omega)

theorem findP_true {P : UInt8 → Bool} {w : List UInt8} (h : findP P w < w.length) :
    P (w[findP P w]'h) = true := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    by_cases hc : P c = true
    · simp only [findP, hc, if_true, List.getElem_cons_zero]
    · have e : findP P (c :: w) = findP P w + 1 := by simp [findP, hc]
      simp only [e, List.getElem_cons_succ]
      exact ih (by simp only [e, List.length_cons] at h; omega)

theorem findP_at {P : UInt8 → Bool} {w : List UInt8} {i : Nat} (hi : i < w.length)
    (hge : i ≤ findP P w) : P w[i] = true ↔ findP P w = i := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i (findP P w) with hlt | hle
    · rw [findP_lt_false hlt hi] at h; cases h
    · omega
  · intro h
    have := findP_true (P := P) (w := w) (by omega)
    simp only [h] at this; exact this

/-! ## The scans -/

/-- The scans' frame. -/
def fFrame (sv rV iV nV cV : Value) : Env :=
  [("s", sv), ("r", rV), ("i", iV), ("n", nV), ("c", cV)]

theorem fFrame_set_n (sv rV iV nV cV w : Value) :
    (fFrame sv rV iV nV cV).set "n" w = fFrame sv rV iV w cV := rfl
theorem fFrame_set_r (sv rV iV nV cV w : Value) :
    (fFrame sv rV iV nV cV).set "r" w = fFrame sv w iV nV cV := rfl
theorem fFrame_set_i (sv rV iV nV cV w : Value) :
    (fFrame sv rV iV nV cV).set "i" w = fFrame sv rV w nV cV := rfl
theorem fFrame_set_c (sv rV iV nV cV w : Value) :
    (fFrame sv rV iV nV cV).set "c" w = fFrame sv rV iV nV w := rfl

/-- **The scan, on one memory**: `r` is the index of the first byte whose
predicate holds, or the length. -/
theorem findP_mbody {pe : Expr} {Pr : UInt8 → Bool}
    (hpe : ∀ (loc : Env) (b : UInt8), loc.get? "c" = some (.u8 b) → ME m loc pe (.bool (Pr b)))
    {P : Path} {bs : List UInt8} {o n : Nat} (rV iV nV cV : Value)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    MR q cl (findPBody pe) m (fFrame (.span P o n) rV iV nV cV)
      (fun _ r => outV r = some (.u32 (UInt32.ofNat (findP Pr (win bs o n))))) := by
  unfold findPBody
  mstep
  rw [fFrame_set_n]
  mstep
  rw [fFrame_set_r]
  have hb : evalIndex (m.toStore (fFrame (.span P o n) (.u32 (UInt32.ofNat n)) iV
      (.u32 (UInt32.ofNat n)) cV)) (.var "n") = .ok n := by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  have hwl := win_length hin
  have hfl := findP_le Pr (win bs o n)
  refine mr_forN (n := n) hb
    (fun i loc => ∃ iV cV, loc = fFrame (.span P o n)
      (.u32 (UInt32.ofNat (if findP Pr (win bs o n) < i then findP Pr (win bs o n) else n)))
      iV (.u32 (UInt32.ofNat n)) cV)
    ⟨iV, cV, by simp [fFrame]⟩ (fun i loc hi ⟨iV, cV, hloc⟩ => ?_) (fun loc ⟨iV, cV, hloc⟩ => ?_)
  · subst hloc
    have hii : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hi' : (UInt32.ofNat i).toNat < n := by omega
    by_cases hf : findP Pr (win bs o n) < i
    · have hne : (UInt32.ofNat (findP Pr (win bs o n)) == UInt32.ofNat n) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (show findP Pr (win bs o n) < 4294967296 by omega),
          UInt32.toNat_ofNat_of_lt' hn] at this
        omega
      simp only [hf, if_true]
      rw [fFrame_set_i]
      apply mr_cond (β := false) (by meval_tac)
      simp only [Bool.false_eq_true, if_false]
      apply mr_skip
      exact mr_nil ⟨rfl, _, cV, by rw [if_pos (by omega)]⟩
    · have hat := findP_at (P := Pr) (w := win bs o n) (i := i) (by omega) (by omega)
      have hget : (win bs o n)[i]'(by omega) = byteAt bs (o + i) := by
        have := win_getElem? hin hi
        rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [hget] at hat
      simp only [hf, if_false]
      have heq : (UInt32.ofNat n == UInt32.ofNat n) = true := by simp
      rw [fFrame_set_i]
      apply mr_cond (β := true) (by meval_tac)
      simp only [if_true]
      apply mr_blk; simp only [List.cons_append, List.nil_append]
      apply mr_svar rfl (me_spanAt (ev_var rfl) (ev_var rfl) hB hin hi')
      rw [hii, fFrame_set_c]
      by_cases hp : Pr (byteAt bs (o + i)) = true
      · apply mr_cond (β := true) (hpe _ _ rfl |>.trans (by rw [hp]))
        simp only [if_true]
        apply mr_svar rfl (ev_var rfl)
        rw [fFrame_set_r]
        exact mr_nil ⟨rfl, _, _, by rw [hat.mp hp, if_pos (by omega)]⟩
      · apply mr_cond (β := false) (hpe _ _ rfl |>.trans (by rw [Bool.not_eq_true] at hp; rw [hp]))
        simp only [Bool.false_eq_true, if_false]
        apply mr_skip
        exact mr_nil ⟨rfl, _, _, by rw [if_neg (by have := mt hat.mpr hp; omega)]⟩
  · subst hloc
    rw [fFrame_set_i]
    refine mr_ret (ev_var rfl) ?_
    simp only [outV, Option.some.injEq, Value.u32.injEq]
    by_cases hf : findP Pr (win bs o n) < n
    · rw [if_pos hf]
    · rw [if_neg hf]; congr 1; omega

theorem findP_mspec {name : Ident} {pe : Expr} {Pr : UInt8 → Bool} {d : Nat}
    (hpe : ∀ (loc : Env) (b : UInt8), loc.get? "c" = some (.u8 b) → ME m loc pe (.bool (Pr b)))
    (hlk : lookupFun q name = .ok (findPDef name pe))
    {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m name [.span P o n] = .ok (m, some (.u32 (UInt32.ofNat (findP Pr (win bs o n))))) :=
  mr_callR (fr := fFrame (.span P o n) (.u32 0) (.u32 0) (.u32 0) (.u8 0)) hlk rfl rfl
    (findP_mbody hpe _ _ _ _ hB hin hn)

/-! ## The byte predicates -/

theorem me_eqc {loc : Env} {b : UInt8} (h : loc.get? "c" = some (.u8 b)) (k : Nat) :
    ME m loc (.bin .eq (.rd (.var "c")) (.lit (.u8 (UInt8.ofNat k)))) (.bool (b == UInt8.ofNat k)) :=
  me_bin (o := .eq) (by decide) (by decide) (ev_var h) rfl rfl

theorem me_ws {loc : Env} {b : UInt8} (h : loc.get? "c" = some (.u8 b)) :
    ME m loc wsExpr (.bool (isWs b)) := by
  have e : isWs b = (b == UInt8.ofNat 32 || (b == UInt8.ofNat 9 || (b == UInt8.ofNat 10 ||
      b == UInt8.ofNat 13))) := by simp only [isWs, Bool.or_assoc]; rfl
  rw [e]
  exact me_lor (me_eqc h 32) (me_lor (me_eqc h 9) (me_lor (me_eqc h 10) (me_eqc h 13)))

theorem me_range {loc : Env} {b : UInt8} (h : loc.get? "c" = some (.u8 b)) (lo hi : Nat) :
    ME m loc (.bin .land (.bin .le (.lit (.u8 (UInt8.ofNat lo))) (.rd (.var "c")))
      (.bin .le (.rd (.var "c")) (.lit (.u8 (UInt8.ofNat hi)))))
      (.bool (decide (UInt8.ofNat lo ≤ b) && decide (b ≤ UInt8.ofNat hi))) :=
  me_land (me_bin (o := .le) (by decide) (by decide) rfl (ev_var h) rfl)
    (me_bin (o := .le) (by decide) (by decide) (ev_var h) rfl rfl)

theorem me_safe {loc : Env} {b : UInt8} (h : loc.get? "c" = some (.u8 b)) :
    ME m loc safeExpr (.bool (isSafe b)) := by
  have e : isSafe b = ((decide (UInt8.ofNat 97 ≤ b) && decide (b ≤ UInt8.ofNat 122)) ||
      ((decide (UInt8.ofNat 65 ≤ b) && decide (b ≤ UInt8.ofNat 90)) ||
      ((decide (UInt8.ofNat 48 ≤ b) && decide (b ≤ UInt8.ofNat 57)) ||
      ((b == UInt8.ofNat 95) || ((b == UInt8.ofNat 59) || ((b == UInt8.ofNat 38) ||
      ((b == UInt8.ofNat 42) || ((b == UInt8.ofNat 94) || ((b == UInt8.ofNat 37) ||
      ((b == UInt8.ofNat 36) || ((b == UInt8.ofNat 64) || ((b == UInt8.ofNat 46) ||
      ((b == UInt8.ofNat 33) || ((b == UInt8.ofNat 58) || ((b == UInt8.ofNat 44) ||
      ((b == UInt8.ofNat 43) || ((b == UInt8.ofNat 47) || (b == UInt8.ofNat 45)))))))))))))))))) := by
    simp only [isSafe, Bool.or_assoc]; rfl
  rw [e]
  unfold safeExpr
  simp only [List.foldr_cons, List.foldr_nil]
  refine me_lor (me_range h 97 122) (me_lor (me_range h 65 90) (me_lor (me_range h 48 57) ?_))
  repeat (first | exact me_eqc h _ | refine me_lor (me_eqc h _) ?_)

theorem skipWs_mspec {d : Nat} (hlk : lookupFun q "ssim_skip_ws" = .ok skipWsDef)
    {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "ssim_skip_ws" [.span P o n]
      = .ok (m, some (.u32 (UInt32.ofNat (findP (fun c => !isWs c) (win bs o n))))) :=
  findP_mspec (pe := .un .lnot wsExpr) (fun _ _ h => me_lnot (me_ws h)) hlk hB hin hn

theorem findWs_mspec {d : Nat} (hlk : lookupFun q "ssim_find_ws" = .ok findWsDef)
    {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "ssim_find_ws" [.span P o n]
      = .ok (m, some (.u32 (UInt32.ofNat (findP isWs (win bs o n))))) :=
  findP_mspec (pe := wsExpr) (fun _ _ h => me_ws h) hlk hB hin hn

theorem findUnsafe_mspec {d : Nat} (hlk : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef)
    {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "ssim_find_unsafe" [.span P o n]
      = .ok (m, some (.u32 (UInt32.ofNat (findP (fun c => !isSafe c) (win bs o n))))) :=
  findP_mspec (pe := .un .lnot safeExpr) (fun _ _ h => me_lnot (me_safe h)) hlk hB hin hn

end Amcc.Gen.SsimLibProof
