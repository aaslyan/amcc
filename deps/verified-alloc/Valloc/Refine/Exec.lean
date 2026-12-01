import Valloc.C.Alloc
import Valloc.C.Sem
import Valloc.Model.Params
import Valloc.Refine.Bits
import Valloc.Refine.Ops
import Valloc.Refine.Eval
import Valloc.Refine.Tactic

/-!
# Executing alloc.h's expression functions

Finding each function in the program, and what each expression function
computes, in the model's terms.
-/

namespace Valloc.Refine



open Valloc.C Valloc.C.Dsl Valloc.Model

abbrev P : Prog := allocProg

theorem find_size : P.find "tlsf_size" = some fSize := by rfl
theorem find_isFree : P.find "tlsf_is_free" = some fIsFree := by rfl
theorem find_isPrevFree : P.find "tlsf_is_prev_free" = some fIsPrevFree := by rfl
theorem find_next : P.find "tlsf_next" = some fNext := by rfl
theorem find_insertClass : P.find "tlsf_insert_class" = some fInsertClass := by rfl
theorem find_searchClass : P.find "tlsf_search_class" = some fSearchClass := by rfl
theorem find_adjust : P.find "tlsf_adjust" = some fAdjust := by rfl

/-- Calling a one-argument expression function. -/
theorem eval_call1 {st : St} {env : Env} {n : Nat} {f : String} {fn : Fn} {t : Ty} {x : String}
    {body : Exp} {e : Exp} (hf : P.find f = some fn) (hp : fn.params = [(t, x)])
    (hb : fn.body = .skip) (hr : fn.result = some body) :
    eval P (n + 1) st env (.call f [e]) =
      (eval P (n + 1) st env e) >>= fun v => eval P n st (Env.empty.set x v) body := by
  rw [eval]
  simp only [evalArgs]
  cases h : eval P (n + 1) st env e with
  | ok v => simp [hf, Fn.isExpr, hb, hp, bindArgs, hr]
  | ub => rfl
  | oof => rfl

theorem mask32_of_lt {x : Nat} (h : x < 2 ^ 32) : mask .w32 x = x := Nat.mod_eq_of_lt h
theorem mask64_of_lt {x : Nat} (h : x < 2 ^ 64) : mask .w64 x = x := Nat.mod_eq_of_lt h

/-- Unfold the term-building notation of `Valloc.C.Alloc`. -/
macro "cunfold" : tactic => `(tactic| try simp only [Dsl.v, Dsl.u, Dsl.z, Dsl.u32, Dsl.u64, Dsl.fld,
  Dsl.elt, Dsl.h, Dsl.b, Dsl.p, Dsl.callE, Dsl.SL_LOG2, Dsl.SL_COUNT, Dsl.FL_SHIFT, Dsl.FL_COUNT,
  Dsl.CLASSES, Dsl.NONE, Dsl.SMALL, Dsl.HDR, Dsl.BLOCK_MIN, Dsl.GRANULE, Dsl.MAX_REGION,
  Dsl.MAX_REQUEST, Dsl.FREE_BIT, Dsl.PREV_BIT, Dsl.FLAG_BITS, Dsl.OFF_PREV, Dsl.OFF_SIZE,
  Dsl.OFF_NEXTF, Dsl.OFF_PREVF] at *)

theorem env1 {x : String} {v : Val} : bindArgs [((t : Ty), x)] [v] = some (Env.empty.set x v) := rfl

/-- `tlsf_insert_class(s)` computes the model's `insertClass s`. -/
theorem eval_insertClass {st : St} {env : Env} {n : Nat} {e : Exp} {s : Nat}
    (he : eval P (n + 1) st env e = .ok (.int .w64 s)) (hs : s < 2 ^ 63) :
    eval P (n + 1) st env (.call "tlsf_insert_class" [e]) = .ok (.int .w32 (insertClass s)) := by
  refine eval_call find_insertClass rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  by_cases hsm : s < 128
  · cunfold
    apply eval_then
    · apply eval_cond_true
      all_goals ceval
      simp [hsm]
    · simp [insertClass, hsm]; omega
  · have h128 : 128 ≤ s := by omega
    obtain ⟨h7, hlo, hhi⟩ := big_split h128
    obtain ⟨q32, q64⟩ := top_bits h128
    have hs0 : s ≠ 0 := by omega
    have hlog : Nat.log2 s < 63 := (Nat.log2_lt hs0).2 hs
    cunfold
    apply eval_then
    · apply eval_cond_false
      all_goals ceval
      all_goals (try simp only [truthy_bool, Res.ok.injEq, decide_eq_false_iff_not, mask_32, mask_64,
        Nat.reduceMod, ne_eq])
      all_goals omega
    · simp only [mask_32, mask_64, Nat.reduceMod, Val.int.injEq, true_and, insertClass_big h128,
        Nat.shiftRight_eq_div_pow]
      have e2 : (Nat.log2 s + 4294967296 - 5) % 4294967296 = Nat.log2 s - 5 := by omega
      have e1 : (Nat.log2 s + 4294967296 - 6) % 4294967296 = Nat.log2 s - 6 := by omega
      have hq : s / 2 ^ (Nat.log2 s - 5) % 4294967296 = s / 2 ^ (Nat.log2 s - 5) := by omega
      (try rw [e2]); (try rw [hq]); rw [xor_32 q32 q64]
      omega

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- `tlsf_search_class(t)` computes the model's `searchClass t`. -/
theorem eval_searchClass {st : St} {env : Env} {n : Nat} {e : Exp} {t : Nat}
    (he : eval P (n + 2) st env e = .ok (.int .w64 t)) (ht : t < 2 ^ 62) :
    eval P (n + 2) st env (.call "tlsf_search_class" [e]) = .ok (.int .w32 (searchClass t)) := by
  refine eval_call find_searchClass rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  unfold searchClass
  cunfold
  apply eval_insertClass
  · by_cases hsm : t < 128
    · apply eval_then
      · apply eval_cond_false
        all_goals ceval
        simp only [truthy_bool, Res.ok.injEq, decide_eq_false_iff_not, mask_64, Nat.reduceMod]
        omega
      · simp [searchRound, hsm]
    · have h128 : 128 ≤ t := by omega
      obtain ⟨h7, hlo, hhi⟩ := big_split h128
      have ht0 : t ≠ 0 := by omega
      have hlog : Nat.log2 t < 62 := (Nat.log2_lt ht0).2 ht
      apply eval_then
      · apply eval_cond_true
        all_goals ceval
        all_goals (try simp only [truthy_bool, Res.ok.injEq, decide_eq_true_eq, mask_32, mask_64,
          Nat.reduceMod, ne_eq])
        all_goals omega
      · simp only [mask_32, mask_64, Nat.reduceMod, Val.int.injEq, true_and, searchRound,
          if_neg hsm, Nat.shiftLeft_eq, Nat.one_mul]
        have e2 : (Nat.log2 t + 4294967296 - 5) % 4294967296 = Nat.log2 t - 5 := by omega
        (try rw [e2])
        have : 2 ^ (Nat.log2 t - 5) ≤ 2 ^ 57 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 1 ≤ 2 ^ (Nat.log2 t - 5) := Nat.one_le_two_pow
        omega
  · unfold searchRound; split
    · omega
    · have ht0 : t ≠ 0 := by omega
      have h1 := Nat.log2_self_le ht0
      have h2 : 2 ^ (Nat.log2 t - 5) ≤ 2 ^ Nat.log2 t := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- `tlsf_adjust(n)` computes the model's `adjust n`. -/
theorem eval_adjust {st : St} {env : Env} {n : Nat} {e : Exp} {k : Nat}
    (he : eval P (n + 1) st env e = .ok (.int .w64 k)) (hk : k < 2 ^ 63) :
    eval P (n + 1) st env (.call "tlsf_adjust" [e]) = .ok (.int .w64 (adjust k)) := by
  refine eval_call find_adjust rfl (evalArgs_cons he evalArgs_nil) rfl rfl ?_
  cunfold
  have hr' : (k + 7) &&& (18446744073709551615 - 7) = (k + 7) / 8 * 8 :=
    and_compl_low (k := 3) (by omega) (by omega)
  have hr : (k + 7) % 18446744073709551616 &&& (18446744073709551615 - 7) = (k + 7) / 8 * 8 := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact hr'
  by_cases hsm : (k + 7) / 8 * 8 < 16
  · apply eval_then
    · apply eval_cond_true
      all_goals ceval
      simp only [truthy_bool, Res.ok.injEq, decide_eq_true_eq, mask_64, Nat.reduceMod, hr, hr']
      omega
    · simp only [mask_64, Nat.reduceMod, adjust, Val.int.injEq, true_and]; omega
  · apply eval_then
    · apply eval_cond_false
      all_goals ceval
      simp only [truthy_bool, Res.ok.injEq, decide_eq_false_iff_not, mask_64, Nat.reduceMod, hr, hr']
      omega
    · simp only [mask_64, Nat.reduceMod, adjust, Val.int.injEq, true_and, hr]; omega

end Valloc.Refine
