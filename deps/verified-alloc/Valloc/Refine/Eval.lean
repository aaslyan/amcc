import Valloc.C.Sem
import Valloc.Refine.Ops

/-!
# Forward evaluation lemmas

One lemma per expression and statement form: if the parts evaluate to
values, so does the whole. Proofs apply them bottom-up, leaving arithmetic
side goals; terms stay small (rewriting whole function bodies with `simp`
builds terms the kernel cannot check).
-/

namespace Valloc.C

variable {P : Prog} {X : Ext} {n : Nat} {st : St} {env : Env}

theorem eval_var {x : String} {v : Val} (h : env x = v) (hv : v ≠ .undef) :
    eval P n st env (.var x) = .ok v := by
  rw [eval]; rw [h]; cases v <;> simp_all

/-- Evaluate first, then show the value is the one wanted. -/
theorem eval_then {e : Exp} {a b : Val} (h : eval P n st env e = .ok a) (hab : a = b) :
    eval P n st env e = .ok b := hab ▸ h

theorem eval_var2 {x : String} (hv : env x ≠ .undef) : eval P n st env (.var x) = .ok (env x) :=
  eval_var rfl hv

theorem eval_var_here {e : Env} {x : String} {v : Val} (hv : v ≠ .undef) :
    eval P n st (e.set x v) (.var x) = .ok v := eval_var (by simp [Env.set]) hv

theorem eval_var_there {e : Env} {x y : String} {v : Val} (h : x ≠ y) :
    eval P n st (e.set y v) (.var x) = eval P n st e (.var x) := by
  rw [eval, eval, show (e.set y v) x = e x by simp [Env.set, h]]

theorem eval_lit {w : W} {k : Nat} : eval P n st env (.lit w k) = .ok (.int w (mask w k)) := by
  rw [eval]
theorem eval_named {w : W} {k : Nat} {nm : String} :
    eval P n st env (.named nm w k) = .ok (.int w (mask w k)) := by
  rw [eval]
theorem eval_lit64 {k : Nat} (h : k < 18446744073709551616) :
    eval P n st env (.lit .w64 k) = .ok (.int .w64 k) := by
  rw [eval]; simp [mask, W.bits, Nat.mod_eq_of_lt h]
theorem eval_lit32 {k : Nat} (h : k < 4294967296) :
    eval P n st env (.lit .w32 k) = .ok (.int .w32 k) := by
  rw [eval]; simp [mask, W.bits, Nat.mod_eq_of_lt h]
theorem eval_named64 {k : Nat} {nm : String} (h : k < 18446744073709551616) :
    eval P n st env (.named nm .w64 k) = .ok (.int .w64 k) := by
  rw [eval]; simp [mask, W.bits, Nat.mod_eq_of_lt h]
theorem eval_named32 {k : Nat} {nm : String} (h : k < 4294967296) :
    eval P n st env (.named nm .w32 k) = .ok (.int .w32 k) := by
  rw [eval]; simp [mask, W.bits, Nat.mod_eq_of_lt h]

theorem eval_null : eval P n st env .null = .ok .null := by rw [eval]

theorem eval_bin {op : BinOp} {a b : Exp} {x y z : Val} (hop : op ≠ .land ∧ op ≠ .lor)
    (ha : eval P n st env a = .ok x) (hb : eval P n st env b = .ok y)
    (hz : binop st op x y = .ok z) : eval P n st env (.bin op a b) = .ok z := by
  cases op <;> simp only [ne_eq, not_true_eq_false, and_false, false_and, reduceCtorEq,
    not_false_eq_true, and_self] at hop <;> rw [eval] <;> simp [ha, hb, hz]

theorem eval_land_true {a b : Exp} {x y : Val} (ha : eval P n st env a = .ok x)
    (hx : truthy x = .ok true) (hb : eval P n st env b = .ok y) {r : Bool} (hy : truthy y = .ok r) :
    eval P n st env (.bin .land a b) = .ok (boolVal r) := by
  rw [eval]; simp [ha, hx, hb, hy]

theorem eval_land_false {a b : Exp} {x : Val} (ha : eval P n st env a = .ok x)
    (hx : truthy x = .ok false) : eval P n st env (.bin .land a b) = .ok (boolVal false) := by
  rw [eval]; simp [ha, hx]

theorem eval_un {op : UnOp} {a : Exp} {x y : Val} (ha : eval P n st env a = .ok x)
    (hy : unop op x = .ok y) : eval P n st env (.un op a) = .ok y := by
  rw [eval]; simp [ha, hy]

theorem eval_cast {w w' : W} {a : Exp} {k : Nat} (ha : eval P n st env a = .ok (.int w' k)) :
    eval P n st env (.cast w a) = .ok (.int w (mask w k)) := by
  rw [eval]; simp [ha]

theorem eval_pcast {t : Ty} {a : Exp} {x : Val} (ha : eval P n st env a = .ok x) :
    eval P n st env (.pcast t a) = .ok x := by
  rw [eval]; exact ha

theorem eval_cond_true {c a b : Exp} {x y : Val} (hc : eval P n st env c = .ok x)
    (hx : truthy x = .ok true) (ha : eval P n st env a = .ok y) :
    eval P n st env (.cond c a b) = .ok y := by
  rw [eval]; simp [hc, hx, ha]

theorem eval_cond_false {c a b : Exp} {x y : Val} (hc : eval P n st env c = .ok x)
    (hx : truthy x = .ok false) (hb : eval P n st env b = .ok y) :
    eval P n st env (.cond c a b) = .ok y := by
  rw [eval]; simp [hc, hx, hb]

theorem eval_field {o : Exp} {id : Nat} {f : Field} {v : Val} (ho : eval P n st env o = .ok (.obj id))
    (hv : st.obj id f 0 = v) (hu : v ≠ .undef) : eval P n st env (.field o f) = .ok v := by
  rw [eval]; simp only [ho, Res.bind_ok, hv]; cases v <;> simp_all

theorem eval_elem {o i : Exp} {id k : Nat} {w : W} {f : Field} {v : Val}
    (ho : eval P n st env o = .ok (.obj id)) (hi : eval P n st env i = .ok (.int w k))
    (hk : k < f.size) (hv : st.obj id f k = v) (hu : v ≠ .undef) :
    eval P n st env (.elem o f i) = .ok v := by
  rw [eval]; simp only [ho, hi, Res.bind_ok, hk, if_true, hv]; cases v <;> simp_all

theorem eval_ld {p off : Exp} {pv ov v : Val} (hp : eval P n st env p = .ok pv)
    (ho : eval P n st env off = .ok ov) (hl : load st false pv ov = .ok v) :
    eval P n st env (.ld p off) = .ok v := by
  rw [eval]; simp [hp, ho, hl]

theorem eval_ldp {p off : Exp} {pv ov v : Val} (hp : eval P n st env p = .ok pv)
    (ho : eval P n st env off = .ok ov) (hl : load st true pv ov = .ok v) :
    eval P n st env (.ldp p off) = .ok v := by
  rw [eval]; simp [hp, ho, hl]

theorem eval_low {p m : Exp} {r o k : Nat} {R : Region} (hp : eval P n st env p = .ok (.ptr r o))
    (hm : eval P n st env m = .ok (.int .w64 k)) (hr : st.regions r = some R) :
    eval P n st env (.low p m) = .ok (.int .w64 ((R.base + o) &&& k)) := by
  rw [eval]; simp [hp, hm, hr]

theorem eval_fls {a : Exp} {k : Nat} (ha : eval P n st env a = .ok (.int .w64 k)) (hk : k ≠ 0) :
    eval P n st env (.fls a) = .ok (.int .w32 (Nat.log2 k)) := by
  rw [eval]; simp [ha, hk]

theorem eval_ffs {a : Exp} {k : Nat} (ha : eval P n st env a = .ok (.int .w32 k)) (hk : k ≠ 0) :
    eval P n st env (.ffs a) = .ok (.int .w32 (ctz k)) := by
  rw [eval]; simp [ha, hk]

theorem eval_padd {p e : Exp} {pv ev v : Val} (hp : eval P n st env p = .ok pv)
    (he : eval P n st env e = .ok ev) (hv : ptrAdd st pv ev false = .ok v) :
    eval P n st env (.padd p e) = .ok v := by
  rw [eval]; simp [hp, he, hv]

theorem eval_psub {p e : Exp} {pv ev v : Val} (hp : eval P n st env p = .ok pv)
    (he : eval P n st env e = .ok ev) (hv : ptrAdd st pv ev true = .ok v) :
    eval P n st env (.psub p e) = .ok v := by
  rw [eval]; simp [hp, he, hv]

theorem evalArgs_nil : evalArgs P n st env [] = .ok [] := by rw [evalArgs]
theorem evalArgs_cons {a : Exp} {as : List Exp} {v : Val} {vs : List Val}
    (ha : eval P n st env a = .ok v) (has : evalArgs P n st env as = .ok vs) :
    evalArgs P n st env (a :: as) = .ok (v :: vs) := by
  rw [evalArgs]; simp [ha, has]

/-- A call of an expression function. -/
theorem eval_call {f : String} {fn : Fn} {args : List Exp} {vs : List Val} {env' : Env} {r : Exp}
    {v : Val} (hf : P.find f = some fn) (hx : fn.body = .skip)
    (ha : evalArgs P (n + 1) st env args = .ok vs) (hb : bindArgs fn.params vs = some env')
    (hr : fn.result = some r) (hv : eval P n st env' r = .ok v) :
    eval P (n + 1) st env (.call f args) = .ok v := by
  rw [eval]; simp [ha, hf, Fn.isExpr, hx, hb, hr, hv]

/-! ## Statements -/

theorem exec_skip : exec P X n env st .skip = .ok (env, st) := by rw [exec]

theorem exec_seq {a b : Stmt} {env₁ env₂ : Env} {st₁ st₂ : St}
    (ha : exec P X n env st a = .ok (env₁, st₁)) (hb : exec P X n env₁ st₁ b = .ok (env₂, st₂)) :
    exec P X n env st (.seq a b) = .ok (env₂, st₂) := by
  rw [exec]; simp [ha, hb]

theorem exec_decl {t : Ty} {x : String} {e : Exp} {v : Val} (he : eval P n st env e = .ok v) :
    exec P X n env st (.decl t x e) = .ok (env.set x v, st) := by
  rw [exec]; simp [he]

theorem exec_assign {x : String} {e : Exp} {v : Val} (he : eval P n st env e = .ok v) :
    exec P X n env st (.assign x e) = .ok (env.set x v, st) := by
  rw [exec]; simp [he]

theorem exec_st {p off v : Exp} {pv ov vv : Val} {st' : St} (hp : eval P n st env p = .ok pv)
    (ho : eval P n st env off = .ok ov) (hv : eval P n st env v = .ok vv)
    (hs : store st false pv ov vv = .ok st') :
    exec P X n env st (.st p off v) = .ok (env, st') := by
  rw [exec]; simp [hp, ho, hv, hs]

theorem exec_stp {p off v : Exp} {pv ov vv : Val} {st' : St} (hp : eval P n st env p = .ok pv)
    (ho : eval P n st env off = .ok ov) (hv : eval P n st env v = .ok vv)
    (hs : store st true pv ov vv = .ok st') :
    exec P X n env st (.stp p off v) = .ok (env, st') := by
  rw [exec]; simp [hp, ho, hv, hs]

theorem exec_setf {o v : Exp} {id : Nat} {f : Field} {x : Val}
    (ho : eval P n st env o = .ok (.obj id)) (hv : eval P n st env v = .ok x) (hf : f.size = 1) :
    exec P X n env st (.setf o f v) = .ok (env, st.setObj id f 0 x) := by
  rw [exec]; simp [ho, hv, hf]

theorem exec_sete {o i v : Exp} {id k : Nat} {w : W} {f : Field} {x : Val}
    (ho : eval P n st env o = .ok (.obj id)) (hi : eval P n st env i = .ok (.int w k))
    (hv : eval P n st env v = .ok x) (hk : k < f.size) :
    exec P X n env st (.sete o f i v) = .ok (env, st.setObj id f k x) := by
  rw [exec]; simp [ho, hi, hv, hk]

theorem exec_ite_of {c : Exp} {a b : Stmt} {x : Val} {t : Bool} {r : Res (Env × St)}
    (hc : eval P n st env c = .ok x) (ht : truthy x = .ok t)
    (h : (if t then exec P X n env st a else exec P X n env st b) = r) :
    exec P X n env st (.ite c a b) = r := by
  rw [exec]; simp only [hc, ht, Res.bind_ok]; cases t <;> simpa using h

theorem exec_ite_true {c : Exp} {a b : Stmt} {x : Val} {r : Res (Env × St)}
    (hc : eval P n st env c = .ok x) (hx : truthy x = .ok true) (ha : exec P X n env st a = r) :
    exec P X n env st (.ite c a b) = r := by
  rw [exec]; simp [hc, hx, ha]

theorem exec_ite_false {c : Exp} {a b : Stmt} {x : Val} {r : Res (Env × St)}
    (hc : eval P n st env c = .ok x) (hx : truthy x = .ok false) (hb : exec P X n env st b = r) :
    exec P X n env st (.ite c a b) = r := by
  rw [exec]; simp [hc, hx, hb]

theorem exec_call {dst : Option (Option Ty × String)} {f : String} {args : List Exp}
    {vs : List Val} {v : Val} {st' : St} (ha : evalArgs P n st env args = .ok vs)
    (hc : callStmt P X n f vs st = .ok (v, st')) :
    exec P X n env st (.call dst f args) = .ok (setDst env dst v, st') := by
  rw [exec]; simp [ha, hc]

theorem exec_icall_ext {dst : Option (Option Ty × String)} {fp : Exp} {args : List Exp}
    {vs : List Val} {k : Nat} {v : Val} {st' : St} (ha : evalArgs P n st env args = .ok vs)
    (hf : eval P n st env fp = .ok (.ext k)) (hx : X k st vs = some (v, st')) :
    exec P X n env st (.icall dst fp args) = .ok (setDst env dst v, st') := by
  rw [exec]; simp [ha, hf, hx]

theorem exec_icall_fn {dst : Option (Option Ty × String)} {fp : Exp} {args : List Exp}
    {vs : List Val} {f : String} {v : Val} {st' : St} (ha : evalArgs P n st env args = .ok vs)
    (hf : eval P n st env fp = .ok (.fn f)) (hc : callStmt P X n f vs st = .ok (v, st')) :
    exec P X n env st (.icall dst fp args) = .ok (setDst env dst v, st') := by
  rw [exec]; simp [ha, hf, hc]

/-- Calling a statement function. -/
theorem callStmt_ok {f : String} {fn : Fn} {vs : List Val} {env₀ env₁ : Env} {st₁ : St} {v : Val}
    (hf : P.find f = some fn) (hb : bindArgs fn.params vs = some env₀)
    (he : exec P X n env₀ st fn.body = .ok (env₁, st₁))
    (hr : match fn.result with
      | some r => eval P n st₁ env₁ r = .ok v
      | none => v = .unit) :
    callStmt P X (n + 1) f vs st = .ok (v, st₁) := by
  rw [callStmt]
  simp only [hf, hb, he, Res.bind_ok]
  cases h : fn.result with
  | some r => rw [h] at hr; simp [hr]
  | none => rw [h] at hr; simp [hr]

theorem callStmt_ok_res {f : String} {fn : Fn} {vs : List Val} {env₀ env₁ : Env} {st₁ : St}
    {v : Val} {r : Exp} (hf : P.find f = some fn) (hb : bindArgs fn.params vs = some env₀)
    (he : exec P X n env₀ st fn.body = .ok (env₁, st₁)) (hres : fn.result = some r)
    (hr : eval P n st₁ env₁ r = .ok v) :
    callStmt P X (n + 1) f vs st = .ok (v, st₁) :=
  callStmt_ok hf hb he (by rw [hres]; exact hr)

theorem callStmt_ok_void {f : String} {fn : Fn} {vs : List Val} {env₀ env₁ : Env} {st₁ : St}
    (hf : P.find f = some fn) (hb : bindArgs fn.params vs = some env₀)
    (he : exec P X n env₀ st fn.body = .ok (env₁, st₁)) (hres : fn.result = none) :
    callStmt P X (n + 1) f vs st = .ok (.unit, st₁) :=
  callStmt_ok hf hb he (by rw [hres])

end Valloc.C
