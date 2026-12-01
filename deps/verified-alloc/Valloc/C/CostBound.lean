import Valloc.C.Cost

/-!
# The steps are bounded by the text

For code without loops whose function pointers point into `T`, the steps
`costCall` counts are at most `boundCall`. Function values only come from
variables and object fields (memory holds integers and pointers), so it is
enough that those point into `T`, and that the external functions keep it
so.
-/

namespace Valloc.C

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp

/-- A value that, if it is a function, is one of `T`. -/
def FnIn (T : List String) (v : Val) : Prop := ∀ f, v = .fn f → f ∈ T

def ObjSafe (T : List String) (st : St) : Prop := ∀ id fl i, FnIn T (st.obj id fl i)
def EnvSafe (T : List String) (env : Env) : Prop := ∀ x, FnIn T (env x)

/-- External functions return no foreign function value and keep the objects so. -/
def ExtSafe (T : List String) (X : Ext) : Prop :=
  ∀ k st vs v st', X k st vs = some (v, st') → ObjSafe T st → FnIn T v ∧ ObjSafe T st'

section

variable {T : List String}

theorem fnIn_int {w : W} {n : Nat} : FnIn T (.int w n) := fun _ h => by cases h
theorem fnIn_ptr {r o : Nat} : FnIn T (.ptr r o) := fun _ h => by cases h
theorem fnIn_null : FnIn T .null := fun _ h => by cases h
theorem fnIn_bool {b : Bool} : FnIn T (boolVal b) := fnIn_int

theorem binop_fnIn {st : St} {op : BinOp} {a b v : Val} (h : binop st op a b = .ok v) : FnIn T v := by
  intro f hv; subst hv
  unfold binop at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all [boolVal]

theorem unop_fnIn {op : UnOp} {a v : Val} (h : unop op a = .ok v) : FnIn T v := by
  intro f hv; subst hv
  unfold unop at h
  split at h <;> simp_all [boolVal]

theorem load_fnIn {st : St} {pw : Bool} {p o v : Val} (h : load st pw p o = .ok v) : FnIn T v := by
  intro f hv; subst hv
  unfold load at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem ptrAdd_fnIn {st : St} {p e v : Val} {neg : Bool} (h : ptrAdd st p e neg = .ok v) : FnIn T v := by
  intro f hv; subst hv
  unfold ptrAdd at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

theorem envSafe_set {env : Env} {x : String} {v : Val} (he : EnvSafe T env) (hv : FnIn T v) :
    EnvSafe T (env.set x v) := by
  intro y; simp only [Env.set]; split
  · exact hv
  · exact he y

theorem envSafe_empty : EnvSafe T Env.empty := fun _ _ h => by cases h

theorem bindArgs_safe : ∀ {ps : List (Ty × String)} {vs : List Val} {env : Env},
    (∀ v ∈ vs, FnIn T v) → bindArgs ps vs = some env → EnvSafe T env
  | [], [], env, _, h => by simp [bindArgs] at h; subst h; exact envSafe_empty
  | (_, x) :: ps, v :: vs, env, hv, h => by
    simp only [bindArgs, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact envSafe_set (bindArgs_safe (fun u hu => hv u (by simp [hu])) he) (hv v (by simp))
  | [], _ :: _, _, _, h => by simp [bindArgs] at h
  | _ :: _, [], _, _, h => by simp [bindArgs] at h

theorem objSafe_setObj {st : St} {id : Nat} {fl : Field} {i : Nat} {v : Val} (hs : ObjSafe T st)
    (hv : FnIn T v) : ObjSafe T (st.setObj id fl i v) := by
  intro id' fl' i'; simp only [St.setObj]; split
  · exact hv
  · exact hs id' fl' i'

end

section

variable {T : List String} (P : Prog)

mutual

theorem eval_safe : ∀ (fuel : Nat) (st : St) (env : Env) (e : Exp) (v : Val),
    ObjSafe T st → EnvSafe T env → eval P fuel st env e = .ok v → FnIn T v
  | fuel, st, env, .var x, v, hs, he, h => by
    rw [eval] at h
    cases hx : env x <;> rw [hx] at h <;> simp only [Res.ok.injEq, reduceCtorEq] at h <;>
      (subst h; rw [← hx]; exact he x)
  | fuel, st, env, .lit w n, v, hs, he, h => by rw [eval] at h; cases h; exact fnIn_int
  | fuel, st, env, .named _ w n, v, hs, he, h => by rw [eval] at h; cases h; exact fnIn_int
  | fuel, st, env, .null, v, hs, he, h => by rw [eval] at h; cases h; exact fnIn_null
  | fuel, st, env, .bin op a b, v, hs, he, h => by
    cases op
    case land =>
      rw [eval] at h
      obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨t, -, h⟩ := Res.bind_eq_ok.1 h
      split at h
      · obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
        obtain ⟨t', -, h⟩ := Res.bind_eq_ok.1 h
        cases h; exact fnIn_bool
      · cases h; exact fnIn_bool
    case lor =>
      rw [eval] at h
      obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨t, -, h⟩ := Res.bind_eq_ok.1 h
      split at h
      · cases h; exact fnIn_bool
      · obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
        obtain ⟨t', -, h⟩ := Res.bind_eq_ok.1 h
        cases h; exact fnIn_bool
    all_goals
      rw [eval] at h
      · obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
        obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
        exact binop_fnIn h
      all_goals (intro hc; cases hc)
  | fuel, st, env, .un op a, v, hs, he, h => by
    rw [eval] at h; obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h; exact unop_fnIn h
  | fuel, st, env, .cast w a, v, hs, he, h => by
    rw [eval] at h; obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · cases h; exact fnIn_int
    · cases h
  | fuel, st, env, .cond c a b, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨t, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · exact eval_safe fuel st env a v hs he h
    · exact eval_safe fuel st env b v hs he h
  | fuel, st, env, .field o f, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · next id =>
      cases hv : st.obj id f 0 <;> rw [hv] at h <;> simp only [Res.pure_eq, Res.ok.injEq, reduceCtorEq] at h <;>
        (subst h; rw [← hv]; exact hs _ _ _)
    · cases h
  | fuel, st, env, .elem o f i, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · next id _ k _ =>
      split at h
      · cases hv : st.obj id f k <;> rw [hv] at h <;>
          simp only [Res.pure_eq, Res.ok.injEq, reduceCtorEq] at h <;> (subst h; rw [← hv]; exact hs _ _ _)
      · cases h
    · cases h
  | fuel, st, env, .ld p o, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    exact load_fnIn h
  | fuel, st, env, .ldp p o, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    exact load_fnIn h
  | fuel, st, env, .low p m, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · split at h
      · cases h; exact fnIn_int
      · cases h
    · cases h
  | fuel, st, env, .fls a, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · split at h
      · cases h
      · cases h; exact fnIn_int
    · cases h
  | fuel, st, env, .ffs a, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · split at h
      · cases h
      · cases h; exact fnIn_int
    · cases h
  | fuel, st, env, .padd p e, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    exact ptrAdd_fnIn h
  | fuel, st, env, .psub p e, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨x, -, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, -, h⟩ := Res.bind_eq_ok.1 h
    exact ptrAdd_fnIn h
  | fuel, st, env, .pcast _ a, v, hs, he, h => by
    rw [eval] at h; exact eval_safe fuel st env a v hs he h
  | fuel, st, env, .call f args, v, hs, he, h => by
    rw [eval] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_eq_ok.1 h
    have hargs := evalArgs_safe fuel st env args vs hs he hvs
    split at h
    · next fuel' fn hfuel hfn =>
      split at h
      · split at h
        · next env' r hb hr =>
          exact eval_safe fuel' st env' r v hs
            (bindArgs_safe hargs hb) h
        · cases h
      · cases h
    · cases h
    · cases h
termination_by fuel _ _ e _ _ _ _ => (fuel, sizeOf e)
decreasing_by all_goals first
  | (apply Prod.Lex.right; simp_wf; omega)
  | (apply Prod.Lex.left; omega)
  | (apply Prod.Lex.right; simp only [Exp.fls.sizeOf_spec, Exp.ffs.sizeOf_spec, Exp.pcast.sizeOf_spec]; omega)

theorem evalArgs_safe : ∀ (fuel : Nat) (st : St) (env : Env) (as : List Exp) (vs : List Val),
    ObjSafe T st → EnvSafe T env → evalArgs P fuel st env as = .ok vs → ∀ v ∈ vs, FnIn T v
  | fuel, st, env, [], vs, hs, he, h => by rw [evalArgs] at h; cases h; simp
  | fuel, st, env, a :: as, vs, hs, he, h => by
    rw [evalArgs] at h
    obtain ⟨x, hx, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨xs, hxs, h⟩ := Res.bind_eq_ok.1 h
    simp only [Res.pure_eq, Res.ok.injEq] at h
    subst h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact eval_safe fuel st env a v hs he hx
    · exact evalArgs_safe fuel st env as xs hs he hxs v hv
termination_by fuel _ _ as _ _ _ _ => (fuel, sizeOf as)
decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)

end

end

section

variable {T : List String} {P : Prog} {X : Ext}

theorem store_obj {st st' : St} {pw : Bool} {p o v : Val} (h : store st pw p o v = .ok st') :
    st'.obj = st.obj := by
  unfold store at h
  split at h
  · split at h
    · split at h <;> (try cases h) <;> rfl
    · cases h
  · cases h

theorem envSafe_setDst {env : Env} {dst : Option (Option Ty × String)} {v : Val} (he : EnvSafe T env)
    (hv : FnIn T v) : EnvSafe T (setDst env dst v) := by
  cases dst with
  | none => exact he
  | some d => obtain ⟨_, x⟩ := d; exact envSafe_set he hv

/-- Statements at one fuel level, given the calls at that level. -/
theorem stmt_bound (hX : ExtSafe T X) (n : Nat)
    (hcall : ∀ f vs st, lfCall P T n f = true → ObjSafe T st → (∀ v ∈ vs, FnIn T v) →
      costCall P X n f vs st ≤ boundCall P T n f ∧
      ∀ v st', callStmt P X n f vs st = .ok (v, st') → FnIn T v ∧ ObjSafe T st') :
    ∀ (s : Stmt) (env : Env) (st : St), lfSAux T (lfCall P T n) s = true → ObjSafe T st → EnvSafe T env →
      costS P X n env st s ≤ boundSAux P T (boundCall P T n) n s ∧
      ∀ env' st', exec P X n env st s = .ok (env', st') → ObjSafe T st' ∧ EnvSafe T env' := by
  intro s
  induction s with
  | skip =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h; cases h; exact ⟨hs, he⟩
  | seq a b iha ihb =>
    intro env st hlf hs he
    simp only [lfSAux, Bool.and_eq_true] at hlf
    obtain ⟨ca, ra⟩ := iha env st hlf.1 hs he
    refine ⟨?_, fun env' st' h => ?_⟩
    · rw [costS]; simp only [boundSAux]
      cases hea : exec P X n env st a with
      | ok r =>
        obtain ⟨e₁, s₁⟩ := r
        obtain ⟨h1, h2⟩ := ra e₁ s₁ hea
        have := (ihb e₁ s₁ hlf.2 h1 h2).1
        simp only; omega
      | ub => simp only; omega
      | oof => simp only; omega
    · rw [exec] at h
      obtain ⟨⟨e₁, s₁⟩, h1, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨hs₁, he₁⟩ := ra e₁ s₁ h1
      exact (ihb e₁ s₁ hlf.2 hs₁ he₁).2 env' st' h
  | decl t x e =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨v, hv, h⟩ := Res.bind_eq_ok.1 h
    cases h; exact ⟨hs, envSafe_set he (eval_safe P n st env e v hs he hv)⟩
  | assign x e =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨v, hv, h⟩ := Res.bind_eq_ok.1 h
    cases h; exact ⟨hs, envSafe_set he (eval_safe P n st env e v hs he hv)⟩
  | st p o v =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨s₁, h1, h⟩ := Res.bind_eq_ok.1 h
    cases h
    exact ⟨fun id fl i => by rw [store_obj h1]; exact hs id fl i, he⟩
  | stp p o v =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨_, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨s₁, h1, h⟩ := Res.bind_eq_ok.1 h
    cases h
    exact ⟨fun id fl i => by rw [store_obj h1]; exact hs id fl i, he⟩
  | setf o f v =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨x, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, hy, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · split at h
      · cases h; exact ⟨objSafe_setObj hs (eval_safe P n st env v y hs he hy), he⟩
      · cases h
    · cases h
  | sete o f i v =>
    intro env st _ hs he
    refine ⟨by rw [costS]; simp [boundSAux], fun env' st' h => ?_⟩
    rw [exec] at h
    obtain ⟨x, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨y, _, h⟩ := Res.bind_eq_ok.1 h
    obtain ⟨z, hz, h⟩ := Res.bind_eq_ok.1 h
    split at h
    · split at h
      · cases h; exact ⟨objSafe_setObj hs (eval_safe P n st env v z hs he hz), he⟩
      · cases h
    · cases h
  | ite c a b iha ihb =>
    intro env st hlf hs he
    simp only [lfSAux, Bool.and_eq_true] at hlf
    obtain ⟨ca, ra⟩ := iha env st hlf.1 hs he
    obtain ⟨cb, rb⟩ := ihb env st hlf.2 hs he
    refine ⟨?_, fun env' st' h => ?_⟩
    · rw [costS]; simp only [boundSAux]
      split
      · split
        · have := Nat.le_max_left (boundSAux P T (boundCall P T n) n a) (boundSAux P T (boundCall P T n) n b)
          omega
        · have := Nat.le_max_right (boundSAux P T (boundCall P T n) n a) (boundSAux P T (boundCall P T n) n b)
          omega
        · omega
      · omega
    · rw [exec] at h
      obtain ⟨x, _, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨t, _, h⟩ := Res.bind_eq_ok.1 h
      split at h
      · exact ra env' st' h
      · exact rb env' st' h
  | loop i w e body _ =>
    intro env st hlf; simp [lfSAux] at hlf
  | call dst f args =>
    intro env st hlf hs he
    simp only [lfSAux] at hlf
    refine ⟨?_, fun env' st' h => ?_⟩
    · rw [costS]; simp only [boundSAux]
      split
      · next vs hvs =>
        have := (hcall f vs st hlf hs (evalArgs_safe P n st env args vs hs he hvs)).1
        omega
      · omega
    · rw [exec] at h
      obtain ⟨vs, hvs, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨⟨v, s₁⟩, h1, h⟩ := Res.bind_eq_ok.1 h
      simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hv, hs₁⟩ := (hcall f vs st hlf hs (evalArgs_safe P n st env args vs hs he hvs)).2 v _ h1
      exact ⟨hs₁, envSafe_setDst he hv⟩
  | icall dst fp args =>
    intro env st hlf hs he
    simp only [lfSAux, List.all_eq_true] at hlf
    refine ⟨?_, fun env' st' h => ?_⟩
    · rw [costS]; simp only [boundSAux]
      split
      · next vs f hvs hfp =>
        have hf := eval_safe P n st env fp _ hs he hfp f rfl
        have h1 := (hcall f vs st (hlf f hf) hs (evalArgs_safe P n st env args vs hs he hvs)).1
        have h2 := le_maxOver (g := boundCall P T n) hf
        omega
      · omega
    · rw [exec] at h
      obtain ⟨vs, hvs, h⟩ := Res.bind_eq_ok.1 h
      obtain ⟨fv, hfv, h⟩ := Res.bind_eq_ok.1 h
      have hsafe := evalArgs_safe P n st env args vs hs he hvs
      split at h
      · next f =>
        obtain ⟨⟨v, s₁⟩, h1, h⟩ := Res.bind_eq_ok.1 h
        simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hf := eval_safe P n st env fp _ hs he hfv f rfl
        obtain ⟨hv, hs₁⟩ := (hcall f vs st (hlf f hf) hs hsafe).2 v _ h1
        exact ⟨hs₁, envSafe_setDst he hv⟩
      · next k =>
        split at h
        · next v s₁ hx =>
          simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hv, hs₁⟩ := hX k st vs v _ hx hs
          exact ⟨hs₁, envSafe_setDst he hv⟩
        · cases h
      · cases h

/-- Calls: the steps are at most the bound, and results keep function values in `T`. -/
theorem call_bound (hX : ExtSafe T X) : ∀ (n : Nat) (f : String) (vs : List Val) (st : St),
    lfCall P T n f = true → ObjSafe T st → (∀ v ∈ vs, FnIn T v) →
      costCall P X n f vs st ≤ boundCall P T n f ∧
      ∀ v st', callStmt P X n f vs st = .ok (v, st') → FnIn T v ∧ ObjSafe T st' := by
  intro n
  induction n with
  | zero =>
    intro f vs st _ _ _
    refine ⟨by rw [costCall]; simp [boundCall], fun v st' h => ?_⟩
    rw [callStmt] at h; cases h
  | succ n ih =>
    intro f vs st hlf hs hvs
    have hst := stmt_bound (P := P) hX n ih
    simp only [lfCall] at hlf
    refine ⟨?_, fun v st' h => ?_⟩
    · rw [costCall]; simp only [boundCall]
      split
      · next fn hfn =>
        rw [hfn] at hlf; simp only at hlf
        split
        · next env hb =>
          have h1 := (hst fn.body env st hlf hs (bindArgs_safe hvs hb)).1
          split
          · split <;> omega
          · omega
        · omega
      · omega
    · rw [callStmt] at h
      split at h
      · next fn hfn =>
        rw [hfn] at hlf; simp only at hlf
        split at h
        · next env hb =>
          have he := bindArgs_safe hvs hb
          obtain ⟨⟨e₁, s₁⟩, h1, h⟩ := Res.bind_eq_ok.1 h
          obtain ⟨hs₁, he₁⟩ := (hst fn.body env st hlf hs he).2 e₁ s₁ h1
          cases hres : fn.result with
          | some r =>
            rw [hres] at h
            obtain ⟨rv, hr, h⟩ := Res.bind_eq_ok.1 h
            simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨eval_safe P n s₁ e₁ r rv hs₁ he₁ hr, hs₁⟩
          | none =>
            rw [hres] at h
            simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨fun _ h => (by cases h), hs₁⟩
        · cases h
      · cases h

end

end Valloc.C
