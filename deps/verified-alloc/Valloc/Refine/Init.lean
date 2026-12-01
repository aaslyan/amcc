import Valloc.Refine.Grow

/-!
# `tlsf_init` gives an empty heap

The two loops fill the bitmaps with zeros and the list heads with `NULL`;
the C state then represents the empty model state.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- Entries `j ..< k` of field `f` of object `id` set to `v`. -/
def fill (st : St) (id : Nat) (f : Field) (v : Val) (j k : Nat) : St :=
  { st with obj := fun id' f' m => if id' = id ∧ f' = f ∧ j ≤ m ∧ m < k then v else st.obj id' f' m }

theorem Env.set_set {e : Env} {x : String} {a b : Val} : (e.set x a).set x b = e.set x b := by
  funext y; simp only [Env.set]; split <;> rfl

theorem fill_step {st : St} {id : Nat} {f : Field} {v : Val} {j k : Nat} (hj : j < k) :
    fill (st.setObj id f j v) id f v (j + 1) k = fill st id f v j k := by
  cases st
  simp only [fill, St.setObj, St.mk.injEq, true_and]
  funext id' f' m
  by_cases h1 : id' = id <;> by_cases h2 : f' = f <;> by_cases h3 : m = j <;>
    by_cases h4 : j + 1 ≤ m <;> by_cases h5 : m < k <;> simp [h1, h2, h3, h4, h5] <;> omega

theorem fill_one {st : St} {id : Nat} {f : Field} {v : Val} {j : Nat} :
    st.setObj id f j v = fill st id f v j (j + 1) := by
  cases st
  simp only [fill, St.setObj, St.mk.injEq, true_and]
  funext id' f' m
  by_cases h1 : id' = id <;> by_cases h2 : f' = f <;> by_cases h3 : m = j <;>
    simp [h1, h2, h3] <;> omega

/-- A loop `for i in j..<k: o->f[i] = e` with `e` a constant. -/
theorem execLoop_fill {P : Prog} {X : Ext} {fuel : Nat} {i h : String} {w : W} {f : Field} {e : Exp}
    {id : Nat} {v : Val} (hhi : h ≠ i) (he : ∀ st env, eval P fuel st env e = .ok v) :
    ∀ (d j : Nat) (env : Env) (st : St), env h = .obj id → j + d + 1 ≤ f.size →
      execLoop P X fuel i w (.sete (.var h) f (.var i) e) (j + d + 1) j env st =
        .ok (env.set i (.int w (j + d)), fill st id f v j (j + d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro j env st hh hk
    rw [execLoop, dif_pos (by omega)]
    have hs : exec P X fuel (env.set i (.int w j)) st (.sete (.var h) f (.var i) e) =
        .ok (env.set i (.int w j), st.setObj id f j v) := by
      rw [exec]
      simp only [eval, Env.set, if_neg hhi, hh, if_pos, he, Res.bind_ok]
      simp [show j < f.size by omega]
    rw [hs]
    simp only [Res.bind_ok]
    rw [execLoop, dif_neg (by omega), fill_one]; rfl
  | succ d ih =>
    intro j env st hh hk
    rw [execLoop, dif_pos (by omega)]
    have hs : exec P X fuel (env.set i (.int w j)) st (.sete (.var h) f (.var i) e) =
        .ok (env.set i (.int w j), st.setObj id f j v) := by
      rw [exec]
      simp only [eval, Env.set, if_neg hhi, hh, if_pos, he, Res.bind_ok]
      simp [show j < f.size by omega]
    rw [hs]
    simp only [Res.bind_ok]
    have hh' : (env.set i (.int w j)) h = .obj id := by simp [Env.set, hhi, hh]
    have := ih (j + 1) (env.set i (.int w j)) (st.setObj id f j v) hh' (by omega)
    rw [show j + 1 + d + 1 = j + (d + 1) + 1 by omega, show j + 1 + d = j + (d + 1) by omega] at this
    rw [this, Env.set_set, fill_step (by omega)]

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem exec_loop_eval {P : Prog} {X : Ext} {n : Nat} {env : Env} {st : St} {i : String} {w : W}
    {e : Exp} {body : Stmt} {k : Nat} {r : Res (Env × St)}
    (he : eval P n st env e = .ok (.int w k)) (hl : execLoop P X n i w body k 0 env st = r) :
    exec P X n env st (.loop i w e body) = r := by
  rw [exec]; simp [he, hl]

theorem find_init : P.find "tlsf_init" = some fInit := by rfl

/-- A whole fill loop from index 0, as `exec` of the loop statement. -/
theorem exec_fill {P : Prog} {X : Ext} {fuel : Nat} {i h : String} {w : W} {f : Field} {e c : Exp}
    {id d : Nat} {v : Val} {env : Env} {st : St} (hhi : h ≠ i) (he : ∀ st env, eval P fuel st env e = .ok v)
    (hc : eval P fuel st env c = .ok (.int w (d + 1))) (hh : env h = .obj id) (hk : d + 1 ≤ f.size) :
    exec P X fuel env st (.loop i w c (.sete (.var h) f (.var i) e)) =
      .ok (env.set i (.int w d), fill st id f v 0 (d + 1)) := by
  apply exec_loop_eval hc
  have := execLoop_fill (P := P) (X := X) (w := w) hhi he d 0 env st hh (by simpa using hk)
  simpa using this

/-- `tlsf_init`: the C state represents the empty heap, and the heap keeps
the source, its context and the growth size (`2^30` for 0). -/
theorem init_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {src ctx : Val} {g : Nat}
    (hd : st.Disjoint) (hsrc : src ≠ .undef) (hctx : ctx ≠ .undef) :
    ∃ st', callStmt P X (n + 2) "tlsf_init" [.obj hid, src, ctx, .int .w64 g] st = .ok (.unit, st') ∧
      Rep st' hid loc State.empty ∧ st'.regions = st.regions ∧ (∀ a, st'.word a = st.word a) ∧
      st'.obj hid .src 0 = src ∧ st'.obj hid .src_ctx 0 = ctx ∧
      st'.obj hid .grow_bytes 0 = .int .w64 (if g = 0 then 2 ^ 30 else g) := by
  have hsrc' : ¬ src = .undef := hsrc
  have hctx' : ¬ ctx = .undef := hctx
  have hG : ∃ G, (if g = 0 then 2 ^ 30 else g) = G ∧ ((g = 0 ∧ G = 1073741824) ∨ (g ≠ 0 ∧ G = g)) := by
    by_cases h : g = 0 <;> simp [h]
  obtain ⟨G, hGe, hGc⟩ := hG
  rw [hGe]
  let st₁ := (((fill (fill (st.setObj hid .fl_bitmap 0 (.int .w32 0)) hid .sl_bitmap
      (.int .w32 (mask .w32 0)) 0 (23 + 1)) hid .heads .null 0 (767 + 1)).setObj hid .src 0 src).setObj
      hid .src_ctx 0 ctx).setObj hid .grow_bytes 0 (.int .w64 G)
  refine ⟨st₁, ?_, ?_, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  rotate_left 2
  · simp [st₁, St.setObj]
  · simp [st₁, St.setObj]
  · simp [st₁, St.setObj]
  · rcases hGc with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;>
    · apply callStmt_ok_void find_init rfl _ rfl
      all_goals (try simp only [fInit])
      all_goals cunfold
      all_goals (try simp only [seqs])
      rotate_left
      apply exec_seq
      · crun
      apply exec_seq
      · refine exec_fill (d := 23) (by decide) (fun _ _ => eval_lit) (by crun) rfl (by decide)
      apply exec_seq
      · refine exec_fill (d := 767) (by decide) (fun _ _ => eval_null) (by crun) rfl (by decide)
      crun
      all_goals try cside
  · have hgl : ∀ c, State.empty.getList c = [] := by
      intro c; simp only [State.getList, State.empty]
      by_cases hc : c < classes <;> simp [Array.getD, classes]
    refine ⟨fun r r' R R' h1 h2 hne => hd r r' R R' h1 h2 hne, fun R hR => by simp [State.empty] at hR,
      fun R hR => by simp [State.empty] at hR, fun c _ => by rw [hgl]; trivial, ?_⟩
    refine ⟨fun c hc => ?_, fun fl hfl => ⟨0, ?_, by omega, fun i _ => ?_⟩, ⟨0, ?_, by omega, fun i _ => ?_⟩⟩
    · rw [hgl]
      simp only [st₁, fill, St.setObj, classes] at hc ⊢
      simp [hc, pto]
    · simp only [st₁, fill, St.setObj]
      simp [hfl]
    · rw [hgl]; simp
    · simp [st₁, fill, St.setObj]
    · simp [hgl]

end Valloc.Refine
