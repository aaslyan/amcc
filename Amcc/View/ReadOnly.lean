import Amcc.View.Read
import Amcc.View.Field
import Amcc.Gen.InlaryProof

/-!
# Blocks that only read, on the database

`VExR V q c ss s loc Q`: the block `ss` run in program `q` from any memory
holding `s` returns to that same memory with `Q loc' o`. A helper that only
looks the database up (a find, a first, a test) is proved with these rules,
and `vcallR` gives the call with memory unchanged.

Also two rules for client blocks (`VEx`): `vex_setSame`, writing a field
the value it holds (memory unchanged, `wrP_self`), and `inl_qfind`, the
generated `qFind` of an inline array (a pointer to element `i`).
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP)

variable {p : Program}

/-- **A block that only reads, on the database.** -/
def VSch.VExR (V : VSch p) (q : Program) (c : Cl) (ss : List Stmt) (s : State V.np V.ni) (loc : Env)
    (Q : Env → Outcome → Prop) : Prop :=
  ∀ m, V.Abs m s → Ex q c ss (m.toStore loc) (fun σ o => σ.toMem = m ∧ Q σ.loc o)

variable {V : VSch p} {q : Program} {c : Cl} {s : State V.np V.ni} {loc : Env} {Q : Env → Outcome → Prop}
  {as : List Stmt}

theorem vexr_nil (h : Q loc .normal) : V.VExR q c [] s loc Q :=
  fun _ _ => ex_nil ⟨rfl, h⟩

theorem vexr_ret {e : Expr} {v : Value} (he : V.VEval s loc e v) (h : Q loc (.ret (some v))) :
    V.VExR q c (.ret (some e) :: as) s loc Q :=
  fun m hA => ex_ret (by simp only [execAt, he m hA, bind, Except.bind]; rfl) ⟨rfl, h⟩

theorem vexr_svar {x : Ident} {e : Expr} {v : Value} (hx : (loc.get? x).isSome) (he : V.VEval s loc e v)
    (hk : V.VExR q c as s (loc.set x v) Q) : V.VExR q c (.assign (.var x) e :: as) s loc Q := by
  intro m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_set_var hv0 (he m hA)) (hk m hA)

theorem vexr_cond {e : Expr} {a b : Stmt} {β : Bool} (he : V.VEval s loc e (.bool β))
    (hk : V.VExR q c ((if β then a else b) :: as) s loc Q) : V.VExR q c (.cond e a b :: as) s loc Q :=
  fun m hA => ex_cond (he m hA) (hk m hA)

theorem vexr_blk {ss : List Stmt} (hk : V.VExR q c (ss ++ as) s loc Q) : V.VExR q c (Stmt.block ss :: as) s loc Q :=
  fun m hA => ex_blk (hk m hA)

/-- Unpack a leading `.seq a b` in a read-only block, stepping like `.block`. -/
theorem vexr_seq {a b : Stmt} (hk : V.VExR q c (a :: b :: as) s loc Q) : V.VExR q c (.seq a b :: as) s loc Q :=
  fun m hA => ex_seq (hk m hA)

theorem vexr_skip (hk : V.VExR q c as s loc Q) : V.VExR q c (.skip :: as) s loc Q :=
  fun m hA => ex_cons rfl (hk m hA)

/-- **Calling a read.** -/
theorem vexr_read (hE : ExtOf p q) {d : Nat} {x f : Ident} {args : List Expr} {vs : List Value} {P : Value → Prop}
    (hx : (loc.get? x).isSome) (hargs : V.VArgs s loc args vs) (hr : V.VRead d s f vs P)
    (hk : ∀ w, P w → V.VExR q (cl q (d + 1)) as s (loc.set x w) Q) :
    V.VExR q (cl q (d + 1)) (.call (some x) f args :: as) s loc Q := by
  intro m hA
  obtain ⟨w, hc, hw⟩ := hr m hA
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_call_some hv0 (hargs m hA) (callAt_extOf hE hc)) (hk w hw m hA)

/-- **A `forN` loop with arbitrary body `Stmt` and possible early `return`, read-only.** -/
theorem vexr_forN_early {x : Ident} {bd : Index} {body : Stmt} {n : Nat}
    (hb : ∀ m, V.Abs m s → evalIndex (m.toStore loc) bd = .ok n)
    (I : Nat → Env → Prop) (h0 : I 0 loc)
    (hstep : ∀ i loc', i < n → I i loc' →
      V.VExR q c [body] s (loc'.set x (.u32 (UInt32.ofNat i)))
        (fun loc'' o =>
          match o with
          | .normal => I (i + 1) loc''
          | .ret v  => Q loc'' (.ret v)))
    (hk : ∀ loc', I n loc' → V.VExR q c as s (loc'.set x (.u32 (UInt32.ofNat n))) Q) :
    V.VExR q c (.forN x bd body :: as) s loc Q := by
  intro m hA
  refine ex_forN_early (hb m hA) (fun i σ => σ.toMem = m ∧ I i σ.loc)
    (fun i σ hi ⟨h1, h2⟩ => ?_) ⟨rfl, h0⟩ (fun σ ⟨h1, h2⟩ => ?_)
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    obtain ⟨σ₁, o, hx, hm, ho⟩ := hstep i σ.loc hi h2 m hA
    cases o <;> exact ⟨σ₁, _, hx, hm, ho⟩
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    exact hk σ.loc h2 m hA

/-- **A `forN` loop that only reads**, by an invariant on the locals. -/
theorem vexr_forN {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat}
    (hb : ∀ m, V.Abs m s → evalIndex (m.toStore loc) bd = .ok n)
    (I : Nat → Env → Prop) (h0 : I 0 loc)
    (hstep : ∀ i loc', i < n → I i loc' →
      V.VExR q c ss s (loc'.set x (.u32 (UInt32.ofNat i))) (fun loc'' o => o = .normal ∧ I (i + 1) loc''))
    (hk : ∀ loc', I n loc' → V.VExR q c as s (loc'.set x (.u32 (UInt32.ofNat n))) Q) :
    V.VExR q c (.forN x bd (Stmt.block ss) :: as) s loc Q :=
  vexr_forN_early hb I h0
    (fun i loc' hi hI => vexr_blk (by
      rw [List.append_nil]
      intro m hA
      obtain ⟨σ₁, o, hx, hm, rfl, hI'⟩ := hstep i loc' hi hI m hA
      exact ⟨σ₁, .normal, hx, hm, hI'⟩))
    hk

/-- **A client function that only reads, as a call**: it returns `w`, memory unchanged. -/
theorem vcallR {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env} {ss : List Stmt} {w : Value}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr) (hb : fd.body = Stmt.block ss)
    (h : V.VExR q (cl q d) ss s fr (fun _ o => outV o = some w)) {m : Mem} (hA : V.Abs m s) :
    callAt q d m f args = .ok (m, some w) :=
  callAt_val hlk (hfr m) hb (by
    obtain ⟨σ, o, h1, h2, h3⟩ := h m hA
    exact ⟨σ, o, h1, h2, h3⟩)

/-- **A read-only client function with arbitrary `fd.body` (`.seq` or `.block`), as a call.** -/
theorem vcallR_stmt {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env} {w : Value}
    (hlk : lookupFun q f = .ok fd) (hfr : ∀ m : Mem, buildFrame m fd args = .ok fr)
    (h : V.VExR q (cl q d) [fd.body] s fr (fun _ o => outV o = some w)) {m : Mem} (hA : V.Abs m s) :
    callAt q d m f args = .ok (m, some w) :=
  callAt_val_stmt hlk (hfr m) (by
    obtain ⟨σ, o, h1, h2, h3⟩ := h m hA
    exact ⟨σ, o, h1, h2, h3⟩)

/-! ## Two rules for client blocks -/

variable {T : Nat → Prop} {Q' : State V.np V.ni → Env → Outcome → Prop}

/-- **Writing a field the value it holds**: memory is unchanged. -/
theorem vex_setSame {x : Ident} {y : Obj} {g : Ident} {e : Expr} {v : Value}
    (hx : loc.get? x = some (.ptr y.path)) (hy : V.ValAt s y g) (hv : s.val y g = v)
    (he : V.VEval s loc e v) (hk : V.VEx q c as s loc Q' T) :
    V.VEx q c (.assign (.fld (.deref x) g) e :: as) s loc Q' T := by
  intro m ⟨F, hA⟩
  have hr := field_read hA hy
  rw [hv] at hr
  have hx' := x_set_pq (p := q) (c := c) hx hr (he m ⟨F, hA⟩)
  rw [wrP_self hr] at hx'
  exact vex_step hx' ⟨rfl, rfl⟩ ⟨F, hA⟩ hk

/-- An inline element's field that reads says the array is there, with the element. -/
theorem inl_arr {m : Mem} {b : Nat} {a f : Ident} {i : Nat} {w : Value}
    (h : rdP m (Obj.inl (.blk b) a i).path f = some w) :
    ∃ vs, rdP m (rowP b) a = some (.arr vs) ∧ i < vs.length := by
  simp only [rdP, readMem, Root.isRo, Bool.false_eq_true, ↓reduceIte, Store.readPath, fldPath, Obj.path] at h ⊢
  split at h
  · cases h
  · next rv hr =>
    simp only [rowP, Root.isRo, Bool.false_eq_true, ↓reduceIte, hr]
    simp only [List.cons_append, List.nil_append, Value.getPath] at h
    split at h
    · next va hva =>
      split at h
      · next ve hve =>
        cases va with
        | arr vs =>
          refine ⟨vs, by simp [Value.getPath, hva], ?_⟩
          simp only [Value.getStep] at hve
          rcases Nat.lt_or_ge i vs.length with hi | hi
          · exact hi
          · rw [List.getElem?_eq_none hi] at hve; cases hve
        | _ => simp [Value.getStep] at hve
      · cases h
    · cases h

/-- **An inline array's `qFind(i)`, on the database**: a pointer to element `i`,
memory unchanged. -/
theorem inl_qfind {c : FieldCtx} (hlk : lookupFun p (c.fn "qFind") = .ok (Inlary.qFindDef c)) (hng : c.glob = none)
    {b : Nat} {i : UInt32} {g : Ident} (hy : V.ValAt s (.inl (.blk b) c.fld i.toNat) g) (d : Nat) :
    V.VRead d s (c.fn "qFind") (argsV c (rowP b) ++ [.u32 i])
      (· = .ptr (Obj.inl (.blk b) c.fld i.toNat).path) := by
  intro m ⟨F, hA⟩
  obtain ⟨vs, hvs, hi⟩ := inl_arr (field_read hA hy)
  have hown : OwnerAt c (rowP b) := by unfold OwnerAt; rw [hng]; trivial
  exact ⟨_, Inlary.qFind_spec hlk hown hvs i hi d, rfl⟩

end Amcc.View
