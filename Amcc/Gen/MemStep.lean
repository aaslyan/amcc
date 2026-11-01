import Amcc.View.SpanLib

/-!
# Read-only blocks on one memory (card `ssim-read`)

`MR q c ss m loc Q`: the block `ss` run from memory `m` with locals `loc`
leaves `m` as it was and ends in `Q`. It is `View.VSch.VExR` with the
database replaced by a single memory, so a library function over spans can be
specified at the memory level (`span-lib`'s specifications are on the
database view, where a span's array must be part of the database; the ssim
reader reads a caller's line from anywhere). The rules are those of
`View/ReadOnly.lean`; `mstep` is `vstep` for them.
-/

namespace Amcc.Gen.MemStep

open CSubset Amcc.Logic Amcc.Exec
open Amcc.View (byteAt)

/-- **A block that only reads, on one memory.** -/
def MR (q : Program) (c : Cl) (ss : List Stmt) (m : Mem) (loc : Env) (Q : Env → Outcome → Prop) : Prop :=
  Ex q c ss (m.toStore loc) (fun σ o => σ.toMem = m ∧ Q σ.loc o)

/-- An expression's value, on one memory. -/
abbrev ME (m : Mem) (loc : Env) (e : Expr) (v : Value) : Prop := evalExpr (m.toStore loc) e = .ok v

variable {q : Program} {c : Cl} {m : Mem} {loc : Env} {Q : Env → Outcome → Prop} {as : List Stmt}

theorem mr_nil (h : Q loc .normal) : MR q c [] m loc Q := ex_nil ⟨rfl, h⟩

theorem mr_ret {e : Expr} {v : Value} (he : ME m loc e v) (h : Q loc (.ret (some v))) :
    MR q c (.ret (some e) :: as) m loc Q :=
  ex_ret (by simp only [execAt, he, bind, Except.bind]; rfl) ⟨rfl, h⟩

theorem mr_svar {x : Ident} {e : Expr} {v : Value} (hx : (loc.get? x).isSome) (he : ME m loc e v)
    (hk : MR q c as m (loc.set x v) Q) : MR q c (.assign (.var x) e :: as) m loc Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_set_var hv0 he) hk

theorem mr_cond {e : Expr} {a b : Stmt} {β : Bool} (he : ME m loc e (.bool β))
    (hk : MR q c ((if β then a else b) :: as) m loc Q) : MR q c (.cond e a b :: as) m loc Q :=
  ex_cond he hk

theorem mr_blk {ss : List Stmt} (hk : MR q c (ss ++ as) m loc Q) : MR q c (Stmt.block ss :: as) m loc Q :=
  ex_blk hk

theorem mr_skip (hk : MR q c as m loc Q) : MR q c (.skip :: as) m loc Q := ex_cons rfl hk

/-- **A `forN` loop that only reads**, by an invariant on the locals. -/
theorem mr_forN {x : Ident} {bd : Index} {ss : List Stmt} {n : Nat}
    (hb : evalIndex (m.toStore loc) bd = .ok n)
    (I : Nat → Env → Prop) (h0 : I 0 loc)
    (hstep : ∀ i loc', i < n → I i loc' →
      MR q c ss m (loc'.set x (.u32 (UInt32.ofNat i))) (fun loc'' o => o = .normal ∧ I (i + 1) loc''))
    (hk : ∀ loc', I n loc' → MR q c as m (loc'.set x (.u32 (UInt32.ofNat n))) Q) :
    MR q c (.forN x bd (Stmt.block ss) :: as) m loc Q := by
  refine ex_forN_inv hb (fun i σ => σ.toMem = m ∧ I i σ.loc)
    (fun i σ hi ⟨h1, h2⟩ => ?_) ⟨rfl, h0⟩ (fun σ ⟨h1, h2⟩ => ?_)
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    obtain ⟨σ₁, o, hx, hm, ho, hI⟩ := hstep i σ.loc hi h2
    exact ⟨σ₁, o, hx, ho, hm, hI⟩
  · have e : σ = m.toStore σ.loc := by rw [← h1]; rfl
    rw [e]
    exact hk σ.loc h2

/-- **Calling a function that only reads.** -/
theorem mr_call {d : Nat} {x f : Ident} {args : List Expr} {vs : List Value} {w : Value}
    (hx : (loc.get? x).isSome) (hargs : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hc : callAt q d m f vs = .ok (m, some w))
    (hk : MR q (cl q (d + 1)) as m (loc.set x w) Q) :
    MR q (cl q (d + 1)) (.call (some x) f args :: as) m loc Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact ex_cons (x_call_some hv0 hargs hc) hk

/-- **A function that only reads, as a call**: it returns `w`, memory unchanged. -/
theorem mr_callR {d : Nat} {f : Ident} {args : List Value} {fd : FunDef} {fr : Env} {ss : List Stmt}
    {w : Value} (hlk : lookupFun q f = .ok fd) (hfr : buildFrame m fd args = .ok fr)
    (hb : fd.body = Stmt.block ss) (h : MR q (cl q d) ss m fr (fun _ o => outV o = some w)) :
    callAt q d m f args = .ok (m, some w) :=
  callAt_val hlk hfr hb (by
    obtain ⟨σ, o, h1, h2, h3⟩ := h
    exact ⟨σ, o, h1, h2, h3⟩)

/-! ## Expressions -/

theorem me_spanLen {e : Expr} {P : Path} {o n : Nat} (he : ME m loc e (.span P o n)) :
    ME m loc (.spanLen e) (.u32 (UInt32.ofNat n)) := by
  unfold ME; rw [evalExpr_spanLen_ok he]; rfl

/-- `s.p[i]`, with the span's array holding `bs`. -/
theorem me_spanAt {e ei : Expr} {P : Path} {o n : Nat} {i : UInt32} {bs : List UInt8}
    (he : ME m loc e (.span P o n)) (hi : ME m loc ei (.u32 i))
    (hP : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hlt : i.toNat < n) :
    ME m loc (.spanAt e ei) (.u8 (byteAt bs (o + i.toNat))) := by
  unfold ME
  rw [evalExpr_spanAt_ok he hi]
  refine spanAtV_ok (by rw [readMem_toStore]; exact hP) hlt ?_
  exact Amcc.View.getElem?_map_u8 (by omega)

theorem me_spanSub {e eo en : Expr} {P : Path} {o n : Nat} {a b : UInt32}
    (he : ME m loc e (.span P o n)) (ho : ME m loc eo (.u32 a)) (hn : ME m loc en (.u32 b))
    (hb : a.toNat + b.toNat ≤ n) : ME m loc (.spanSub e eo en) (.span P (o + a.toNat) b.toNat) := by
  unfold ME
  rw [evalExpr_spanSub_ok he ho hn]
  exact spanSubV_ok hb

theorem me_cast {t : ScalarTy} {a : Expr} {va w : Value} (ha : ME m loc a va)
    (hw : evalCast t va = .ok w) : ME m loc (.cast t a) w := by
  unfold ME
  simp only [evalExpr, ha, bind, Except.bind, hw]

theorem me_bin {o : BinOp} (h1 : o ≠ .land) (h2 : o ≠ .lor) {a b : Expr} {va vb w : Value}
    (ha : ME m loc a va) (hb : ME m loc b vb) (hw : evalBin o va vb = .ok w) : ME m loc (.bin o a b) w :=
  ev_bin_ok h1 h2 ha hb hw

theorem me_lor {a b : Expr} {x y : Bool} (ha : ME m loc a (.bool x)) (hb : ME m loc b (.bool y)) :
    ME m loc (.bin .lor a b) (.bool (x || y)) := by
  unfold ME
  cases x <;> simp only [evalExpr, ha, hb, bind, Except.bind] <;> rfl

theorem me_land {a b : Expr} {x y : Bool} (ha : ME m loc a (.bool x)) (hb : ME m loc b (.bool y)) :
    ME m loc (.bin .land a b) (.bool (x && y)) := by
  unfold ME
  cases x <;> simp only [evalExpr, ha, hb, bind, Except.bind] <;> rfl

theorem me_lnot {a : Expr} {y : Bool} (ha : ME m loc a (.bool y)) : ME m loc (.un .lnot a) (.bool (!y)) :=
  ev_lnot ha

/-- Evaluate an expression on one memory. -/
syntax "meval_tac" : tactic

macro_rules
  | `(tactic| meval_tac) =>
    `(tactic|
      first
      | exact ev_var rfl
      | rfl
      | (apply me_lor <;> meval_tac)
      | (apply me_land <;> meval_tac)
      | (apply me_lnot; meval_tac)
      | (apply me_bin
         · decide
         · decide
         · meval_tac
         · meval_tac
         · simp [evalBin, evalDivMod, evalShr, *]; try rfl; done)
      | (apply me_cast
         · meval_tac
         · simp [evalCast, *]; try rfl; done)
      | (apply me_spanLen; meval_tac)
      | (apply me_spanSub
         · meval_tac
         · meval_tac
         · meval_tac
         · first | assumption | omega)
      | (apply me_spanAt
         · meval_tac
         · meval_tac
         · assumption
         · first | assumption | omega
         · first | assumption | omega))

/-- Step one straight-line statement of a read-only block. -/
syntax "mstep" : tactic

macro_rules
  | `(tactic| mstep) =>
    `(tactic|
      first
      | apply mr_skip
      | (apply mr_blk; simp only [List.cons_append, List.nil_append])
      | (apply mr_svar
         · exact rfl
         · meval_tac)
      | (apply mr_cond (β := false)
         · meval_tac
         simp only [Bool.false_eq_true, if_false])
      | (apply mr_cond (β := true)
         · meval_tac
         simp only [if_true])
      | (apply mr_ret
         · meval_tac
         · first | exact rfl | simp [outV, *])
      | exact mr_nil (by first | exact ⟨rfl, _, rfl⟩ | simp [*]))

end Amcc.Gen.MemStep
