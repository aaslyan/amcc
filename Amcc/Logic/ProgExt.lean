import Amcc.Logic.Basic

/-!
# A program inside a larger one

`ExtOf p p'`: `p'` has `p`'s structs and finds every function `p` finds, as
`p` does. Then every successful run in `p` is the same run in `p'`
(`execStmt_extOf`, `callAt_extOf`): the call specifications, stated for
AMCC's program, hold in a client's program that holds it (the client's own
functions appended). And a call in a program without host calls keeps the
trace and the host (`callAt_io`).
-/

namespace Amcc.Logic

open CSubset

/-- `p'` has `p`'s structs (an allocation's zero value is read from them) and
finds every function `p` finds, as `p` does. -/
def ExtOf (p p' : Program) : Prop :=
  p'.structs = p.structs ∧ ∀ g fd, lookupFun p g = .ok fd → lookupFun p' g = .ok fd

theorem forLoop_imp {B₁ B₂ : CSubset.Store → Except CSubset.Err (CSubset.Store × CSubset.Outcome)} {x : Ident}
    (hB : ∀ σ r, B₁ σ = .ok r → B₂ σ = .ok r) :
    ∀ (n i : Nat) (σ : CSubset.Store) (r : CSubset.Store × CSubset.Outcome),
      forLoop B₁ x i n σ = .ok r → forLoop B₂ x i n σ = .ok r
  | 0, _, _, _, h => h
  | n + 1, i, σ, r, h => by
    simp only [forLoop, bind, Except.bind] at h ⊢
    cases h1 : B₁ (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error e => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      rw [hB _ _ h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact forLoop_imp hB n (i + 1) σ1 r h
      | ret v => exact h

theorem execAt_extOf {p p' : Program} (hE : ExtOf p p')
    {c₁ c₂ : CSubset.Stmt → CSubset.Store → Except CSubset.Err (CSubset.Store × CSubset.Outcome)}
    (hc : ∀ s σ r, c₁ s σ = .ok r → c₂ s σ = .ok r) :
    ∀ (s : CSubset.Stmt) (σ : CSubset.Store) (r : CSubset.Store × CSubset.Outcome),
      execAt p c₁ s σ = .ok r → execAt p' c₂ s σ = .ok r
  | .skip, _, _, h => h
  | .assign _ _, _, _, h => h
  | .ret none, _, _, h => h
  | .ret (some _), _, _, h => h
  | .host _ _ _, _, _, h => h
  | .alloc x t n, σ, r, h => by
    have e : allocReq p' σ t n = allocReq p σ t n := by cases n <;> simp only [allocReq, hE.1]
    rw [show execAt p' c₂ (.alloc x t n) σ = execAt p c₁ (.alloc x t n) σ by simp only [execAt, e]]
    exact h
  | .free _ _, _, _, h => h
  | .seq a b, σ, r, h => by
    rw [execAt_seq'] at h ⊢
    cases h1 : execAt p c₁ a σ with
    | error e => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      rw [execAt_extOf hE hc a σ r1 h1]
      obtain ⟨σ1, o⟩ := r1
      cases o with
      | normal => exact execAt_extOf hE hc b σ1 r h
      | ret v => exact h
  | .cond e a b, σ, r, h => by
    rw [execAt_cond'] at h ⊢
    cases h1 : CSubset.evalExpr σ e with
    | error e => rw [h1] at h; cases h
    | ok v =>
      rw [h1] at h
      simp only [bind, Except.bind] at h ⊢
      cases v with
      | bool y => cases y with
        | true => exact execAt_extOf hE hc a σ r h
        | false => exact execAt_extOf hE hc b σ r h
      | _ => exact h
  | .forN x b body, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : evalIndex σ b with
    | error e => rw [h1] at h; cases h
    | ok n =>
      rw [h1] at h
      exact forLoop_imp (fun σ r h => execAt_extOf hE hc body σ r h) n 0 σ r h
  | .forW x b g body, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : evalIndex σ b with
    | error e => rw [h1] at h; cases h
    | ok n =>
      rw [h1] at h
      exact Amcc.Logic.forLoopW_mono (fun σ r h => execAt_extOf hE hc body σ r h) n 0 σ r h
  | .call dst f args, σ, r, h => by
    simp only [execAt, bind, Except.bind] at h ⊢
    cases h1 : lookupFun p f with
    | error e => rw [h1] at h; cases h
    | ok fd =>
      rw [h1] at h
      rw [hE.2 f fd h1]
      simp only at h ⊢
      cases h2 : List.mapM (CSubset.evalExpr σ) args with
      | error e => rw [h2] at h; cases h
      | ok vs =>
        rw [h2] at h
        simp only at h ⊢
        cases h3 : buildFrame σ.toMem fd vs with
        | error e => rw [h3] at h; cases h
        | ok fr =>
          rw [h3] at h
          simp only at h ⊢
          cases h4 : c₁ fd.body (σ.toMem.toStore fr) with
          | error e => rw [h4] at h; cases h
          | ok r4 =>
            rw [h4] at h
            rw [hc _ _ _ h4]
            exact h

theorem execStmt_extOf {p p' : Program} (hE : ExtOf p p') :
    ∀ (d : Nat) (s : CSubset.Stmt) (σ : CSubset.Store) (r : CSubset.Store × CSubset.Outcome),
      execStmt p d s σ = .ok r → execStmt p' d s σ = .ok r
  | 0, s, σ, r, h => execAt_extOf hE (fun _ _ _ h => by cases h) s σ r h
  | d + 1, s, σ, r, h => execAt_extOf hE (execStmt_extOf hE d) s σ r h

theorem callAt_extOf {p p' : Program} (hE : ExtOf p p') {d : Nat} {m : Mem} {f : Ident}
    {args : List Value} {r : Mem × Option Value}
    (h : Amcc.Logic.callAt p d m f args = .ok r) :
    Amcc.Logic.callAt p' d m f args = .ok r := by
  simp only [Amcc.Logic.callAt, bind, Except.bind] at h ⊢
  cases h1 : lookupFun p f with
  | error e => rw [h1] at h; cases h
  | ok fd =>
    rw [h1] at h
    rw [hE.2 f fd h1]
    simp only at h ⊢
    cases h2 : buildFrame m fd args with
    | error e => rw [h2] at h; cases h
    | ok fr =>
      rw [h2] at h
      simp only at h ⊢
      cases h3 : execStmt p d fd.body (m.toStore fr) with
      | error e => rw [h3] at h; cases h
      | ok r3 =>
        rw [h3] at h
        rw [execStmt_extOf hE d _ _ _ h3]
        exact h

theorem extOf_trans {p₁ p₂ p₃ : Program} (h₁ : ExtOf p₁ p₂) (h₂ : ExtOf p₂ p₃) : ExtOf p₁ p₃ :=
  ⟨h₂.1.trans h₁.1, fun g fd h => h₂.2 g fd (h₁.2 g fd h)⟩

/-- **A call in a program without host calls keeps the trace and the host.** -/
theorem callAt_io {p : Program} (hp : p.hostFree = true) {d : Nat} {m m' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} (h : callAt p d m f args = .ok (m', v)) :
    m'.tr = m.tr ∧ m'.host = m.host := by
  simp only [callAt] at h
  obtain ⟨fd, hfd, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have hs : fd.body.hostFree = true := by
    simp only [Program.hostFree, List.all_eq_true] at hp; exact hp fd (lookupFun_mem hfd)
  have k := execStmt_io (hf := true) (fun _ => hp) _ _ _ _ _ (fun _ => hs) hr
  cases o with
  | normal => cases h; exact ⟨k.2 rfl, k.1⟩
  | ret w => cases h; exact ⟨k.2 rfl, k.1⟩

end Amcc.Logic
