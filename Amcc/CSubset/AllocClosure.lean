import Amcc.CSubset.Eval
import Amcc.Logic.Basic

/-!
# A call that allocates nothing keeps the allocator's next block

`Store.next` is the identity the allocator gives the next block it grants;
only `Stmt.alloc` moves it. A call whose function, and every function it can
call, has no `alloc` and no `free` statement keeps `next` and the
allocator's history (`callAt_keeps`).

`Program.afFun q n f` checks that by walking the call graph from `f` in `q`,
`n` calls deep. It is decidable, so a client proves it for a concrete program
by `decide`, and carries it to every program that holds `q`'s functions
(`afFun_ext`).
-/

namespace CSubset

/-- The functions a statement calls. -/
def Stmt.callees : Stmt → List Ident
  | .seq a b | .cond _ a b => a.callees ++ b.callees
  | .forN _ _ b | .forW _ _ _ b => b.callees
  | .call _ f _ => [f]
  | _ => []

/-- **`f` and everything it calls, `n` calls deep, allocate and free nothing**, in `q`. -/
def Program.afFun (q : Program) : Nat → Ident → Bool
  | 0, _ => false
  | n + 1, f =>
    match lookupFun q f with
    | .ok fd => fd.body.allocFree && fd.body.callees.all (q.afFun n)
    | .error _ => false

/-- What a run keeps when it allocates and frees nothing. -/
def KeepsNx (σ σ' : Store) : Prop := σ'.next = σ.next ∧ σ'.ah = σ.ah

theorem keepsNx_refl (σ : Store) : KeepsNx σ σ := ⟨rfl, rfl⟩

theorem KeepsNx.trans {a b c : Store} (h₁ : KeepsNx a b) (h₂ : KeepsNx b c) : KeepsNx a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem setRoot_next (σ : Store) (r : Root) (v : Value) : (σ.setRoot r v).next = σ.next := by
  cases r <;> rfl

theorem writeLoc_keepsNx {σ σ' : Store} {loc : Loc} {v : Value} (h : writeLoc σ loc v = .ok σ') :
    KeepsNx σ σ' := by
  refine ⟨?_, (writeLoc_al h).2⟩
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; rfl
  | glb p =>
    simp only [writeLoc] at h
    cases hro : p.root.isRo with
    | true => rw [hro] at h; cases h
    | false =>
      rw [hro] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' =>
        rw [hw] at h; cases h
        simp only [Store.writePath] at hw
        cases hr : σ.rootVal p.root with
        | none => rw [hr] at hw; cases hw
        | some rv =>
          rw [hr] at hw
          simp only at hw
          cases hs : rv.setPath p.steps v with
          | none => rw [hs] at hw; cases hw
          | some rv' => rw [hs] at hw; cases hw; exact setRoot_next _ _ _

theorem forLoop_keepsNx {bodyExec : Store → Except Err (Store × Outcome)} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsNx σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoop bodyExec x i n σ = .ok (σ', o) → KeepsNx σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoop] at h; cases h; exact keepsNx_refl _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoop] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 : KeepsNx σ σ₁ := (show KeepsNx σ (σ.setLocal x (.u32 (UInt32.ofNat i))) from ⟨rfl, rfl⟩).trans
      (hb _ _ _ hr)
    cases o₁ with
    | normal => exact k1.trans (ih _ _ _ _ h)
    | ret v => cases h; exact k1

theorem forLoopW_keepsNx {bodyExec : Store → Except Err (Store × Outcome)} {g : Expr} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsNx σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoopW bodyExec g x i n σ = .ok (σ', o) →
      KeepsNx σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoopW] at h; cases h; exact keepsNx_refl _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    have k0 : KeepsNx σ (σ.setLocal x (.u32 (UInt32.ofNat i))) := ⟨rfl, rfl⟩
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; exact k0
      | true =>
        simp only at h
        obtain ⟨r, hr, h⟩ := bindOk h
        obtain ⟨σ₁, o₁⟩ := r
        have k1 := k0.trans (hb _ _ _ hr)
        cases o₁ with
        | normal => exact k1.trans (ih _ _ _ _ h)
        | ret v => cases h; exact k1
    | _ => cases h

/-- **A statement that allocates and frees nothing, calling only functions in
`A`, keeps `next` and the history**, when every call of a function in `A` does. -/
theorem execAt_keepsNx {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)} {A : Ident → Prop}
    (hc : ∀ f fd, A f → lookupFun p f = .ok fd → ∀ σ σ' o, callee fd.body σ = .ok (σ', o) → KeepsNx σ σ') :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome), s.allocFree = true → (∀ g ∈ s.callees, A g) →
      execAt p callee s σ = .ok (σ', o) → KeepsNx σ σ' := by
  intro s
  induction s with
  | skip => intro σ σ' o _ _ h; simp only [execAt] at h; cases h; exact keepsNx_refl _
  | assign l e =>
    intro σ σ' o _ _ h
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ'', hw, h⟩ := bindOk h
    cases h
    exact writeLoc_keepsNx hw
  | seq a b iha ihb =>
    intro σ σ' o hs hA h
    simp only [Stmt.allocFree, Bool.and_eq_true] at hs
    simp only [execAt] at h
    obtain ⟨r, h₁, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := iha σ σ₁ o₁ hs.1 (fun g hg => hA g (List.mem_append_left _ hg)) h₁
    cases o₁ with
    | normal => exact k1.trans (ihb σ₁ σ' o hs.2 (fun g hg => hA g (List.mem_append_right _ hg)) h)
    | ret v => cases h; exact k1
  | cond c a b iha ihb =>
    intro σ σ' o hs hA h
    simp only [Stmt.allocFree, Bool.and_eq_true] at hs
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb
      · exact ihb σ σ' o hs.2 (fun g hg => hA g (List.mem_append_right _ hg)) h
      · exact iha σ σ' o hs.1 (fun g hg => hA g (List.mem_append_left _ hg)) h
    | _ => cases h
  | forN x b body ih =>
    intro σ σ' o hs hA h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_keepsNx (fun σ σ' o hb => ih σ σ' o hs hA hb) n 0 σ σ' o h
  | forW x b g body ih =>
    intro σ σ' o hs hA h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_keepsNx (fun σ σ' o hb => ih σ σ' o hs hA hb) n 0 σ σ' o h
  | ret oe =>
    intro σ σ' o _ _ h
    cases oe with
    | none => simp only [execAt] at h; cases h; exact keepsNx_refl _
    | some e =>
      simp only [execAt] at h
      obtain ⟨v, _, h⟩ := bindOk h
      cases h; exact keepsNx_refl _
  | trap k => intro σ σ' o _ _ h; cases h
  | alloc x t n => intro σ σ' o hs; simp [Stmt.allocFree] at hs
  | free x => intro σ σ' o hs; simp [Stmt.allocFree] at hs
  | host dst f args =>
    intro σ σ' o _ _ h
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | ret r =>
      rw [hr] at h
      cases dst with
      | none => cases h; exact ⟨rfl, rfl⟩
      | some x =>
        cases r with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₂, hw, h⟩ := bindOk h
          cases h
          exact (show KeepsNx σ { σ with tr := σ.tr ++ [(f, vs)] } from ⟨rfl, rfl⟩).trans (writeLoc_keepsNx hw)
    | trap _ => rw [hr] at h; cases dst <;> cases h
    | stuck => rw [hr] at h; cases dst <;> cases h
  | call dst f args =>
    intro σ σ' o _ hA h
    simp only [execAt] at h
    obtain ⟨fd, had, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨frame, _, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := hc f fd (hA f (by simp [Stmt.callees])) had _ _ _ hr
    have k2 : KeepsNx σ (σ₁.toMem.toStore σ.loc) := k1
    cases dst with
    | none => cases h; exact k2
    | some x =>
      cases o₁ with
      | normal => cases h
      | ret ov =>
        cases ov with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₃, hw, h⟩ := bindOk h
          cases h
          exact k2.trans (writeLoc_keepsNx hw)

/-- The functions `afFun q n` accepts, for some `n`. -/
def Program.AF (q : Program) (f : Ident) : Prop := ∃ n, q.afFun n f = true

theorem Program.AF.body {q : Program} {f : Ident} (h : q.AF f) :
    ∃ fd, lookupFun q f = .ok fd ∧ fd.body.allocFree = true ∧ ∀ g ∈ fd.body.callees, q.AF g := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => simp [Program.afFun] at h
  | succ n =>
    simp only [Program.afFun] at h
    cases hl : lookupFun q f with
    | error e => rw [hl] at h; cases h
    | ok fd =>
      rw [hl] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨fd, rfl, h.1, fun g hg => ⟨n, h.2 g hg⟩⟩

/-- **A run in `p` of a function `q` accepts keeps `next` and the history**,
when `p` holds `q`'s functions. -/
theorem execStmt_keepsNx {q p : Program} (hq : ∀ g fd, lookupFun q g = .ok fd → lookupFun p g = .ok fd) :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome), s.allocFree = true → (∀ g ∈ s.callees, q.AF g) →
      execStmt p d s σ = .ok (σ', o) → KeepsNx σ σ' := by
  intro d
  induction d with
  | zero => exact execAt_keepsNx (A := q.AF) (fun _ _ _ _ _ _ _ h => by cases h)
  | succ d ih =>
    refine execAt_keepsNx (A := q.AF) (fun f fd hf had σ σ' o h => ?_)
    obtain ⟨fd', hl, hs, hcs⟩ := hf.body
    have e : fd = fd' := by rw [hq _ _ hl] at had; cases had; rfl
    subst e
    exact ih fd.body σ σ' o hs hcs h

end CSubset

namespace Amcc.Logic
open CSubset

/-- **A call of a function `q` accepts, in a program holding `q`'s functions,
keeps the allocator's next block and its history.** -/
theorem callAt_keepsNx {q p : Program} (hq : ∀ g fd, lookupFun q g = .ok fd → lookupFun p g = .ok fd)
    {f : Ident} (hf : q.AF f) {d : Nat} {m m' : Mem} {args : List Value} {v : Option Value}
    (h : callAt p d m f args = .ok (m', v)) : m'.next = m.next ∧ m'.ah = m.ah := by
  obtain ⟨fd', hl, hs, hcs⟩ := hf.body
  simp only [callAt] at h
  obtain ⟨fd, had, h⟩ := bindOk h
  have e : fd = fd' := by rw [hq _ _ hl] at had; cases had; rfl
  subst e
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have k := execStmt_keepsNx hq d fd.body _ σ o hs hcs hr
  cases o with
  | normal => cases h; exact k
  | ret w => cases h; exact k

end Amcc.Logic
