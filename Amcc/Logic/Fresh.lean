import Amcc.Logic.Basic

/-!
# The counter is above every block

`Store.allocBlock` issues `σ.next` and bumps it, so a memory whose heap has
no block at or above its counter (`Mem.Fresh`) gets a block nobody else
holds. Every run keeps that, and never lowers the counter (`callAt_fresh`).

The frame rule (`Amcc/Logic/Frame.lean`) is stated without this invariant:
its conclusions speak of blocks below the counter, and `Fresh` is what turns
"a block the memory holds" into "a block below the counter" (`Mem.Fresh.lt`).
A memory built by `runProgram` or `runCalls` starts fresh (an empty heap,
counter `0`).
-/

namespace Amcc.Logic

open CSubset

/-- No block at or above the counter. -/
def _root_.CSubset.Store.Fresh (σ : Store) : Prop := ∀ x, σ.next ≤ x → σ.hp.get? x = none

/-- No block at or above the counter. -/
def _root_.CSubset.Mem.Fresh (m : Mem) : Prop := ∀ x, m.next ≤ x → m.hp.get? x = none

theorem _root_.CSubset.Mem.Fresh.lt {m : Mem} (h : m.Fresh) {x : Nat} (hx : (m.hp.get? x).isSome) : x < m.next := by
  apply Nat.lt_of_not_le
  intro hle
  rw [h x hle] at hx
  cases hx

theorem _root_.CSubset.Mem.fresh_empty (glb : Env) : Mem.Fresh { glb := glb, hp := [], next := 0 } :=
  fun _ _ => rfl

theorem _root_.CSubset.Mem.fresh_toStore {m : Mem} (h : m.Fresh) (loc : Env) : (m.toStore loc).Fresh := h

theorem _root_.CSubset.Store.fresh_toMem {σ : Store} (h : σ.Fresh) : σ.toMem.Fresh := h

/-- From `σ` to `σ'`: the counter does not go down, and freshness is kept. -/
def FreshStep (σ σ' : Store) : Prop := σ.next ≤ σ'.next ∧ (σ.Fresh → σ'.Fresh)

theorem FreshStep.refl (σ : Store) : FreshStep σ σ := ⟨Nat.le_refl _, id⟩

theorem FreshStep.trans {a b c : Store} (h₁ : FreshStep a b) (h₂ : FreshStep b c) : FreshStep a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun h => h₂.2 (h₁.2 h)⟩

/-- Same counter, and every block missing before is missing after. -/
theorem FreshStep.of_hp {σ σ' : Store} (hn : σ'.next = σ.next)
    (hh : ∀ x, σ.hp.get? x = none → σ'.hp.get? x = none) : FreshStep σ σ' :=
  ⟨by rw [hn]; exact Nat.le_refl _, fun h x hx => hh x (h x (by rw [← hn]; exact hx))⟩

theorem setLocal_fresh (σ : Store) (x : Ident) (v : Value) : FreshStep σ (σ.setLocal x v) :=
  ⟨Nat.le_refl _, id⟩

theorem setRoot_fresh (σ : Store) (r : Root) (v : Value) : FreshStep σ (σ.setRoot r v) := by
  cases r with
  | glob g => exact FreshStep.refl _
  | blk b =>
    refine FreshStep.of_hp rfl fun x hx => ?_
    simp only [Store.setRoot]
    by_cases e : x = b
    · subst e; rw [Heap.get?_set_self, hx]; rfl
    · rw [Heap.get?_set_ne _ e]; exact hx
  | ro g => exact FreshStep.refl _

theorem writePath_fresh {σ σ' : Store} {p : Path} {w : Value} (h : σ.writePath p w = some σ') :
    FreshStep σ σ' := by
  simp only [Store.writePath] at h
  cases hr : σ.rootVal p.root with
  | none => rw [hr] at h; cases h
  | some rv =>
    rw [hr] at h
    simp only at h
    cases hs : rv.setPath p.steps w with
    | none => rw [hs] at h; cases h
    | some rv' => rw [hs] at h; cases h; exact setRoot_fresh _ _ _

theorem writeLoc_fresh {σ σ' : Store} {loc : Loc} {v : Value} (h : writeLoc σ loc v = .ok σ') :
    FreshStep σ σ' := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; exact FreshStep.refl _
  | glb p =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' => rw [hw] at h; cases h; exact writePath_fresh hw

theorem heap_free_none : ∀ (h : Heap) (b y : Nat), h.get? y = none →
    Heap.get? (h.filter (fun kv => !(kv.1 == b))) y = none
  | [], _, _, _ => rfl
  | (k, w) :: t, b, y, hy => by
    have hk : k ≠ y := fun e => by subst e; simp [Heap.get?] at hy
    have ht : Heap.get? t y = none := by simpa [Heap.get?, hk] using hy
    by_cases e : k = b
    · subst e
      rw [List.filter_cons_of_neg (by simp)]
      exact heap_free_none t k y ht
    · rw [List.filter_cons_of_pos (by simpa using e)]
      simp only [Heap.get?, hk, if_false]
      exact heap_free_none t b y ht

theorem forLoop_fresh {bodyExec : Store → Except Err (Store × Outcome)} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → FreshStep σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoop bodyExec x i n σ = .ok (σ', o) →
      FreshStep σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoop] at h; cases h; exact setLocal_fresh _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoop] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 : FreshStep σ σ₁ := (setLocal_fresh σ x _).trans (hb _ _ _ hr)
    cases o₁ with
    | normal => exact k1.trans (ih _ _ _ _ h)
    | ret v => cases h; exact k1

theorem forLoopW_fresh {bodyExec : Store → Except Err (Store × Outcome)} {g : Expr} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → FreshStep σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoopW bodyExec g x i n σ = .ok (σ', o) →
      FreshStep σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoopW] at h; cases h; exact setLocal_fresh _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; exact setLocal_fresh _ _ _
      | true =>
        simp only at h
        obtain ⟨r, hr, h⟩ := bindOk h
        obtain ⟨σ₁, o₁⟩ := r
        have k1 : FreshStep σ σ₁ := (setLocal_fresh σ x _).trans (hb _ _ _ hr)
        cases o₁ with
        | normal => exact k1.trans (ih _ _ _ _ h)
        | ret v => cases h; exact k1
    | _ => cases h

theorem execAt_fresh {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)}
    (hc : ∀ fd ∈ p.funs, ∀ σ σ' o, callee fd.body σ = .ok (σ', o) → FreshStep σ σ') :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome), execAt p callee s σ = .ok (σ', o) →
      FreshStep σ σ' := by
  intro s
  induction s with
  | skip => intro σ σ' o h; simp only [execAt] at h; cases h; exact FreshStep.refl _
  | assign l e =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ'', hw, h⟩ := bindOk h
    cases h
    exact writeLoc_fresh hw
  | seq a b iha ihb =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨r, h₁, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := iha σ σ₁ o₁ h₁
    cases o₁ with
    | normal => exact k1.trans (ihb σ₁ σ' o h)
    | ret v => cases h; exact k1
  | cond c a b iha ihb =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb
      · exact ihb σ σ' o h
      · exact iha σ σ' o h
    | _ => cases h
  | forN x b body ih =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_fresh ih n 0 σ σ' o h
  | forW x b g body ih =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_fresh ih n 0 σ σ' o h
  | ret oe =>
    intro σ σ' o h
    cases oe with
    | none => simp only [execAt] at h; cases h; exact FreshStep.refl _
    | some e =>
      simp only [execAt] at h
      obtain ⟨v, _, h⟩ := bindOk h
      cases h; exact FreshStep.refl _
  | trap k => intro σ σ' o h; cases h
  | alloc x t n =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    split at h
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      refine FreshStep.trans ⟨?_, fun hf y hy => ?_⟩ (writeLoc_fresh hw)
      · show σ.next ≤ σ.next + 1; omega
      · have hy' : σ.next + 1 ≤ y := hy
        have hne : σ.next ≠ y := by omega
        show Heap.get? ((σ.next, v) :: σ.hp) y = none
        simp only [Heap.get?, hne, if_false]
        exact hf y (by omega)
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      have k := writeLoc_fresh hw
      exact ⟨k.1, k.2⟩
  | free x =>
    intro σ σ' o h
    simp only [execAt] at h
    split at h <;> try cases h
    rename_i bk _
    split at h <;> cases h
    exact FreshStep.of_hp rfl fun y hy => heap_free_none σ.hp bk y hy
  | host dst f args =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    split at h
    · cases h; exact FreshStep.refl _
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      have k := writeLoc_fresh hw
      exact ⟨k.1, k.2⟩
    all_goals cases h
  | call dst f args =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨fd, hfd, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨frame, _, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k0 := hc fd (lookupFun_mem hfd) _ _ _ hr
    have k1 : FreshStep σ (σ₁.toMem.toStore σ.loc) := ⟨k0.1, k0.2⟩
    cases dst with
    | none => cases h; exact k1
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
          exact k1.trans (writeLoc_fresh hw)

theorem execStmt_fresh {p : Program} :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome), execStmt p d s σ = .ok (σ', o) →
      FreshStep σ σ' := by
  intro d
  induction d with
  | zero => exact execAt_fresh (fun _ _ _ _ _ h => by cases h)
  | succ d ih => exact execAt_fresh (fun fd _ σ σ' o h => ih fd.body σ σ' o h)

/-- **A call keeps the memory fresh and does not lower the counter.** -/
theorem callAt_fresh {p : Program} {d : Nat} {m m' : Mem} {f : Ident} {args : List Value}
    {v : Option Value} (h : callAt p d m f args = .ok (m', v)) :
    m.next ≤ m'.next ∧ (m.Fresh → m'.Fresh) := by
  simp only [callAt] at h
  obtain ⟨fd, _, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have k := execStmt_fresh _ _ _ _ _ hr
  cases o with
  | normal => cases h; exact ⟨k.1, fun hf => k.2 hf⟩
  | ret w => cases h; exact ⟨k.1, fun hf => k.2 hf⟩

end Amcc.Logic
