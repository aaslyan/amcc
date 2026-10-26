/-!
# Bounded loops, as a model

A C loop `for (i = 0; i < n; ++i) { body }` whose body may `return` is, in a
functional model, `loopN body fin n`: at most `n` iterations of `body`, each
leaving with a result (`Ctl.ret`) or going on with a state (`Ctl.next`), then
`fin`; `none` is a trap. The three loop rules prove such a loop total and
correct: an invariant (`loopN_inv`), a measure (`loopN_measure`), a bound
carried by the invariant (`loopN_bound`).

Moved from `Containers/OrdList/Tree.lean`, where the tree's walks used them;
the generated `Rbtree` and the hash index use them too.
-/

namespace Amcc.Exec

/-- What one iteration does: leave with a result, or go on with a state. -/
inductive Ctl (σ ρ : Type) where
  | ret : ρ → Ctl σ ρ
  | next : σ → Ctl σ ρ

/-- At most `n` iterations of `body`, then `fin`. -/
def loopN {σ ρ : Type} (body : σ → Option (Ctl σ ρ)) (fin : σ → Option ρ) : Nat → σ → Option ρ
  | 0, s => fin s
  | n + 1, s =>
    match body s with
    | none => none
    | some (.ret r) => some r
    | some (.next s') => loopN body fin n s'

/-- The loop rule: an invariant every iteration keeps (or leaves with the
postcondition), and `fin` establishes the postcondition. -/
theorem loopN_inv {σ ρ : Type} (body : σ → Option (Ctl σ ρ)) (fin : σ → Option ρ)
    (Inv : σ → Prop) (Post : ρ → Prop)
    (hb : ∀ s, Inv s → (∃ r, body s = some (.ret r) ∧ Post r) ∨
      (∃ s', body s = some (.next s') ∧ Inv s'))
    (hf : ∀ s, Inv s → ∃ r, fin s = some r ∧ Post r) :
    ∀ n s, Inv s → ∃ r, loopN body fin n s = some r ∧ Post r := by
  intro n
  induction n with
  | zero => intro s hs; exact hf s hs
  | succ n ih =>
    intro s hs
    rcases hb s hs with ⟨r, h, hr⟩ | ⟨s', h, hs'⟩
    · exact ⟨r, by simp [loopN, h], hr⟩
    · obtain ⟨r, h', hr⟩ := ih s' hs'
      exact ⟨r, by simp [loopN, h, h'], hr⟩

/-- The loop rule with a measure: when every continuing iteration decreases
`μ` and the fuel exceeds `μ`, the loop leaves by `return`. -/
theorem loopN_measure {σ ρ : Type} (body : σ → Option (Ctl σ ρ)) (fin : σ → Option ρ)
    (Inv : σ → Prop) (Post : ρ → Prop) (μ : σ → Nat)
    (hb : ∀ s, Inv s → (∃ r, body s = some (.ret r) ∧ Post r) ∨
      (∃ s', body s = some (.next s') ∧ Inv s' ∧ μ s' < μ s)) :
    ∀ n s, Inv s → μ s < n → ∃ r, loopN body fin n s = some r ∧ Post r := by
  intro n
  induction n with
  | zero => intro s _ h; omega
  | succ n ih =>
    intro s hs hn
    rcases hb s hs with ⟨r, h, hr⟩ | ⟨s', h, hs', hμ⟩
    · exact ⟨r, by simp [loopN, h], hr⟩
    · obtain ⟨r, h', hr⟩ := ih s' hs' (by omega)
      exact ⟨r, by simp [loopN, h, h'], hr⟩

/-- The loop rule with a decreasing bound carried by the invariant. -/
theorem loopN_bound {σ ρ : Type} (body : σ → Option (Ctl σ ρ)) (fin : σ → Option ρ)
    (Inv : Nat → σ → Prop) (Post : ρ → Prop)
    (hb : ∀ m s, Inv m s → (∃ r, body s = some (.ret r) ∧ Post r) ∨
      (∃ s' m', body s = some (.next s') ∧ m' < m ∧ Inv m' s')) :
    ∀ n m s, Inv m s → m < n → ∃ r, loopN body fin n s = some r ∧ Post r := by
  intro n
  induction n with
  | zero => intro m s _ h; omega
  | succ n ih =>
    intro m s hs hn
    rcases hb m s hs with ⟨r, h, hr⟩ | ⟨s', m', h, hm, hs'⟩
    · exact ⟨r, by simp [loopN, h], hr⟩
    · obtain ⟨r, h', hr⟩ := ih m' s' hs' (by omega)
      exact ⟨r, by simp [loopN, h, h'], hr⟩

end Amcc.Exec
