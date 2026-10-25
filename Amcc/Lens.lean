import Amcc.Logic.Basic

/-!
# Footprints at field granularity, and the generic frame rule

An intrusive container keeps its links in fields of rows it does not own: one
order row sits in a queue, the order index and the stop list at once, each
container writing its own fields of it. Block-level footprints
(`Amcc/Logic/Footprint.lean`) cannot separate those containers; this module
does, at the granularity of a (block, field) pair.

* `Fp`: a footprint, the (block, field) pairs a container touches (`fld`)
  and the blocks it owns whole (`blk`: an index's table, a vector).
* `Writes W m m'`: from `m` to `m'`, only `W` changed. A block below the old
  counter that `W` does not own whole keeps its shape and every field
  outside `W`; blocks at or above the counter are new.
* `Reads R P`: the property `P` of a memory depends only on the fields and
  blocks of `R`.
* **`frame_disjoint`**: an operation that writes only `W` keeps every
  property that reads only `R`, when `W` and `R` share no (block, field)
  pair and no block. Two containers commute when their fields differ (a
  queue and the stop list, on the same rows), and two instances of one
  container commute when their blocks differ (the queues of two levels,
  through the same fields).

`Writes` composes (`Writes.trans`) and is what every container operation's
specification states of its C; `Reads` is what every container's
representation predicate states of itself.
-/

namespace Amcc.Lens

open CSubset Amcc.Logic

/-! ## Agreement outside some fields -/

/-- Two field lists agree outside `F`: the same fields in the same order,
equal values outside `F`. -/
def FAgree (F : Ident → Prop) : Env → Env → Prop
  | [], [] => True
  | (k, v) :: fs, (k', w) :: gs => k = k' ∧ (¬ F k → v = w) ∧ FAgree F fs gs
  | _, _ => False

/-- Two values agree outside the fields `F`: two structs whose field lists
agree outside `F`; any other value agrees only with itself. -/
def VAgree (F : Ident → Prop) : Value → Value → Prop
  | .strct fs, .strct gs => FAgree F fs gs
  | .strct _, _ => False
  | v, w => v = w

/-- The same for a block that may be missing. -/
def OAgree (F : Ident → Prop) : Option Value → Option Value → Prop
  | some v, some w => VAgree F v w
  | none, none => True
  | _, _ => False

theorem FAgree.refl (F : Ident → Prop) : ∀ fs : Env, FAgree F fs fs
  | [] => trivial
  | (_, _) :: fs => ⟨rfl, fun _ => rfl, FAgree.refl F fs⟩

theorem FAgree.trans {F : Ident → Prop} : ∀ {a b c : Env}, FAgree F a b → FAgree F b c → FAgree F a c
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨k1, v1, t1⟩, ⟨k2, v2, t2⟩ =>
    ⟨k1.trans k2, fun hf => (v1 hf).trans (v2 (k1 ▸ hf)), FAgree.trans t1 t2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim

theorem FAgree.mono {F G : Ident → Prop} (hFG : ∀ f, F f → G f) :
    ∀ {a b : Env}, FAgree F a b → FAgree G a b
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨k, v, t⟩ => ⟨k, fun hg => v fun hf => hg (hFG _ hf), FAgree.mono hFG t⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FAgree.get? {F : Ident → Prop} {f : Ident} (hf : ¬ F f) :
    ∀ {a b : Env}, FAgree F a b → Env.get? a f = Env.get? b f
  | [], [], _ => rfl
  | (k, _) :: _, (k', _) :: _, ⟨hk, hv, t⟩ => by
    subst hk
    simp only [Env.get?]
    by_cases e : k = f
    · subst e; rw [if_pos rfl, if_pos rfl, hv hf]
    · rw [if_neg e, if_neg e]; exact FAgree.get? hf t
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FAgree.eq {F : Ident → Prop} (hF : ∀ f, ¬ F f) : ∀ {a b : Env}, FAgree F a b → a = b
  | [], [], _ => rfl
  | (k, _) :: _, (_, _) :: _, ⟨hk, hv, t⟩ => by rw [hk, hv (hF k), FAgree.eq hF t]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fagree_set (f : Ident) (w : Value) : ∀ fs : Env, FAgree (· = f) fs (Env.set fs f w)
  | [] => trivial
  | (k, u) :: fs => by
    simp only [Env.set]
    by_cases e : k = f
    · rw [if_pos e]; exact ⟨rfl, fun hn => absurd e hn, FAgree.refl _ fs⟩
    · rw [if_neg e]; exact ⟨rfl, fun _ => rfl, fagree_set f w fs⟩

theorem VAgree.refl (F : Ident → Prop) (v : Value) : VAgree F v v := by
  cases v <;> simp only [VAgree] <;> exact FAgree.refl F _

theorem VAgree.trans {F : Ident → Prop} {u v w : Value} (h₁ : VAgree F u v) (h₂ : VAgree F v w) :
    VAgree F u w := by
  cases u
  case strct fs =>
    cases v
    case strct gs =>
      cases w
      case strct hs => exact FAgree.trans h₁ h₂
      all_goals exact (h₂ : False).elim
    all_goals exact (h₁ : False).elim
  all_goals (cases h₁; exact h₂)

theorem VAgree.mono {F G : Ident → Prop} (hFG : ∀ f, F f → G f) {v w : Value} (h : VAgree F v w) :
    VAgree G v w := by
  cases v <;> cases w <;> simp only [VAgree] at h ⊢ <;> first | exact h | exact FAgree.mono hFG h

/-- A field outside `F` reads the same. -/
theorem VAgree.getF {F : Ident → Prop} {f : Ident} (hf : ¬ F f) {v w : Value} (h : VAgree F v w) :
    Logic.getF v f = Logic.getF w f := by
  cases v <;> cases w <;> simp only [VAgree, reduceCtorEq] at h <;> (try subst h) <;>
    first | rfl | exact FAgree.get? hf h

/-- Agreement outside no field is equality. -/
theorem VAgree.eq {F : Ident → Prop} (hF : ∀ f, ¬ F f) {v w : Value} (h : VAgree F v w) : v = w := by
  cases v
  case strct fs =>
    cases w
    case strct gs => rw [FAgree.eq hF h]
    all_goals exact (h : False).elim
  all_goals exact h

theorem OAgree.refl (F : Ident → Prop) : ∀ o : Option Value, OAgree F o o
  | some v => VAgree.refl F v
  | none => trivial

theorem OAgree.trans {F : Ident → Prop} : ∀ {a b c : Option Value}, OAgree F a b → OAgree F b c → OAgree F a c
  | some _, some _, some _, h₁, h₂ => VAgree.trans h₁ h₂
  | none, none, none, _, _ => trivial
  | some _, none, _, h, _ | none, some _, _, h, _ => h.elim
  | some _, some _, none, _, h | none, none, some _, _, h => h.elim

theorem OAgree.mono {F G : Ident → Prop} (hFG : ∀ f, F f → G f) :
    ∀ {a b : Option Value}, OAgree F a b → OAgree G a b
  | some _, some _, h => VAgree.mono hFG h
  | none, none, _ => trivial
  | some _, none, h | none, some _, h => h.elim

theorem OAgree.eq {F : Ident → Prop} (hF : ∀ f, ¬ F f) : ∀ {a b : Option Value}, OAgree F a b → a = b
  | some _, some _, h => by rw [VAgree.eq hF h]
  | none, none, _ => rfl
  | some _, none, h | none, some _, h => h.elim

/-- A field outside `F` of a block that agrees outside `F` reads the same. -/
theorem OAgree.rd {F : Ident → Prop} {f : Ident} (hf : ¬ F f) :
    ∀ {a b : Option Value}, OAgree F a b → a.bind (Logic.getF · f) = b.bind (Logic.getF · f)
  | some _, some _, h => VAgree.getF hf h
  | none, none, _ => rfl
  | some _, none, h | none, some _, h => h.elim

/-- Setting field `f` of a value: it agrees with the old one outside `f`. -/
theorem vagree_setF (v : Value) (f : Ident) (w : Value) : VAgree (· = f) v (setF v f w) := by
  cases v with
  | strct fs => exact fagree_set f w fs
  | _ => exact VAgree.refl _ _

/-! ## Reading after a field write -/

/-- A field write is seen at its own (block, field) when the field was
there, and nowhere else. -/
theorem rdB_wrB (m : Mem) (b : Nat) (f : Ident) (w : Value) (q : Nat) (g : Ident) :
    rdB (wrB m b f w) q g =
      if q = b ∧ g = f ∧ (rdB m b f).isSome then some w else rdB m q g := by
  by_cases hg : g = f
  · subst hg
    by_cases hq : q = b
    · subst hq
      cases h : rdB m q g with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, and_false, if_false]
        unfold rdB at h
        unfold rdB wrB
        rw [Heap.get?_set_self]
        cases hb : m.hp.get? q with
        | none => rfl
        | some v =>
          rw [hb] at h
          simp only [Option.map_some, Option.getD_some, Option.bind_some] at h ⊢
          cases v with
          | strct fs =>
            simp only [getF, setF, Value.getStep] at h ⊢
            rw [Env.get?_set_self, h]; rfl
          | _ => exact h
      | some w0 => simp only [Option.isSome_some, and_self, if_true]; exact rdB_wrB_self h w
    · simp only [hq, false_and, if_false]; exact rdB_wrB_ne_blk m hq _ _ w
  · simp only [hg, false_and, and_false, if_false]; exact rdB_wrB_ne_fld m b q hg w

/-! ## Footprints -/

/-- A footprint: the (block, field) pairs a container touches, and the
blocks it owns whole. -/
structure Fp where
  fld : Nat → Ident → Prop
  blk : Nat → Prop

namespace Fp

/-- Nothing. -/
def empty : Fp := ⟨fun _ _ => False, fun _ => False⟩

/-- The fields `F` of the blocks `S`. -/
def fields (S : Nat → Prop) (F : Ident → Prop) : Fp := ⟨fun b f => S b ∧ F f, fun _ => False⟩

/-- Both. -/
def union (A B : Fp) : Fp := ⟨fun b f => A.fld b f ∨ B.fld b f, fun b => A.blk b ∨ B.blk b⟩

/-- `A` is inside `B`. -/
def Le (A B : Fp) : Prop := (∀ b f, A.fld b f → B.fld b f) ∧ (∀ b, A.blk b → B.blk b)

/-- `A` and `B` share no (block, field) pair and no block, and neither's
whole blocks carry a field of the other. -/
def Disjoint (A B : Fp) : Prop :=
  (∀ b f, A.fld b f → B.fld b f → False) ∧ (∀ b, A.blk b → B.blk b → False) ∧
  (∀ b f, A.blk b → B.fld b f → False) ∧ (∀ b f, B.blk b → A.fld b f → False)

theorem Disjoint.symm {A B : Fp} (h : A.Disjoint B) : B.Disjoint A :=
  ⟨fun b f h₁ h₂ => h.1 b f h₂ h₁, fun b h₁ h₂ => h.2.1 b h₂ h₁, h.2.2.2, h.2.2.1⟩

end Fp

/-- **From `m` to `m'`, only `W` changed.** The counter does not go down, the
globals are kept, and every block below the old counter that `W` does not
own whole keeps its shape and every field outside `W`. -/
def Writes (W : Fp) (m m' : Mem) : Prop :=
  m.next ≤ m'.next ∧ m'.glb = m.glb ∧
    ∀ b, b < m.next → ¬ W.blk b → OAgree (W.fld b) (m.hp.get? b) (m'.hp.get? b)

theorem Writes.refl (W : Fp) (m : Mem) : Writes W m m :=
  ⟨Nat.le_refl _, rfl, fun b _ _ => OAgree.refl _ _⟩

theorem Writes.trans {W : Fp} {m₁ m₂ m₃ : Mem} (h₁ : Writes W m₁ m₂) (h₂ : Writes W m₂ m₃) :
    Writes W m₁ m₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, fun b hb hw =>
    (h₁.2.2 b hb hw).trans (h₂.2.2 b (Nat.lt_of_lt_of_le hb h₁.1) hw)⟩

theorem Writes.mono {W W' : Fp} (hle : W.Le W') {m m' : Mem} (h : Writes W m m') : Writes W' m m' := by
  refine ⟨h.1, h.2.1, fun b hb hw => ?_⟩
  by_cases hb' : W.blk b
  · exact absurd (hle.2 b hb') hw
  · exact (h.2.2 b hb hb').mono (hle.1 b)

/-- **A field write** writes that one (block, field) pair. -/
theorem writes_wrB (m : Mem) (b : Nat) (f : Ident) (w : Value) :
    Writes ⟨fun b' f' => b' = b ∧ f' = f, fun _ => False⟩ m (wrB m b f w) := by
  refine ⟨Nat.le_refl _, rfl, fun c _ _ => ?_⟩
  show OAgree _ (m.hp.get? c) ((m.hp.set b (setF ((m.hp.get? b).getD .null) f w)).get? c)
  by_cases e : c = b
  · subst e
    rw [Heap.get?_set_self]
    cases hc : m.hp.get? c with
    | none => trivial
    | some v =>
      exact (vagree_setF v f w).mono fun f' hf' => ⟨rfl, hf'⟩
  · rw [Heap.get?_set_ne _ e]; exact OAgree.refl _ _

/-- A field write inside a footprint writes only the footprint. -/
theorem Writes.wrB {W : Fp} {m m' : Mem} (h : Writes W m m') {b : Nat} {f : Ident} (hbf : W.fld b f)
    (w : Value) : Writes W m (Logic.wrB m' b f w) :=
  h.trans <| (writes_wrB m' b f w).mono (W := ⟨fun b' f' => b' = b ∧ f' = f, fun _ => False⟩)
    ⟨fun b' f' h => h.1 ▸ h.2 ▸ hbf, fun _ h => h.elim⟩

/-- A step that keeps the heap value of every block below the first
memory's counter and outside `W`'s whole blocks (a write to an owned block,
a new block, a freed owned block) writes nothing more. -/
theorem Writes.step {W : Fp} {m m' m'' : Mem} (h : Writes W m m') (hn : m'.next ≤ m''.next)
    (hg : m''.glb = m'.glb) (hb : ∀ b, b < m.next → ¬ W.blk b → m''.hp.get? b = m'.hp.get? b) :
    Writes W m m'' :=
  ⟨Nat.le_trans h.1 hn, hg.trans h.2.1, fun b hb' hw => by rw [hb b hb' hw]; exact h.2.2 b hb' hw⟩

/-- **Two operations in sequence**: the second's footprint counts only on
the blocks below the first memory's counter (a block the first one made is
new to the caller). -/
theorem Writes.seq {A B C : Fp} {m₁ m₂ m₃ : Mem} (h₁ : Writes A m₁ m₂) (h₂ : Writes B m₂ m₃)
    (hA : A.Le C) (hBf : ∀ b f, b < m₁.next → B.fld b f → C.fld b f)
    (hBb : ∀ b, b < m₁.next → B.blk b → C.blk b) : Writes C m₁ m₃ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, fun b hb hc => ?_⟩
  have hab : ¬ A.blk b := fun h => hc (hA.2 b h)
  have hbb : ¬ B.blk b := fun h => hc (hBb b hb h)
  exact ((h₁.2.2 b hb hab).mono (hA.1 b)).trans
    ((h₂.2.2 b (Nat.lt_of_lt_of_le hb h₁.1) hbb).mono (fun f => hBf b f hb))

/-- **`P` depends only on `R`**: two memories that agree on `R`'s fields and
blocks have it alike. -/
def Reads (R : Fp) (P : Mem → Prop) : Prop :=
  ∀ m m' : Mem, (∀ b f, R.fld b f → rdB m' b f = rdB m b f) →
    (∀ b, R.blk b → m'.hp.get? b = m.hp.get? b) → P m → P m'

/-- **The generic frame rule.** An operation that writes only `W`, from a
memory where `R`'s blocks are below the counter, keeps every property that
reads only `R`, when the two footprints are disjoint. -/
theorem frame_disjoint {W R : Fp} {P : Mem → Prop} {m m' : Mem} (hw : Writes W m m')
    (hr : Reads R P) (hd : W.Disjoint R)
    (hlt : ∀ b f, R.fld b f → b < m.next) (hlt' : ∀ b, R.blk b → b < m.next) (hP : P m) : P m' := by
  refine hr m m' (fun b f hbf => ?_) (fun b hb => ?_) hP
  · have hwb : ¬ W.blk b := fun h => hd.2.2.1 b f h hbf
    have hag := hw.2.2 b (hlt b f hbf) hwb
    exact (OAgree.rd (fun h => hd.1 b f h hbf) hag).symm
  · have hwb : ¬ W.blk b := fun h => hd.2.1 b h hb
    have hag := hw.2.2 b (hlt' b hb) hwb
    exact (OAgree.eq (fun f h => hd.2.2.2 b f hb h) hag).symm

/-! ## Composition by field names

`Fp.Disjoint` asks that a reader read no field of a block the writer owns
whole, and the writer write no field of a block the reader owns whole. An
index owns its table block whole while an ordered list's tree functions may
write their link fields on any block; the two never meet because a table
has no fields. `frame_fields` asks for exactly that: the writer's whole
blocks have no fields before or after (`Owns`), the reader's whole blocks
are not records, and otherwise only the (block, field) pairs must differ —
for containers on distinct field names, always. -/

/-- The writer's whole blocks have no fields, before and after: arrays, or
freed. -/
def Owns (W : Fp) (m m' : Mem) : Prop :=
  ∀ b, W.blk b → ∀ f, rdB m b f = none ∧ rdB m' b f = none

/-- A block that is not a record agrees only with itself. -/
theorem OAgree.eq_of_rec {F : Ident → Prop} {a c : Option Value}
    (ha : ∀ fs, a ≠ some (.strct fs)) (h : OAgree F a c) : a = c := by
  match a, c, h with
  | none, none, _ => rfl
  | some v, some w, h =>
    cases v with
    | strct fs => exact absurd rfl (ha fs)
    | _ => cases h; rfl

/-- **The frame rule by field names.** An operation that writes `W`, owning
only field-less blocks, keeps every property that reads `R`, when no
(block, field) pair is in both, and each of `R`'s whole blocks is not owned
by `W` and either carries no field of `W` or is not a record. -/
theorem frame_fields {W R : Fp} {P : Mem → Prop} {m m' : Mem} (hw : Writes W m m') (ho : Owns W m m')
    (hr : Reads R P) (hff : ∀ b f, W.fld b f → R.fld b f → False)
    (hbb : ∀ b, R.blk b → ¬ W.blk b ∧ ((∀ f, ¬ W.fld b f) ∨ ∀ fs, m.hp.get? b ≠ some (.strct fs)))
    (hlt : ∀ b f, R.fld b f → b < m.next) (hlt' : ∀ b, R.blk b → b < m.next) (hP : P m) : P m' := by
  refine hr m m' (fun b f hbf => ?_) (fun b hb => ?_) hP
  · by_cases hwb : W.blk b
    · rw [(ho b hwb f).1, (ho b hwb f).2]
    · exact (OAgree.rd (fun h => hff b f h hbf) (hw.2.2 b (hlt b f hbf) hwb)).symm
  · have hag := hw.2.2 b (hlt' b hb) (hbb b hb).1
    rcases (hbb b hb).2 with h | h
    · exact (OAgree.eq h hag).symm
    · exact (OAgree.eq_of_rec h hag).symm

theorem Owns.none_blk {F : Nat → Ident → Prop} {m m' : Mem} : Owns ⟨F, fun _ => False⟩ m m' :=
  fun _ h => h.elim

end Amcc.Lens
