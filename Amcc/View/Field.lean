import Amcc.View.Ins

/-!
# Field access on the database

`field_read`: a value field of a live object reads as the database says.
`field_write`: writing a value field that no index reads (not an owner name,
not a row name, so not a key) keeps `Abs`, with that one value changed.
Writing an index's key needs the row out of the index first, which is the
honest rule; the keyed indexes give their own write rule for a row outside
them (later).
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

/-- `s` with the value field `g` of `y` set to `v`. -/
def State.setVal {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) : State np ni :=
  { s with val := fun y' g' => if y' = y ∧ g' = g then v else s.val y' g' }

@[simp] theorem State.setVal_live {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).live = s.live := rfl
@[simp] theorem State.setVal_ix {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).ix = s.ix := rfl
@[simp] theorem State.setVal_self {np ni : Nat} (s : State np ni) (y : Obj) (g : Ident) (v : Value) :
    (s.setVal y g v).val y g = v := by simp [State.setVal]

namespace VSch

variable {p : Program} (V : VSch p)

/-- No index reads or writes the name `g`. -/
def FieldFree (g : Ident) : Prop := ∀ k, g ∉ (V.ix k).on ∧ g ∉ (V.ix k).rn

theorem key_setVal (hN : V.NamesOk) {g : Ident} (hg : V.FieldFree g) (s : State V.np V.ni) (y : Obj)
    (v : Value) (k : Fin V.ni) : V.key (s.setVal y g v) k = V.key s k := by
  funext q
  unfold key
  cases hk : V.keyF k with
  | none => rfl
  | some f =>
    have hfg : f ≠ g := fun e => (hg k).2 (e ▸ hN.keyIn k f hk)
    simp [State.setVal, hfg]

end VSch

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → List Nat}

/-- **Reading a value field.** -/
theorem field_read (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g) :
    rdP m y.path g = some (s.val y g) := hA.val y g hy

/-- **Writing a value field no index reads.** -/
theorem field_write (hN : V.NamesOk) (hA : V.AbsF m s F) {y : Obj} {g : Ident} (hy : V.ValAt s y g)
    (hg : V.FieldFree g) (v : Value) : V.AbsF (wrP m y.path g v) (s.setVal y g v) F := by
  have hrd : (readMem m (fldPath y.path g)).isSome := by
    have := hA.val y g hy; simp only [rdP] at this; rw [this]; rfl
  have hw : Wr V.A m (wrP m y.path g v) (fun x f => x = y ∧ f = g) (fun _ => False) :=
    Wr.wrP hA.fresh y g v
  have hpw : PWrites (fun w => w = fldPath y.path g) m (wrP m y.path g v) :=
    ⟨by rw [wrP_next]; exact Nat.le_refl _, fun r hr _ => readMem_wrP_of (hr _ rfl)⟩
  have hwN : ∀ x f, (x = y ∧ f = g) → V.NotInl s x f := fun _ _ ⟨e1, e2⟩ => by
    subst e1; subst e2; exact V.notInl_val hN hA.nodup hy
  have hwI : ∀ x f, (x = y ∧ f = g) → V.InlOk s x := fun _ _ ⟨e, _⟩ => e ▸ V.valAt_inlOk hy
  have hkey := V.key_setVal hN hg s y v
  have hreps : ∀ k o, V.Owner s k o → NoClash (fun x f => x = y ∧ f = g) (V.repRS s k o) := by
    intro k o ho
    refine V.noclash_of hwN hwI ?_ ?_ ?_
    · rintro y' g' (⟨-, hg'⟩ | ⟨r, -, -, hg'⟩)
      · exact V.notInl_of_name (hN.inlI k g' (Or.inl hg'))
      · exact V.notInl_of_name (hN.inlI k g' (Or.inr hg'))
    · rintro y' g' (⟨rfl, -⟩ | ⟨r, -, rfl, -⟩)
      · exact V.owner_inlOk hN ho
      · exact V.inlOk_row r
    · rintro x f ⟨-, rfl⟩ (⟨-, hf⟩ | ⟨r, -, -, hf⟩)
      · exact (hg k).1 hf
      · exact (hg k).2 hf
  refine
    { fresh := hw.fresh'
      pool := fun t => pool_keep hw (hA.pool t) (fun x f ⟨ex, ef⟩ => ?_)
      nodup := hA.nodup
      freeN := hA.freeN
      clear := V.clear_keep hA.clear hpw (fun w hwW t ht b hb z hz hov => ?_)
      val := fun y' g' hy' => ?_
      rep := fun k o ho => ?_
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b hb hno => ?_
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · subst ex; subst ef
    refine ⟨fun e hf => ?_, fun i e => ?_, fun b hbF e => ?_⟩
    · subst e; exact hN.freeV t (hf ▸ hy.2)
    · subst e; exact hy
    · match x, hy with
      | .row a, ⟨t', ha, _⟩ =>
        have : a = b := by simpa [Obj.path] using e
        subst this; exact V.live_not_free hA.nodup ha hbF
      | .glob _, _ => simp [Obj.path] at e
      | .inl (.blk a) _ _, ⟨t', ha, _⟩ =>
        have : a = b := by simpa [Obj.path] using e
        subst this; exact V.live_not_free hA.nodup ha hbF
  · subst hwW
    rw [← V.leaf_eq hA.nodup hb (V.flat_leaf ht z hz) (V.notInl_val hN hA.nodup hy) (V.valAt_inlOk hy) hov]
    have := rdP_wrP_self (m := m) (q := y.path) (f := g) (by simpa [rdP] using hrd) v
    simp only [rdP] at this; rw [this]; rfl
  · by_cases e : y' = y ∧ g' = g
    · obtain ⟨rfl, rfl⟩ := e
      simp only [State.setVal_self]
      exact rdP_wrP_self (by simpa [rdP] using hrd) v
    · have hag := hw.agree (RS := fun y'' g'' => y'' = y' ∧ g'' = g')
        (V.noclash_of hwN hwI (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.notInl_val hN hA.nodup hy')
          (fun _ _ ⟨e', _⟩ => e' ▸ V.valAt_inlOk hy')
          (fun x f ⟨e1, e2⟩ ⟨e3, e4⟩ => e ⟨e3 ▸ e1, e4 ▸ e2⟩))
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; have := hA.val _ _ hy'; simp only [rdP] at this; rw [this]; rfl)
        (fun _ _ ⟨e1, e2⟩ => by subst e1; subst e2; exact V.valAt_afree hy' _)
      rw [hag y' g' ⟨rfl, rfl⟩, hA.val y' g' hy']
      simp [State.setVal, e]
  · have h := rep_keep hA ho hw (hreps k o ho)
      (fun x f ⟨ex, _⟩ => Or.inl ⟨g, ex ▸ hrd, ex ▸ V.valAt_afree hy _⟩) (fun _ h => h.elim)
    show ((V.ix k).S (V.key (s.setVal y g v) k)).Rep _ _ ((V.ix k).tv (V.key (s.setVal y g v) k) _)
    rw [hkey]; exact h
  · rw [hkey]
    refine ready_keep hw (hA.ready k b hb hno) (V.noclash_of hwN hwI
      (fun _ g' ⟨_, hg'⟩ => V.notInl_of_name (hN.inlI k g' (Or.inr hg'))) (fun _ _ ⟨e, _⟩ => e ▸ V.inlOk_row b) ?_)
    rintro x f ⟨-, rfl⟩ ⟨-, hf⟩
    exact (hg k).2 hf
  · have k1 := aux_keep (hA.rep k o ho) ho hw ((hreps k o ho).mono (fun _ _ h => Or.inl h)) w
    have k2 := aux_keep (hA.rep k' o' ho') ho' hw ((hreps k' o' ho').mono (fun _ _ h => Or.inl h)) w
    exact hA.apart k o k' o' ho ho' hne w (k1.mp a1) (k2.mp a2)

end Amcc.View
