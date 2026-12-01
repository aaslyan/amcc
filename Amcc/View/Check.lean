import Amcc.View.Field

/-!
# Checking a schema's names

`namesOkB` decides `NamesOk` by comparing name lists; a schema's file proves
`namesOkB view = true` by `decide` and gets `NamesOk` from `namesOk_of`.
-/

namespace Amcc.View

open CSubset Amcc.Gen

namespace VSch

variable {p : Program} (V : VSch p)

/-- An index's owner kind fits its context and the schema's inline arrays. -/
def ownOkB (k : Fin V.ni) : Bool :=
  match V.own k with
  | .root => (V.ixc k).glob == some V.g
  | .rows _ => (V.ixc k).glob == none
  | .inl t f n => (V.ixc k).glob == none && (V.inls t).contains (f, n) && V.elem k != t

/-- **The names check.** -/
def namesOkB : Bool :=
  let ks := List.finRange V.ni
  let ts := List.finRange V.np
  ts.all (fun t => match (V.poolOwn t).parentPool with | some pt => decide (pt.val < t.val) | none => true) &&
  ts.all (fun t => match V.poolOwn t with | .inl pt f n => (V.inls pt).contains (f, n) | _ => true) &&
  ks.all (fun k => ks.all (fun k' => k == k' ||
    ((V.ix k).on ++ (V.ix k).wn).all (fun f => !(V.ix k').rn.contains f))) &&
  ks.all (fun k => ks.all (fun k' => k == k' || (V.ix k).wn.all (fun f => !(V.ix k').on.contains f))) &&
  ks.all (fun k => ks.all (fun k' => k == k' ||
    (V.ix k).on.all (fun f => !(V.ix k').on.contains f || V.ownApart k k'))) &&
  ks.all (fun k => (V.ix k).on.all (fun f => !(V.ix k).rn.contains f)) &&
  ks.all (fun k => (V.ix k).wn.all (fun f => (V.ix k).rn.contains f)) &&
  ks.all (fun k => ((V.ix k).on ++ (V.ix k).wn).all (fun f => !V.valNames.contains f)) &&
  ks.all (fun k => ((V.ix k).on ++ (V.ix k).rn).all (fun f => !V.inlNames.contains f)) &&
  ts.all (fun t => (V.inls t).all (fun a => !(V.rowVals t).contains a.1)) &&
  ks.all (fun k => ts.all (fun t => !(V.ix k).on.contains (Tpool.freeF (V.pool t)))) &&
  ks.all (fun k => ts.all (fun t => !(V.ix k).rn.contains (Tpool.freeF (V.pool t)))) &&
  ts.all (fun t => !V.inlNames.contains (Tpool.freeF (V.pool t))) &&
  ks.all V.ownOkB &&
  ks.all (fun k => match V.keyF k with | some f => (V.ix k).rn.contains f | none => true) &&
  ts.all (fun t => !V.valNames.contains (Tpool.freeF (V.pool t))) &&
  V.tarys.all (fun cw => [Tary.nF cw.1, Tary.mF cw.1, Tary.eF cw.1].all (fun f =>
    !V.inlNames.contains f && !V.valNames.contains f && !V.A.contains f &&
    ks.all (fun k => !(V.ix k).on.contains f && !(V.ix k).wn.contains f && !(V.ix k).rn.contains f) &&
    ts.all (fun t => Tpool.freeF (V.pool t) != f))) &&
  V.tarys.all (fun cw => V.tarys.all (fun cw' => cw.1 == cw'.1 ||
    [Tary.nF cw.1, Tary.mF cw.1, Tary.eF cw.1].all (fun f => ![Tary.nF cw'.1, Tary.mF cw'.1, Tary.eF cw'.1].contains f))) &&
  V.tarys.all (fun cw => match cw.2 with | .inl t a n => (V.inls t).contains (a, n) | _ => true) &&
  V.tarys.all (fun cw => (Tpool.Zw V.structs cw.1.elem).any (fun z => match z.1.getLast? with
    | some (.fld g) => !V.A.contains g
    | _ => false))

theorem namesOk_of (h : V.namesOkB = true) : V.NamesOk := by
  simp only [namesOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hord, hpinl⟩, h1⟩, h1w⟩, h1o⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h7r⟩, h7i⟩, h8⟩, h9⟩, h10⟩, h11⟩, hdist⟩, h12⟩, h13⟩ := h
  have hown : ∀ k, V.ownOkB k = true := h8
  refine
    { poolOrd := fun t pt hpt => by have := hord t; rw [hpt] at this; simpa using this
      poolOwnInl := fun t pt f n ht => by have := hpinl t; rw [ht] at this; simpa using this
      ixx := fun k k' hne f hf => ?_
      ixxW := fun k k' hne f hf => ?_
      ixxO := fun k k' hne f hf hf' => ?_
      onrn := fun k f hf => h2 k f hf
      wnrn := fun k f hf => h3 k f hf
      vals := fun k f hf => h4 k f hf
      inlI := fun k f hf => h5 k f hf
      inlVRow := fun t g hg n hn => h6 t (g, n) hn hg
      free := fun k t => h7 k t
      freeR := fun k t => h7r k t
      freeInl := fun t => h7i t
      root := fun k hk => ?_
      nonroot := fun k t hk => ?_
      nonrootI := fun k t f n hk => ?_
      ownInl := fun k t f n hk => ?_
      inlElem := fun k t f n hk => ?_
      keyIn := fun k f hk => ?_
      freeV := fun t => h10 t
      tnames := fun c w hcw f hf => by
        have := h11 (c, w) hcw f (by rcases hf with rfl | rfl | rfl <;> simp)
        exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, fun k => ⟨(this.1.2 k).1.1, (this.1.2 k).1.2⟩, fun t e => by
          have h := this.2 t; rw [e] at h; simp at h⟩
      tnamesR := fun c w hcw f hf k => by
        have := h11 (c, w) hcw f (by rcases hf with rfl | rfl | rfl <;> simp)
        exact (this.1.2 k).2
      tdist := fun c w c' w' hcw hcw' hne f hf => by
        rcases hdist (c, w) hcw (c', w') hcw' with e | h
        · exact absurd (by simpa using e) hne
        · have := h f (by rcases hf with rfl | rfl | rfl <;> simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
          exact ⟨this.1, this.2.1, this.2.2⟩
      tOwnInl := fun c t a n hcw => by have := h12 _ hcw; simpa using this
      tleaf := fun c w hcw => by
        obtain ⟨z, hz, hl⟩ := List.any_eq_true.mp (h13 _ hcw)
        cases e : z.1.getLast? with
        | none => rw [e] at hl; cases hl
        | some st =>
          rw [e] at hl
          cases st with
          | idx _ => cases hl
          | fld g =>
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp e
            exact ⟨z, hz, ys, g, hys, by simpa using hl⟩ }
  · rcases h1 k k' with e | h
    · exact absurd e hne
    · exact h f hf
  · rcases h1w k k' with e | h
    · exact absurd e hne
    · exact h f hf
  · rcases h1o k k' with e | h
    · exact absurd e hne
    · exact (h f hf).resolve_left (fun h' => h' hf')
  · have := hown k; simp only [ownOkB, hk, beq_iff_eq] at this; exact this
  · have := hown k; simp only [ownOkB, hk, beq_iff_eq] at this; exact this
  · have := hown k
    simp only [ownOkB, hk, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
  · have := hown k
    simp only [ownOkB, hk, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact this.1.2
  · have := hown k
    simp only [ownOkB, hk, Bool.and_eq_true, bne_iff_ne, ne_eq] at this; exact this.2
  · have := h9 k; simp only [hk, decide_eq_true_eq] at this; exact this

/-- No index reads or writes `g`, decided. -/
def fieldFreeB (g : Ident) : Bool :=
  (List.finRange V.ni).all (fun k => !(V.ix k).on.contains g && !(V.ix k).rn.contains g)

theorem fieldFree_of {g : Ident} (h : V.fieldFreeB g = true) : V.FieldFree g := by
  simp only [fieldFreeB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h

end VSch

end Amcc.View
