import Amcc.View.Field

/-!
# Checking a schema's names

`namesOkB` decides `NamesOk` by comparing name lists; a schema's file proves
`namesOkB view = true` by `decide` and gets `NamesOk` from `namesOk_of`.
-/

namespace Amcc.View

open CSubset Amcc.Gen

/-- A scalar as a key. -/
def natOfV : Value → Nat
  | .u8 x => x.toNat
  | .u32 x => x.toNat
  | .u64 x => x.toNat
  | .bool b => if b then 1 else 0
  | _ => 0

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
  ks.all V.ownOkB &&
  ks.all (fun k => match V.keyF k with | some f => (V.ix k).rn.contains f | none => true) &&
  ts.all (fun t => !V.rootVals.contains (Tpool.freeF (V.pool t)))

theorem namesOk_of (h : V.namesOkB = true) : V.NamesOk := by
  simp only [namesOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h1w⟩, h1o⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hown : ∀ k, V.ownOkB k = true := h8
  refine
    { ixx := fun k k' hne f hf => ?_
      ixxW := fun k k' hne f hf => ?_
      ixxO := fun k k' hne f hf hf' => ?_
      onrn := fun k f hf => h2 k f hf
      wnrn := fun k f hf => h3 k f hf
      vals := fun k f hf => h4 k f hf
      inlI := fun k f hf => h5 k f hf
      inlVRow := fun t g hg n hn => h6 t (g, n) hn hg
      free := fun k t => h7 k t
      root := fun k hk => ?_
      nonroot := fun k t hk => ?_
      nonrootI := fun k t f n hk => ?_
      ownInl := fun k t f n hk => ?_
      inlElem := fun k t f n hk => ?_
      keyIn := fun k f hk => ?_
      freeV := fun t => h10 t }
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
