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

/-- Prefix-closure check for a list of non-empty embedded struct chains. -/
def subPrefListB (ls : List (List Ident)) : Bool :=
  ls.all fun p =>
    !p.isEmpty && (List.range p.length).all fun i => ls.contains (p.take (i + 1))

private def nodupIdB : List Ident → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupIdB xs

private theorem nodupIdB_sound : ∀ {xs : List Ident}, nodupIdB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupIdB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupIdB_sound h.2⟩

private theorem take_eq_of_isPrefixOf {α : Type} [DecidableEq α] :
    ∀ {q p : List α}, q.isPrefixOf p = true → q = p.take q.length ∧ q.length ≤ p.length
  | [], _, _ => ⟨rfl, Nat.zero_le _⟩
  | _ :: _, [], h => by cases h
  | a :: q, b :: p, h => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨he, hle⟩ := take_eq_of_isPrefixOf h2
    exact ⟨by simp only [List.length_cons, List.take_succ_cons]; exact congrArg (a :: ·) he,
      Nat.succ_le_succ hle⟩

private theorem subPrefListB_sound {ls : List (List Ident)} (h : subPrefListB ls = true) :
    ∀ p ∈ ls, p ≠ [] ∧ ∀ q, q ≠ [] → q.isPrefixOf p = true → q ∈ ls := by
  simp only [subPrefListB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at h
  intro p hp
  obtain ⟨hne, hall⟩ := h p hp
  refine ⟨hne, fun q hqne hpre => ?_⟩
  obtain ⟨heq, hle⟩ := take_eq_of_isPrefixOf hpre
  have hpos : 0 < q.length := List.length_pos_iff.mpr hqne
  have hm := hall (q.length - 1) (by omega)
  rwa [show q.length - 1 + 1 = q.length by omega, ← heq] at hm

/-- Decidable check for `V.OwnDeclared w`. -/
def ownDeclB : Own V.np → Bool
  | .root         => true
  | .rootInl f n  => V.rootInls.contains (f, n)
  | .rootSub f fs => V.rootSubs.contains (f :: fs)
  | .rows _       => true
  | .inl t f n    => (V.inls t).contains (f, n)
  | .sub t f fs   => (V.subs t).contains (f :: fs)

private theorem ownDeclB_sound {w : Own V.np} (h : V.ownDeclB w = true) : V.OwnDeclared w := by
  cases w with
  | root | rows _ => trivial
  | rootInl _ _ | rootSub _ _ | inl _ _ _ | sub _ _ _ =>
    simpa [ownDeclB, OwnDeclared] using h

/-- An index's owner kind fits its context and the schema's inline arrays and embedded structs. -/
def ownOkB (k : Fin V.ni) : Bool :=
  match V.own k with
  | .root => (V.ixc k).glob == some V.g
  | .rootInl f n => (V.ixc k).glob == none && V.rootInls.contains (f, n)
  | .rootSub f fs => (V.ixc k).glob == none && V.rootSubs.contains (f :: fs)
  | .rows _ => (V.ixc k).glob == none
  | .inl t f n => (V.ixc k).glob == none && (V.inls t).contains (f, n) && V.elem k != t
  | .sub t f fs => (V.ixc k).glob == none && (V.subs t).contains (f :: fs) && V.elem k != t

/-- **The names check.** -/
def namesOkB : Bool :=
  let ks := List.finRange V.ni
  let ts := List.finRange V.np
  ts.all (fun t => match (V.poolOwn t).parentPool with | some pt => decide (pt.val < t.val) | none => true) &&
  subPrefListB V.rootSubs &&
  ts.all (fun t => subPrefListB (V.subs t)) &&
  ts.all (fun t => V.ownDeclB (V.poolOwn t)) &&
  ks.all (fun k => ks.all (fun k' => k == k' ||
    ((V.ix k).on ++ (V.ix k).wn).all (fun f => !(V.ix k').rn.contains f))) &&
  ks.all (fun k => ks.all (fun k' => k == k' || (V.ix k).wn.all (fun f => !(V.ix k').on.contains f))) &&
  ks.all (fun k => ks.all (fun k' => k == k' ||
    (V.ix k).on.all (fun f => !(V.ix k').on.contains f || V.ownApart k k'))) &&
  ks.all (fun k => (V.ix k).on.all (fun f => !(V.ix k).rn.contains f)) &&
  ks.all (fun k => (V.ix k).wn.all (fun f => (V.ix k).rn.contains f)) &&
  ks.all (fun k => ((V.ix k).on ++ (V.ix k).wn).all (fun f => !V.valNames.contains f)) &&
  ks.all (fun k => ((V.ix k).on ++ (V.ix k).rn).all (fun f => !V.inlNames.contains f && !V.subNames.contains f)) &&
  V.rootInls.all (fun a => !V.rootVals.contains a.1) &&
  V.rootVals.all (fun g => !V.rootSubs.contains [g]) &&
  V.rootSubs.all (fun p => (V.rootSubVals p).all (fun g => !V.rootSubs.contains (p ++ [g]))) &&
  ts.all (fun t => (V.inls t).all (fun a => !(V.rowVals t).contains a.1)) &&
  ts.all (fun t => (V.rowVals t).all (fun g => !(V.subs t).contains [g])) &&
  ts.all (fun t => (V.subs t).all (fun p => (V.subVals t p).all (fun g => !(V.subs t).contains (p ++ [g])))) &&
  ks.all (fun k => ts.all (fun t => !(V.ix k).on.contains (Tpool.freeF (V.pool t)))) &&
  ks.all (fun k => ts.all (fun t => !(V.ix k).rn.contains (Tpool.freeF (V.pool t)))) &&
  ts.all (fun t => !V.inlNames.contains (Tpool.freeF (V.pool t)) && !V.subNames.contains (Tpool.freeF (V.pool t))) &&
  ks.all V.ownOkB &&
  ks.all (fun k => match V.keyF k with | some f => (V.ix k).rn.contains f | none => true) &&
  ts.all (fun t => !V.valNames.contains (Tpool.freeF (V.pool t))) &&
  V.tarys.all (fun cw => [Tary.nF cw.1, Tary.mF cw.1, Tary.eF cw.1].all (fun f =>
    !V.inlNames.contains f && !V.subNames.contains f && !V.valNames.contains f && !V.A.contains f &&
    ks.all (fun k => !(V.ix k).on.contains f && !(V.ix k).wn.contains f && !(V.ix k).rn.contains f) &&
    ts.all (fun t => Tpool.freeF (V.pool t) != f))) &&
  V.tarys.all (fun cw => V.tarys.all (fun cw' => cw.1 == cw'.1 ||
    [Tary.nF cw.1, Tary.mF cw.1, Tary.eF cw.1].all (fun f => ![Tary.nF cw'.1, Tary.mF cw'.1, Tary.eF cw'.1].contains f))) &&
  V.tarys.all (fun cw => V.ownDeclB cw.2) &&
  V.tarys.all (fun cw => (Tpool.Zw V.structs cw.1.elem).any (fun z => match z.1.getLast? with
    | some (.fld g) => !V.A.contains g
    | _ => false)) &&
  ts.all (fun t => (V.strFlds t).all (fun fn => [fn.1, Smallstr.cntF fn.1].all (fun g =>
    !V.inlNames.contains g && !V.subNames.contains g && !(V.rowVals t).contains g &&
    ks.all (fun k => !(V.ix k).on.contains g && !(V.ix k).wn.contains g) &&
    ts.all (fun t' => g != Tpool.freeF (V.pool t') && g != Tpool.nextF (V.pool t')) &&
    V.tarys.all (fun cw => g != Tary.nF cw.1 && g != Tary.mF cw.1 && g != Tary.eF cw.1)))) &&
  ts.all (fun t => nodupIdB ((V.strFlds t).map Prod.fst) &&
    (V.strFlds t).all (fun fn => (V.strFlds t).all (fun fn' => fn.1 != Smallstr.cntF fn'.1))) &&
  ts.all (fun t => (V.strFlds t).all (fun fn => ks.all (fun k =>
    V.elem k != t || (!(V.ix k).rn.contains fn.1 && !(V.ix k).rn.contains (Smallstr.cntF fn.1)) ||
    (V.ix k).strKey == some fn.1)))

theorem namesOk_of (h : V.namesOkB = true) : V.NamesOk := by
  unfold namesOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hord, hspR⟩, hspT⟩, hpD⟩, h1⟩, h1w⟩, h1o⟩, h2⟩, h3⟩, h4⟩, h5⟩,
    h6r⟩, h6rs⟩, h6rss⟩, h6⟩, h6s⟩, h6ss⟩, h7⟩, h7r⟩, h7i⟩, h8⟩, h9⟩, h10⟩, h11⟩, hdist⟩, h12⟩, h13⟩, hstr⟩, hstrP⟩, hstrIx⟩ := h
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.mem_append] at hord hspT hpD h1 h1w h1o h2 h3 h4 h5 h6r h6rs h6rss h6 h6s h6ss
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    bne_iff_ne, ne_eq] at h7 h7r h7i h8 h9 h10 h11 hdist h12 h13 hstr hstrP hstrIx
  have hown : ∀ k, V.ownOkB k = true := h8
  refine
    { poolOrd := fun t pt hpt => by have := hord t; rw [hpt] at this; simpa using this
      subPref := ⟨subPrefListB_sound hspR, fun t => subPrefListB_sound (hspT t)⟩
      poolOwnDecl := fun t => V.ownDeclB_sound (hpD t)
      ownDecl := fun k => by
        have hk := hown k
        unfold ownOkB at hk
        cases hw : V.own k <;> rw [hw] at hk <;>
          simp [OwnDeclared] at hk ⊢
        · exact hk.2
        · exact hk.2
        · exact hk.1.2
        · exact hk.1.2
      tOwnDecl := fun c w hcw => V.ownDeclB_sound (h12 (c, w) hcw)
      ixx := fun k k' hne f hf => ?_
      ixxW := fun k k' hne f hf => ?_
      ixxO := fun k k' hne f hf hf' => ?_
      onrn := fun k f hf => h2 k f hf
      wnrn := fun k f hf => h3 k f hf
      vals := fun k f hf => h4 k f hf
      inlI := fun k f hf => (h5 k f hf).1
      subI := fun k f hf => (h5 k f hf).2
      inlVRoot := fun g hg n hn => h6r (g, n) hn hg
      subVRoot := fun g hg => h6rs g hg
      subVRootSub := fun p hp g hg => h6rss p hp g hg
      inlVRow := fun t g hg n hn => h6 t (g, n) hn hg
      subVRow := fun t g hg => h6s t g hg
      subVRowSub := fun t p hp g hg => h6ss t p hp g hg
      free := fun k t => h7 k t
      freeR := fun k t => h7r k t
      freeInl := fun t => (h7i t).1
      freeSub := fun t => (h7i t).2
      root := fun k hk => ?_
      nonroot := fun k hk => ?_
      inlElem := fun k t f n hk => ?_
      subElem := fun k t f fs hk => ?_
      keyIn := fun k f hk => ?_
      freeV := fun t => h10 t
      tnames := fun c w hcw f hf => by
        have := h11 (c, w) hcw f (by rcases hf with rfl | rfl | rfl <;> simp)
        exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2,
          fun k => ⟨(this.1.2 k).1.1, (this.1.2 k).1.2⟩, fun t e => by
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
            exact ⟨z, hz, ys, g, hys, by simpa using hl⟩
      strDisj := fun t f N hsf g hg => by
        have h' := hstr t (f, N) hsf g (by rcases hg with rfl | rfl <;> simp)
        exact ⟨h'.1.1.1.1.1, h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2,
          fun c w hcw => ⟨(h'.2 (c, w) hcw).1.1, (h'.2 (c, w) hcw).1.2, (h'.2 (c, w) hcw).2⟩⟩
      strPairDisj := fun t => ⟨nodupIdB_sound (hstrP t).1,
        fun f N f' N' h1 h2 => (hstrP t).2 (f, N) h1 (f', N') h2⟩
      strIxRn := fun t f N hsf k hek hrn => by
        rcases hstrIx t (f, N) hsf k with (hne | ⟨h1, h2⟩) | hsk
        · exact absurd hek hne
        · exact absurd hrn (not_or.mpr ⟨h1, h2⟩)
        · exact hsk }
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
  · have := hown k
    cases hw : V.own k with
    | root => exact absurd hw hk
    | rootInl _ _ | rootSub _ _ =>
      simp only [ownOkB, hw, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
    | rows _ =>
      simp only [ownOkB, hw, beq_iff_eq] at this; exact this
    | inl _ _ _ | sub _ _ _ =>
      simp only [ownOkB, hw, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
  · have := hown k
    simp only [ownOkB, hk, Bool.and_eq_true, bne_iff_ne, ne_eq] at this; exact this.2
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
