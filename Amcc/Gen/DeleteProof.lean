import Amcc.Gen.TpoolProof
import Amcc.Gen.XrefProof

/-!
# `Delete` = `Unxref`, then back to the pool

`<Pool>_Delete(row)` (`Amcc/Gen/Seq.lean`) calls the element's `Unxref`, then
pushes the row on the pool's free list. `delete_spec` composes the two call
specifications (`Xref.unxref_spec`, `Tpool.delete_after`) once, for every
element and every set of indexes that have an `Xref.IxSpec`:

* the row leaves every index it was in (each index's view is `dl`), every
  flag is clear, every `via` is `NULL`;
* the row is no longer live: the pool holds it on its free list
  (`PoolRep … (b :: F) (L.erase b)`);
* only the removals' footprints, the `via`s, the row's free link and the
  pool's head were written — every other row and every other field's view is
  unchanged (the frame law, `PWrites`).

The one fact the composition needs that neither call states alone is that
the row can still be cleared (`Tpool.Clearable`) after `Unxref`, since
`AllocMaybe` clears a row it takes off the list. It comes from each index's
`remove` leaving the row ready to go in again (`IxSpec.remove`'s `Ready`),
whose reads cover what it wrote on the row, and from a static check that
the row's fields an index writes are scalars (`delOkB`, by `rfl` per
schema): a leaf of the row below such a field would be lost by the write.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Delete

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP Zw Clearable PoolRep ZOk NextIn freeF nextF)

/-! ## Paths -/

/-- Two objects that do not overlap have no overlapping parts. -/
theorem overlaps_ext {P Q : Path} (h : P.overlaps Q = false) (s t : List PathStep) :
    (pathApp P s).overlaps (pathApp Q t) = false := by
  simp only [Path.overlaps, pathApp] at h ⊢
  by_cases hr : P.root = Q.root
  · simp only [hr, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at h ⊢
    have h1 : ¬ P.steps <+: Q.steps := fun e => by rw [← List.isPrefixOf_iff_prefix] at e; simp_all
    have h2 : ¬ Q.steps <+: P.steps := fun e => by rw [← List.isPrefixOf_iff_prefix] at e; simp_all
    constructor
    · cases e : (P.steps ++ s).isPrefixOf (Q.steps ++ t)
      · rfl
      · have hp := List.isPrefixOf_iff_prefix.mp e
        rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp) (List.prefix_append _ _) with h3 | h3
        · exact absurd h3 h1
        · exact absurd h3 h2
    · cases e : (Q.steps ++ t).isPrefixOf (P.steps ++ s)
      · rfl
      · have hp := List.isPrefixOf_iff_prefix.mp e
        rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp) (List.prefix_append _ _) with h3 | h3
        · exact absurd h3 h2
        · exact absurd h3 h1
  · simp [beq_eq_false_iff_ne.mpr hr]

theorem fldPath_eq_pathApp (P : Path) (f : Ident) : fldPath P f = pathApp P [.fld f] := rfl

/-- A leaf of the row `⟨r, .fld f :: s⟩` and a field `⟨r, [.fld g]⟩` of the
same row overlap only when `f = g`. -/
theorem leaf_fld_overlaps {r : Root} {f g : Ident} {s : List PathStep}
    (h : (⟨r, .fld f :: s⟩ : Path).overlaps ⟨r, [.fld g]⟩ = true) : f = g := by
  simp only [Path.overlaps, beq_self_eq_true, Bool.true_and, Bool.or_eq_true] at h
  rcases h with h | h <;> simp [List.isPrefixOf] at h
  all_goals first | exact h.symm | exact h | exact h.1.symm | exact h.1

/-- A readable path that begins with a field is not inside an array block. -/
theorem fldHead_not_arr {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    {x : Path} {f : Ident} {s : List PathStep} (hx : x.steps = .fld f :: s) (hr : (readMem m x).isSome) :
    x.root ≠ .blk b := by
  intro e
  rw [readMem_blk_root] at hb
  obtain ⟨r, st⟩ := x
  simp only at hx e
  subst hx e
  simp [readMem, Store.readPath, Store.rootVal, Mem.toStore, hb, Value.getPath, Value.getStep] at hr

/-- The leaves of a struct each begin with one of its fields. -/
theorem zw_strct_head (structs : List StructDef) (n : Nat) (s : Ident) :
    ∀ w ∈ zw structs (n + 1) (.strct s), ∃ f rest, w.1 = .fld f :: rest := by
  intro w hw
  simp only [zw] at hw
  split at hw
  · simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨⟨f, t⟩, -, ⟨q, e, v⟩, -, rfl⟩ := hw
    exact ⟨f, q, rfl⟩
  · simp at hw

theorem Zw_head (structs : List StructDef) (e : Ident) :
    ∀ w ∈ Zw structs e, ∃ f rest, w.1 = .fld f :: rest :=
  zw_strct_head structs (2 * structs.length + 1) e

/-! ## The static check -/

variable {p : Program}

/-- The field a leaf lies below, when the leaf is deeper than that field. -/
def deepHead : List PathStep → List Ident
  | .fld f :: _ :: _ => [f]
  | _ => []

/-- **The static check of a `Delete` composition**: the pool's names are none
of the indexes' nor the `via`s, nor a field of an index's block records; and no leaf of the row lies below a field an
index writes or owns, or a `via` names (those are scalars), so writing them
loses nothing below. A field an index only reads (a string key) may have
leaves below it. Decidable, so a schema proves it by `decide`. -/
def DelOk (c : FieldCtx) (structs : List StructDef) (is : List (Ix p)) : Prop :=
  (∀ i ∈ is, freeF c ∉ i.S.on ∧ freeF c ∉ i.S.rn ∧ freeF c ∉ i.S.wn ∧
    nextF c ∉ i.S.on ∧ nextF c ∉ i.S.rn ∧ nextF c ∉ i.S.wn) ∧
  (∀ i ∈ is, ∀ v ∈ i.x.via.toList, v ≠ freeF c ∧ v ≠ nextF c) ∧
  (∀ w ∈ Zw structs c.elem, ∀ f ∈ deepHead w.1,
    (∀ i ∈ is, f ∉ i.S.on ∧ f ∉ i.S.wn) ∧ ∀ i ∈ is, i.x.via ≠ some f) ∧
  (∀ i ∈ is, freeF c ∉ i.S.auxF ∧ nextF c ∉ i.S.auxF)

instance (c : FieldCtx) (structs : List StructDef) (is : List (Ix p)) : Decidable (DelOk c structs is) := by
  unfold DelOk; exact inferInstance

theorem DelOk.via {c : FieldCtx} {structs : List StructDef} {is : List (Ix p)} (h : DelOk c structs is)
    {i : Ix p} (hi : i ∈ is) {v : Ident} (hv : i.x.via = some v) : v ≠ freeF c ∧ v ≠ nextF c :=
  h.2.1 i hi v (by simp [hv])

/-- A leaf of the row below a field: that field is none an index or a `via` names. -/
theorem DelOk.deep {c : FieldCtx} {structs : List StructDef} {is : List (Ix p)} (h : DelOk c structs is)
    {w : List PathStep × Expr × Value} (hw : w ∈ Zw structs c.elem) {f : Ident} {x : PathStep} {rest : List PathStep}
    (hf : w.1 = .fld f :: x :: rest) :
    (∀ i ∈ is, f ∉ i.S.on ∧ f ∉ i.S.wn) ∧ ∀ i ∈ is, i.x.via ≠ some f :=
  h.2.2.1 w hw f (by rw [hf]; simp [deepHead])

/-! ## What `Unxref` writes -/

/-- An `Unxref` footprint path: an owner's name, a row's name (the row or a
member), a block of pointers the index owns, or a `via` of the row. -/
theorem w1_cases {is : List (Ix p)} {q : Path} {m : Mem} (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v)
    (hL : ∀ i ∈ is, i.b = true → i.Live) {w : Path}
    (hw : insW is q m w ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) :
    (∃ i ∈ is, i.Live ∧ ∃ g ∈ i.S.on, w = fldPath i.o g) ∨
    (∃ i ∈ is, i.Live ∧ i.b = true ∧ ∃ x g, (x = q ∨ i.S.rows i.v x) ∧ g ∈ i.S.wn ∧ w = fldPath x g) ∨
    (∃ i ∈ is, ∃ a vs, w = ⟨.blk a, []⟩ ∧ readMem m w = some (.arr vs) ∧ ∀ y ∈ vs, ElemV i.S.auxF y) ∨
    (∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath q v) := by
  rcases hw with ⟨i, hi, hb, h | ⟨x, g, hx, hg, rfl⟩ | h⟩ | hv
  · obtain ⟨x, g, hx, hg, rfl⟩ := h
    exact Or.inl ⟨i, hi, hL i hi hb, g, hg, by rw [show x = i.o from hx]⟩
  · exact Or.inr (Or.inl ⟨i, hi, hL i hi hb, hb, x, g, hx, hg, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, i.S.auxPtr (hrep i hi (hL i hi hb)) w h⟩))
  · exact Or.inr (Or.inr (Or.inr hv))

/-! ## The composition -/

variable {c : FieldCtx} {structs : List StructDef}

/-- **`Delete(row)`, for an element with xrefs**: the row leaves every index
it was in, every flag is clear and every `via` `NULL`; the row goes on the
pool's free list, no longer live; and only the removals' footprints, the
`via`s, the row's free link and the pool's head were written. The call's
hypotheses are `Unxref`'s, the pool's, that the row could be cleared, and
that the pool's owner and free rows are apart from the call's objects. -/
theorem delete_spec {elem : Ident} {is : List (Ix p)} {D : Nat} {m : Mem} {o : Path} {b : Nat} {F L : List Nat}
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem (is.map (·.x))))
    (hlkD : lookupFun p (c.fn "Delete") = .ok (Tpool.deleteDef c (some s!"{elem}_Unxref")))
    (hz : ZOk c structs p) (hn : NextIn c structs) (hok : DelOk c structs is)
    (hst : staticOkB is D = true) (hsep : ∀ a b', Objs is (rowP b) a → Objs is (rowP b) b' → Sep a b')
    (hown : ∀ i ∈ is, i.Live → OwnerAt i.x.ix.ctx i.o) (hL : ∀ i ∈ is, i.b = true → i.Live)
    (hflag : ∀ i ∈ is, rdP m (rowP b) (i.x.ix.ctx.xfN "in") = some (.bool i.b))
    (hmem : ∀ i ∈ is, i.b = true → i.S.mem i.v (rowP b))
    (hvr0 : ∀ i ∈ is, ∀ v, i.x.via = some v → rdP m (rowP b) v = some (RbtreeC.encPtr i.pv))
    (hpv : ∀ i ∈ is, ∀ o', i.pv = some o' → o' = i.o)
    (hrep : ∀ i ∈ is, i.Live → i.S.Rep m i.o i.v) (haux : AuxApart is m) (htyp : Typed is (rowP b))
    (hownP : OwnerAt c o) (hpool : PoolRep c structs m o F L) (hb : b ∈ L) (hcl : Clearable c structs m b)
    (hpo : ∀ x, Objs is (rowP b) x → Sep o x)
    (hpf : ∀ x, Objs is (rowP b) x → ∀ b' ∈ F, x.root ≠ .blk b') :
    ∃ m', callAt p (D + 2) m (c.fn "Delete") (argsV c o ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      (∀ i ∈ is, i.Live → i.S.Rep m' i.o (i.dl (rowP b))) ∧
      (∀ i ∈ is, rdP m' (rowP b) (i.x.ix.ctx.xfN "in") = some (.bool false)) ∧
      (∀ i ∈ is, ∀ v, i.x.via = some v → rdP m' (rowP b) v = some .null) ∧
      PoolRep c structs m' o (b :: F) (L.erase b) ∧
      PWrites (fun w => insW is (rowP b) m w ∨ (∃ i ∈ is, ∃ v, i.x.via = some v ∧ w = fldPath (rowP b) v) ∨
        w = fldPath (rowP b) (nextF c) ∨ w = fldPath o (freeF c)) m m' := by
  obtain ⟨m1, hu, hrep1, hfl1, hvn1, hpw1, hrdy1⟩ :=
    unxref_spec hlkU hst hsep hown hL hflag hmem hvr0 hpv hrep haux htyp
  have hf1 := (callAt_fresh hu).2 hpool.fresh
  have hObjQ : Objs is (rowP b) (rowP b) := Or.inl rfl
  have hObjO : ∀ i ∈ is, i.Live → Objs is (rowP b) i.o := fun i hi hiL => Or.inr ⟨i, hi, hiL, Or.inl rfl⟩
  have hObjR : ∀ i ∈ is, i.Live → ∀ x, (x = rowP b ∨ i.S.rows i.v x) → Objs is (rowP b) x := fun i hi hiL x hx => by
    rcases hx with rfl | hx
    · exact hObjQ
    · exact Or.inr ⟨i, hi, hiL, Or.inr hx⟩
  have hoq : o.root ≠ .blk b := hpool.sep b (by simp [hb])
  have hbF : b ∉ F := fun h => by
    have := hpool.nodup; rw [List.nodup_append] at this; exact this.2.2 b h b hb rfl
  -- a path of a block no call object lives in and that is not one of the
  -- indexes' blocks: `Unxref` keeps it
  have hforeign : ∀ r : Path, (∀ x, Objs is (rowP b) x → x.root ≠ r.root) →
      (∃ f s, r.steps = .fld f :: s) → (readMem m r).isSome → readMem m1 r = readMem m r := by
    intro r hro hrf hrs
    refine hpw1.2 r (fun w hw => ?_) hrs
    rcases w1_cases hrep hL hw with ⟨i, hi, hiL, g, -, rfl⟩ | ⟨i, hi, hiL, -, x, g, hx, -, rfl⟩ |
      ⟨-, -, a, vs, rfl, ha, hp⟩ | ⟨i, hi, v, -, rfl⟩
    · exact overlaps_of_root_ne (by simpa [fldPath] using hro _ (hObjO i hi hiL))
    · exact overlaps_of_root_ne (by simpa [fldPath] using hro x (hObjR i hi hiL x hx))
    · obtain ⟨f, s, hs⟩ := hrf
      rw [overlaps_symm]; exact overlaps_of_root_ne (fldHead_not_arr ha hs hrs)
    · exact overlaps_of_root_ne (by simpa [fldPath] using hro _ hObjQ)
  -- the pool after `Unxref`
  have hhead : rdP m1 o (freeF c) = rdP m o (freeF c) := by
    refine rd_keep hpw1 (fun w hw => ?_) (by rw [hpool.head]; rfl)
    rcases w1_cases hrep hL hw with ⟨i, hi, hiL, g, hg, rfl⟩ | ⟨i, hi, hiL, -, x, g, hx, hg, rfl⟩ |
      ⟨i, hi, a, vs, rfl, ha, hp⟩ | ⟨i, hi, v, hv, rfl⟩
    · rcases hpo _ (hObjO i hi hiL) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).1 (e' ▸ hg))
      · rw [overlaps_symm]; exact fldPath_disjoint h
    · rcases hpo x (hObjR i hi hiL x hx) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).2.2.1 (e' ▸ hg))
      · rw [overlaps_symm]; exact fldPath_disjoint h
    · rw [overlaps_symm]
      exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr ha hp (by
        rw [show readMem m (fldPath o (freeF c)) = rdP m o (freeF c) from rfl, hpool.head]; rfl) (hok.2.2.2 i hi).1)
    · exact overlaps_of_root_ne (by simpa [fldPath, rowP] using Ne.symm hoq)
  have hfreeRoot : ∀ b' ∈ F, ∀ x, Objs is (rowP b) x → x.root ≠ (rowP b').root := fun b' hb' x hx =>
    hpf x hx b' hb'
  have hpool1 : PoolRep c structs m1 o F L := by
    refine ⟨by rw [hhead]; exact hpool.head, hpool.seg.frame (fun b' hb' => ?_), fun b' hb' w hw => ?_,
      hpool.nodup, fun b' hb' => Nat.lt_of_lt_of_le (hpool.lt b' hb') hpw1.1, hpool.sep, hf1⟩
    · exact hforeign (fldPath (rowP b') (nextF c)) (fun x hx => by simpa [fldPath] using hfreeRoot b' hb' x hx)
        ⟨nextF c, [], rfl⟩ (hpool.seg.readable b' hb')
    · obtain ⟨f, s, hs⟩ := Zw_head structs c.elem w hw
      rw [hforeign (pathApp (rowP b') w.1) (fun x hx => by simpa [pathApp] using hfreeRoot b' hb' x hx)
        ⟨f, s, by simp [pathApp, rowP, hs]⟩ (hpool.clear b' hb' w hw)]
      exact hpool.clear b' hb' w hw
  -- the row can still be cleared
  have hcl1 : Clearable c structs m1 b := by
    intro w hw
    obtain ⟨f, s, hs⟩ := Zw_head structs c.elem w hw
    have hl : pathApp (rowP b) w.1 = ⟨.blk b, .fld f :: s⟩ := by simp [pathApp, rowP, hs]
    by_cases hov : ∃ w0, (insW is (rowP b) m w0 ∨ ∃ i ∈ is, ∃ v, i.x.via = some v ∧ w0 = fldPath (rowP b) v) ∧
        w0.overlaps (pathApp (rowP b) w.1) = true
    · obtain ⟨w0, hw0, hov0⟩ := hov
      -- what overlaps the leaf is a field of the row itself, the leaf's own
      have hrowf : ∀ x g, Objs is (rowP b) x → w0 = fldPath x g → x = rowP b ∧ f = g := by
        intro x g hx e
        subst e
        rcases hsep x (rowP b) hx hObjQ with e | h
        · subst e
          refine ⟨rfl, ?_⟩
          rw [hl, overlaps_symm] at hov0
          exact leaf_fld_overlaps (by simpa [fldPath, rowP] using hov0)
        · rw [fldPath_eq_pathApp, overlaps_ext h] at hov0; cases hov0
      have hshape : ∀ g, f = g → ((∃ i ∈ is, g ∈ i.S.on ∨ g ∈ i.S.wn) ∨ ∃ i ∈ is, i.x.via = some g) → s = [] := by
        intro g hfg hg
        subst hfg
        cases s with
        | nil => rfl
        | cons x rest =>
          obtain ⟨h1, h2⟩ := hok.deep hw hs
          rcases hg with ⟨i, hi, hgi | hgi⟩ | ⟨i, hi, hv⟩
          · exact absurd hgi (h1 i hi).1
          · exact absurd hgi (h1 i hi).2
          · exact absurd hv (h2 i hi)
      rcases w1_cases hrep hL hw0 with ⟨i, hi, hiL, g, hg, rfl⟩ | ⟨i, hi, hiL, hbi, x, g, hx, hg, rfl⟩ |
        ⟨-, -, a, vs, rfl, ha, hp⟩ | ⟨i, hi, v, hv, rfl⟩
      · obtain ⟨hxo, hfg⟩ := hrowf _ g (hObjO i hi hiL) rfl
        have := hshape g hfg (Or.inl ⟨i, hi, Or.inl hg⟩)
        subst this; rw [hl, hfg]
        show (readMem m1 (fldPath (rowP b) g)).isSome
        rw [← hxo]
        exact i.S.repReadable (hrep1 i hi hiL) _ (Or.inl ⟨i.o, g, rfl, hg, rfl⟩)
      · obtain ⟨hxq, hfg⟩ := hrowf x g (hObjR i hi hiL x hx) rfl
        have := hshape g hfg (Or.inl ⟨i, hi, Or.inr hg⟩)
        subst this hxq; rw [hl, hfg]
        show (readMem m1 (fldPath (rowP b) g)).isSome
        exact i.S.readyReadable (hrdy1 i hi hbi) _ ⟨_, g, rfl, i.S.wnR g hg, rfl⟩
      · rw [hl] at hov0
        exact absurd hov0 (by
          rw [Bool.not_eq_true, overlaps_symm]
          exact overlaps_of_root_ne (fldHead_not_arr ha (x := ⟨.blk b, .fld f :: s⟩) rfl (by rw [← hl]; exact hcl w hw)))
      · obtain ⟨-, hfg⟩ := hrowf _ v hObjQ rfl
        have := hshape v hfg (Or.inr ⟨i, hi, hv⟩)
        subst this; rw [hl, hfg]
        show (rdP m1 (rowP b) v).isSome
        rw [hvn1 i hi v hv]; rfl
    · simp only [not_exists, not_and] at hov
      rw [hpw1.2 _ (fun w0 hw0 => by simpa using hov w0 hw0) (hcl w hw)]
      exact hcl w hw
  -- back on the free list
  obtain ⟨m', hc', hpool', hw2⟩ := Tpool.delete_after hlkD hz hn hownP (hpool.glob hownP) hu hpool1 hb hcl1
  -- what the push writes misses the indexes, the flags and the `via`s
  obtain ⟨wn, hwn, hwn1⟩ := hn
  have hnxR : (readMem m1 (fldPath (rowP b) (nextF c))).isSome := by
    have := hcl1 wn hwn; rwa [show pathApp (rowP b) wn.1 = fldPath (rowP b) (nextF c) by simp [pathApp, rowP, hwn1, fldPath]] at this
  have hfrR : (readMem m1 (fldPath o (freeF c))).isSome := by
    rw [show readMem m1 (fldPath o (freeF c)) = rdP m1 o (freeF c) from rfl, hpool1.head]; rfl
  have hw2d : ∀ i ∈ is, i.Live → ∀ w rr, (w = fldPath (rowP b) (nextF c) ∨ w = fldPath o (freeF c)) →
      (NameFp (· = i.o) i.S.on rr ∨ NameFp (i.S.rows (i.dl (rowP b))) i.S.rn rr ∨ i.S.aux m1 i.o rr) →
      w.overlaps rr = false := by
    intro i hi hiL w rr hw hrr
    have hOx : ∀ x, i.S.rows (i.dl (rowP b)) x → Objs is (rowP b) x := fun x hx =>
      hObjR i hi hiL x (Ix.dl_rows hx)
    rcases hw with rfl | rfl <;> rcases hrr with ⟨x, g, hx, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hrr
    · rw [show x = i.o from hx]
      rcases hsep _ _ hObjQ (hObjO i hi hiL) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).2.2.2.1 (e' ▸ hg))
      · exact fldPath_disjoint h
    · rcases hsep _ _ hObjQ (hOx x hx) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).2.2.2.2.1 (e' ▸ hg))
      · exact fldPath_disjoint h
    · obtain ⟨a, vs, rfl, ha, hp⟩ := i.S.auxPtr (hrep1 i hi hiL) rr hrr
      exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr ha hp hnxR (hok.2.2.2 i hi).2)
    · rw [show x = i.o from hx]
      rcases hpo _ (hObjO i hi hiL) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).1 (e' ▸ hg))
      · exact fldPath_disjoint h
    · rcases hpo x (hOx x hx) with e | h
      · rw [← e]; exact fldPath_ne_disjoint (fun e' => (hok.1 i hi).2.1 (e' ▸ hg))
      · exact fldPath_disjoint h
    · obtain ⟨a, vs, rfl, ha, hp⟩ := i.S.auxPtr (hrep1 i hi hiL) rr hrr
      exact overlaps_of_root_ne (by simpa [fldPath] using fld_not_elemarr ha hp hfrR (hok.2.2.2 i hi).1)
  have hrowkeep : ∀ g, g ≠ nextF c → (rdP m1 (rowP b) g).isSome → rdP m' (rowP b) g = rdP m1 (rowP b) g := by
    intro g hg hs'
    refine rd_keep hw2 (fun w hw => ?_) hs'
    rcases hw with rfl | rfl
    · exact fldPath_ne_disjoint (Ne.symm hg)
    · exact fldPath_disjoint (overlaps_of_root_ne (by simpa [rowP] using hoq))
  refine ⟨m', hc', fun i hi hiL => Ix.rep_keep hw2 (hrep1 i hi hiL) (fun w rr hw hrr => hw2d i hi hiL w rr hw hrr),
    fun i hi => ?_, fun i hi v hv => ?_, hpool', ?_⟩
  · rw [hrowkeep _ (fun e => (hok.1 i hi).2.2.2.2.2 (e ▸ i.S.inW)) (by rw [hfl1 i hi]; rfl)]; exact hfl1 i hi
  · rw [hrowkeep _ (hok.via hi hv).2 (by rw [hvn1 i hi v hv]; rfl)]; exact hvn1 i hi v hv
  · exact (hpw1.mono (fun w h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
      (hw2.mono (fun w h => Or.inr (Or.inr h)))

end Amcc.Gen.Delete
