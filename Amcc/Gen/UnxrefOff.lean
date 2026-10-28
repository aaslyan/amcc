import Amcc.Gen.XrefProof

/-!
# `Unxref` on a row that is in no index

When none of the row's flags is set, `Unxref(row)` removes nothing: every
removal is guarded by the flag. It only writes `NULL` to the row's `via`s.
`unxref_off` states that for every element and every list of indexes,
without any index's specification: a row's way back to its pool
(`Delete`) after it has left its indexes.
-/

namespace Amcc.Gen.Xref

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen

theorem unxref_body' (elem : Ident) (xs : List XrefIx) :
    (unxrefDef elem xs).body = blk (xs.zipIdx.reverse.flatMap (fun r => remStmt r.1 r.2) ++
      (viasOf xs).map (fun w => set (fx "row" w.1) (nul w.2))) := rfl

theorem xk_ne_row (k : Nat) : xk k "p" ≠ "row" := by
  intro h
  have := congrArg String.toList h
  simp only [xk, String.toList_append] at this
  rw [show "row".toList = ['r', 'o', 'w'] from rfl, show (toString "_").toList = ['_'] from rfl] at this
  simp at this

/-- The removals, with every flag clear, write nothing; only the locals change. -/
theorem ex_rem_off {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {q : Path}
    {m : Mem} :
    ∀ (rs : List (XrefIx × Nat)) (loc : Env), loc.get? "row" = some (.ptr q) →
      (∀ r ∈ rs, rdP m q (r.1.ix.ctx.xfN "in") = some (.bool false)) →
      (∀ r ∈ rs, r.1.ix.ctx.glob = none → ∀ v, r.1.via = some v → (rdP m q v).isSome) →
      (∀ r ∈ rs, r.1.ix.ctx.glob = none → (loc.get? (xk r.2 "p")).isSome) →
      (∀ loc', loc'.get? "row" = some (.ptr q) → Ex prog cc as (m.toStore loc') Q) →
      Ex prog cc (rs.flatMap (fun r => remStmt r.1 r.2) ++ as) (m.toStore loc) Q
  | [], loc, hrow, _, _, _, k => k loc hrow
  | r :: rs, loc, hrow, hf, hv, hl, k => by
    have hf0 := hf r (by simp)
    have hrest : ∀ loc', loc'.get? "row" = some (.ptr q) →
        (∀ r' ∈ rs, r'.1.ix.ctx.glob = none → (loc'.get? (xk r'.2 "p")).isSome) →
        Ex prog cc (rs.flatMap (fun r => remStmt r.1 r.2) ++ as) (m.toStore loc') Q :=
      fun loc' h1 h2 => ex_rem_off rs loc' h1 (fun r' h => hf r' (by simp [h]))
        (fun r' h => hv r' (by simp [h])) h2 k
    simp only [List.flatMap_cons, List.append_assoc]
    unfold remStmt
    split
    · refine ex_when (ev_pq hrow hf0) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact hrest loc hrow (fun r' h hg => hl r' (by simp [h]) hg)
    · next v hg hvia =>
      obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hv r (by simp) hg v hvia)
      obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp (hl r (by simp) hg)
      simp only [List.cons_append]
      refine ex_cons (x_set_var hp0 (ev_pq hrow hw0)) ?_
      have hrow' : (loc.set (xk r.2 "p") w0).get? "row" = some (.ptr q) := by
        rw [Env.get?_set_ne _ (xk_ne_row r.2).symm]; exact hrow
      refine ex_when (ev_land_false (ev_pq hrow' hf0)) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact hrest _ hrow' (fun r' h hg' => by
        exact get?_set_isSome (hl r' (by simp [h]) hg'))
    · exact hrest loc hrow (fun r' h hg => hl r' (by simp [h]) hg)

/-- **`Unxref` on a row in no index**: it returns, having written only `NULL` to the row's `via`s. -/
theorem unxref_off {p : Program} {elem : Ident} {xs : List XrefIx} {q : Path} {d : Nat} {m : Mem}
    (hlk : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hflag : ∀ x ∈ xs, rdP m q (x.ix.ctx.xfN "in") = some (.bool false))
    (hvia : ∀ x ∈ xs, ∀ v, x.via = some v → (rdP m q v).isSome) :
    ∃ m', callAt p d m s!"{elem}_Unxref" [.ptr q] = .ok (m', none) ∧
      (∀ x ∈ xs, ∀ v, x.via = some v → rdP m' q v = some .null) ∧
      PWrites (fun r => ∃ x ∈ xs, ∃ v, x.via = some v ∧ r = fldPath q v) m m' := by
  have np := unxref_names elem xs
  generalize hL' : (unxrefDef elem xs).locals = ls at np
  have hfr := unxref_frame (m := m) (q := q) elem xs
  rw [hL'] at hfr
  have hmem : ∀ r ∈ xs.zipIdx.reverse, r.1 ∈ xs ∧ r ∈ xs.zipIdx := fun r hr =>
    ⟨by have := List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mp hr); rwa [List.zipIdx_map_fst] at this,
      List.mem_reverse.mp hr⟩
  let P : Mem → Prop := fun m' => (∀ x ∈ xs, ∀ v, x.via = some v → rdP m' q v = some .null) ∧
    PWrites (fun r => ∃ x ∈ xs, ∃ v, x.via = some v ∧ r = fldPath q v) m m'
  obtain ⟨m', hcall, hP⟩ := callAt_none (d := d) (P := P) hlk hfr (unxref_body' elem xs) (by
    refine ex_rem_off _ _ rfl
      (fun r hr => hflag r.1 (hmem r hr).1) (fun r hr _ => hvia r.1 (hmem r hr).1)
      (fun r hr hg => get?_append_isSome _ _ (nlv_isSome ls (np _ _ (hmem r hr).2 hg))) ?_
    intro loc' hrow'
    rw [← List.append_nil ((viasOf xs).map (fun w => set (fx "row" w.1) (nul w.2)))]
    refine ex_clr hrow' _ m (fun w hw => by
      obtain ⟨x, hx, hv⟩ := of_mem_viasOf hw
      exact hvia x hx _ hv) ?_
    intro m1 hnull hw
    refine ex_nil ⟨rfl, fun x hx v hv => hnull (v, x.viaTo) (mem_viasOf hx hv), hw.mono (fun r ⟨w, hw', e⟩ => ?_)⟩
    obtain ⟨x, hx, hv⟩ := of_mem_viasOf hw'
    exact ⟨x, hx, w.1, hv, e⟩)
  exact ⟨m', hcall, hP⟩

end Amcc.Gen.Xref
