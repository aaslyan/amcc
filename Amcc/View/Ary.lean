import Amcc.View.Delete

/-!
# Arrays (`Tary`), on the database

An array instance holds a list of rows in its own block. A client finds
element `i` (`tary_qfind`: a pointer into the block, which the database
names: `s.ablk`), reads a field of it (`veval_tfld`), and writes one
(`vex_tset`: the row's leaf replaced, nothing else changed).

The write touches one path inside the array's block, which starts with an
index step; every other part of the database reads paths that start with a
field step, or other blocks.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP Zw)

variable {p : Program}

/-- The leaf `f` of an array row. -/
def leafOf (c : FieldCtx) (structs : List StructDef) (r : Tary.Row) (f : Ident) : Option Value :=
  (((Zw structs c.elem).zip r).find? (fun x => decide (x.1.1 = [.fld f]))).bind (·.2)

theorem find_zip_map {α β : Type} (P : α → Bool) (g : α → Option β) {v : β} :
    ∀ ws : List α, ((ws.zip (ws.map g)).find? (fun x => P x.1)).bind (·.2) = some v → ∃ w ∈ ws, P w ∧ g w = some v
  | [], h => by simp at h
  | w :: ws, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons] at h
    split at h
    · next hP => exact ⟨w, by simp, by simpa using hP, by simpa using h⟩
    · obtain ⟨w', hw', h1, h2⟩ := find_zip_map P g ws h
      exact ⟨w', by simp [hw'], h1, h2⟩

theorem leaf_read {c : FieldCtx} {structs : List StructDef} {m : Mem} {o : Path} {b mx : Nat} {es : List Tary.Row}
    (hr : Tary.RepB c structs m o (some b) mx es) {i : Nat} (hi : i < es.length) {f : Ident} {v : Value}
    (hf : leafOf c structs es[i] f = some v) : rdP m (Tary.elemP b i) f = some v := by
  rw [← hr.rows b rfl i hi] at hf
  have h' : (((Zw structs c.elem).zip ((Zw structs c.elem).map
      (fun w => readMem m (pathApp (Tary.elemP b i) w.1)))).find?
      (fun x => (fun w : List PathStep × Expr × Value => decide (w.1 = [.fld f])) x.1)).bind (·.2) = some v := hf
  obtain ⟨w, _hw, hw, hv⟩ := find_zip_map (fun w : List PathStep × Expr × Value => decide (w.1 = [.fld f]))
    (fun w => readMem m (pathApp (Tary.elemP b i) w.1)) (Zw structs c.elem) h'
  simp only [decide_eq_true_eq] at hw
  rw [hw] at hv
  exact hv

namespace VSch

variable (V : VSch p)

/-- `s` with row `i` of the array `c` at `o` having its leaf `f` set to `v`. -/
def tset (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) : State V.np V.ni :=
  { s with ary := fun c' o' => if c' = c ∧ o' = o then
      (s.ary c o).set i (Tary.setLeaf c V.structs (s.ary c o)[i]! f v) else s.ary c' o' }

end VSch

variable {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → List Nat}

/-- **Writing a field of an array element, on the database.** -/
theorem ary_write (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys)
    {o : Obj} (ho : V.OwnerK s w o) {b : Nat} (hB : s.ablk c o = some b) {i : Nat} (hi : i < (s.ary c o).length)
    {f : Ident} (hf : ∃ e v0, ([.fld f], e, v0) ∈ Zw V.structs c.elem) (hz : Tpool.ZOk c V.structs p) (v : Value) :
    V.AbsF (wrP m (Tary.elemP b i) f v) (V.tset s c o i f v) F := by
  have hT := hA.ary c w hcw o ho
  rw [hB] at hT
  have hmx : i < s.amax c o := Nat.lt_of_lt_of_le hi hT.le
  have hrd : (rdP m (Tary.elemP b i) f).isSome := by
    obtain ⟨e0, v0, hw0⟩ := hf
    exact ((hT.arr b rfl).1 i hmx).2 _ hw0
  have hrow := Tary.wrP_row hz hT hi hf v
  have hf' := ThashC.wrP_fresh hA.fresh (Tary.elemP b i) f v
  have hpw : PWrites (fun w => w = fldPath (Tary.elemP b i) f) m (wrP m (Tary.elemP b i) f v) :=
    ⟨by rw [wrP_next]; exact Nat.le_refl _, fun r hr _ => readMem_wrP_of (hr _ rfl)⟩
  generalize wrP m (Tary.elemP b i) f v = m' at hrow hf' hpw ⊢
  -- paths away from the write keep their values
  have away : ∀ r, (readMem m r).isSome → (r.root ≠ .blk b ∨ ∃ g rest, r.steps = .fld g :: rest) →
      readMem m' r = readMem m r := by
    intro r hr hx
    refine hpw.2 r (fun w0 hw0 => ?_) hr
    subst hw0
    rcases hx with hx | ⟨g, rest, hg⟩
    · exact overlaps_of_root_ne (by simpa [fldPath, Tary.elemP] using fun e => hx e.symm)
    · obtain ⟨rr, st⟩ := r
      simp only at hg; subst hg
      rw [overlaps_symm]
      simpa [fldPath, Tary.elemP] using fld_idx_disj rr (.blk b) g i rest [.fld f]
  have awayF : ∀ (y : Obj) (g : Ident), (∀ b' i', y ≠ .elem b' i') → (readMem m (fldPath y.path g)).isSome →
      rdP m' y.path g = rdP m y.path g := by
    intro y g hy hr
    refine away _ hr (Or.inr ?_)
    cases y with
    | row a => exact ⟨g, [], rfl⟩
    | glob a => exact ⟨g, [], rfl⟩
    | inl r a j => exact ⟨a, [.idx j, .fld g], rfl⟩
    | elem a j => exact absurd rfl (hy a j)
  -- the array's block is no index's block
  have hleaf := hN.tleaf c w hcw
  have aux_not : ∀ k o' w', V.Owner s k o' → (V.ix k).aux m o'.path w' → ∀ b', w' = ⟨.blk b', []⟩ → b' ≠ b := by
    intro k o' w' ho' hw' b' e
    obtain ⟨b2, vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o' ho') _ (by rw [(V.ix k).aux_eq]; exact hw')
    simp only [Path.mk.injEq, Root.blk.injEq, and_true] at e
    subst e
    obtain ⟨z0, hz0, st0, g0, hst0, hg0⟩ := hleaf
    exact (ary_not_arr hT rfl hmx ⟨z0, hz0, st0, g0, hst0, fun h => hg0 (V.auxF_sub_A k g0
      (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))⟩ hvs hp).symm
  have repOk : ∀ k o', V.Owner s k o' → (V.spec s k).Rep m' o'.path (V.viewOf s k o') := by
    intro k o' ho'
    have h0 := hA.rep k o' ho'
    refine (V.spec s k).repReads h0 (fun r hr => ?_)
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · exact awayF o' g (V.ownerK_not_elem (w := V.own k) (by unfold VSch.Owner at ho'; exact ho'))
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o'.path, g, rfl, hg, rfl⟩))
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      exact awayF (.row a) g (fun _ _ e => by cases e)
        ((V.spec s k).repReadable h0 _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · obtain ⟨b2, vs, rfl, hvs, -⟩ := (V.spec s k).auxPtr h0 _ hx
      exact away _ (by rw [hvs]; rfl) (Or.inl (by
        simpa using aux_not k o' _ ho' (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx) b2 rfl))
  have ownNames : ∀ k o', V.Owner s k o' → ∀ g ∈ (V.ix k).on, rdP m' o'.path g = rdP m o'.path g := by
    intro k o' ho' g hg
    exact awayF o' g (V.ownerK_not_elem (w := V.own k) (by unfold VSch.Owner at ho'; exact ho'))
      ((V.spec s k).repReadable (hA.rep k o' ho') _ (Or.inl ⟨o'.path, g, rfl, by rw [(V.ix k).on_eq]; exact hg, rfl⟩))
  refine
    { fresh := hf'
      pool := fun t => pool_keepW (hA.pool t) hpw hf' (fun w0 hw0 => by
          subst hw0; exact overlaps_of_root_ne (by simp [fldPath, Tary.elemP, VSch.gP]))
        (fun w0 hw0 b' hb' e => by
          subst hw0
          have hbb : b = b' := by simpa [fldPath, Tary.elemP] using e
          subst hbb
          have h1 := Tpool.FreeSeg.readable (hA.pool t).seg b hb'
          exact blk_fld_idx (st := []) (by simpa [rdP, fldPath, rowP] using h1) ((hT.arr b rfl).1 i hmx).1)
      freeN := hA.freeN
      clear := fun t ht b' hb' z hz => by
        obtain ⟨g, rest, hg⟩ := Delete.Zw_head V.structs (V.pool t).elem z hz
        rw [away _ (hA.clear t ht b' hb' z hz) (Or.inr ⟨g, rest, by simp [pathApp, rowP, hg]⟩)]
        exact hA.clear t ht b' hb' z hz
      nodup := hA.nodup
      val := fun y g hy => by
        show rdP m' y.path g = some (s.val y g)
        rw [awayF y g (fun b' i' e => by subst e; exact hy.elim) (by
          have := hA.val y g hy; simp only [rdP] at this; rw [this]; rfl)]
        exact hA.val y g hy
      rep := repOk
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b' hb' hno => (V.ix k).rready_reads _ m m' _ (hA.ready k b' hb' hno)
        (fun r ⟨x, g, hx, hg, e⟩ => by
          subst hx; subst e
          have hS : (V.spec s k).Ready m (rowP b') ((V.ix k).tv _ []) (rowP b') :=
            ((V.ix k).ready_tv _ _ _ _ _).mpr (hA.ready k b' hb' hno)
          exact awayF (.row b') g (fun _ _ e => by cases e) ((V.spec s k).readyReadable hS _ ⟨rowP b', g, rfl, hg, rfl⟩))
      room := fun k o' ho' => by
        rw [(V.ix k).room_reads m m' o'.path (ownNames k o' ho')]; exact hA.room k o' ho'
      ary := fun c' w' hcw' o' ho' => ?_
      aapart := hA.aapart
      apart := fun k o1 k' o2 h1 h2 hne w0 a1 a2 => ?_ }
  · by_cases e : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simp only [VSch.tset, and_self, if_true]
      rw [hB, getElem!_pos (s.ary c' o') i hi]
      exact hrow
    · simp only [VSch.tset, if_neg e]
      have hT' := hA.ary c' w' hcw' o' ho'
      refine ary_keep hT' hpw (fun w0 hw0 => ?_)
      subst hw0
      refine ⟨fun g _ => ?_, fun b2 hB2 j hj => ⟨?_, fun z _ => ?_⟩⟩
      · rw [overlaps_symm]
        exact obj_fld_idx (V.ownerK_not_elem ho') g b i [.fld f]
      · have hne : b2 ≠ b := fun e' => hA.aapart c w c' w' o o' b hcw hcw' ho ho'
          (fun h => e ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩) hB (e' ▸ hB2)
        exact overlaps_of_root_ne (by simp [fldPath, Tary.elemP]; exact fun e' => hne e'.symm)
      · have hne : b2 ≠ b := fun e' => hA.aapart c w c' w' o o' b hcw hcw' ho ho'
          (fun h => e ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩) hB (e' ▸ hB2)
        exact overlaps_of_root_ne (by simp [fldPath, Tary.elemP, pathApp]; exact fun e' => hne e'.symm)
  · have k1 : ∀ k o', V.Owner s k o' → ∀ w, (V.ix k).aux m' o'.path w ↔ (V.ix k).aux m o'.path w := by
      intro k o' ho' w
      have := (V.spec s k).auxReads (m := m) (m' := m') (o := o'.path) (fun r ⟨x, g, hx, hg, e⟩ => by
        subst hx; subst e
        exact awayF o' g (V.ownerK_not_elem (w := V.own k) (by unfold VSch.Owner at ho'; exact ho'))
          ((V.spec s k).repReadable (hA.rep k o' ho') _ (Or.inl ⟨o'.path, g, rfl, hg, rfl⟩))) w
      rw [(V.ix k).aux_eq] at this
      exact this
    exact hA.apart k o1 k' o2 h1 h2 hne w0 ((k1 k o1 h1 w0).mp a1) ((k1 k' o2 h2 w0).mp a2)

section rules

variable {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop} {as : List Stmt}

/-- **Finding element `i`**: `qFind(i)` returns a pointer to it, in the array's block. -/
theorem tary_qfind {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path) (hlk : lookupFun p (c.fn "qFind") = .ok (Tary.qFindDef c)) (i : UInt32)
    (hi : i.toNat < (s.ary c o).length) (d : Nat) :
    V.VRead d s (c.fn "qFind") (argsV c o.path ++ [.u32 i]) (· = Tary.atV (s.ablk c o) i.toNat) :=
  fun m ⟨_, hA⟩ => ⟨_, Tary.qFind_spec hlk hown (hA.ary c w hcw o ho) i hi d, rfl⟩

/-- **Reading a field of an array element.** -/
theorem veval_tfld {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    {b : Nat} (hB : s.ablk c o = some b) {i : Nat} (hi : i < (s.ary c o).length) {x f : Ident} {v : Value}
    (hx : loc.get? x = some (.ptr (Tary.elemP b i))) (hf : leafOf c V.structs (s.ary c o)[i] f = some v) :
    V.VEval s loc (.rd (.fld (.deref x) f)) v := by
  intro m ⟨_, hA⟩
  have hT := hA.ary c w hcw o ho
  rw [hB] at hT
  exact ev_pq hx (leaf_read hT hi hf)

/-- **Writing a field of an array element.** -/
theorem vex_tset (hN : V.NamesOk) {cc : Cl} {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj}
    (ho : V.OwnerK s w o) {b : Nat} (hB : s.ablk c o = some b) {i : Nat} (hi : i < (s.ary c o).length)
    {x f : Ident} {e : Expr} {v : Value} (hx : loc.get? x = some (.ptr (Tary.elemP b i)))
    (hf : ∃ e v0, ([.fld f], e, v0) ∈ Zw V.structs c.elem) (hz : Tpool.ZOk c V.structs p)
    (he : V.VEval s loc e v) (hk : V.VEx cc as (V.tset s c o i f v) loc Q) :
    V.VEx cc (.assign (.fld (.deref x) f) e :: as) s loc Q := by
  intro m ⟨F, hA⟩
  have hT := hA.ary c w hcw o ho
  rw [hB] at hT
  have hmx : i < s.amax c o := Nat.lt_of_lt_of_le hi hT.le
  obtain ⟨e0, v0, hw0⟩ := hf
  obtain ⟨w0, hw0'⟩ := Option.isSome_iff_exists.mp (((hT.arr b rfl).1 i hmx).2 _ hw0)
  exact ext_cons (x_set_pq hx hw0' (he m ⟨F, hA⟩)) (hk _ ⟨F, ary_write hN hA hcw ho hB hi ⟨e0, v0, hw0⟩ hz v⟩)

/-- **Reading an index instance's count.** -/
theorem veval_ixCnt {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) {f : Ident} (hf : (V.ix k).cntF = some f)
    {x : Ident} (hx : loc.get? x = some (.ptr o.path)) :
    V.VEval s loc (.rd (.fld (.deref x) f)) (.u32 (UInt32.ofNat (s.ix k o).length)) := by
  intro m ⟨_, hA⟩
  have := (V.ix k).cntRead _ m o.path _ f hf (hA.rep k o ho)
  rw [List.length_map] at this
  exact ev_pq hx this

/-- **Reading an index instance's room**, where the reftype keeps it in a field. -/
theorem veval_ixRoom {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) {f : Ident} (hf : (V.ix k).roomF = some f)
    {x : Ident} (hx : loc.get? x = some (.ptr o.path)) :
    V.VEval s loc (.rd (.fld (.deref x) f)) (.u32 (UInt32.ofNat (s.cap k o))) := by
  intro m ⟨_, hA⟩
  have := (V.ix k).roomRead _ m o.path _ f hf (hA.rep k o ho)
  rw [hA.room k o ho] at this
  exact ev_pq hx this

/-- **Reading an array's length.** -/
theorem veval_aryN {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    {x : Ident} (hx : loc.get? x = some (.ptr o.path)) :
    V.VEval s loc (.rd (.fld (.deref x) (Tary.nF c))) (.u32 (UInt32.ofNat (s.ary c o).length)) :=
  fun m ⟨_, hA⟩ => ev_pq hx (hA.ary c w hcw o ho).n

end rules

end Amcc.View
