import Amcc.View.Delete
import Amcc.Gen.TaryRest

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

@[simp] theorem tset_live (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).live = s.live := rfl
@[simp] theorem tset_free (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).free = s.free := rfl
@[simp] theorem tset_val (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).val = s.val := rfl
@[simp] theorem tset_ix (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).ix = s.ix := rfl
@[simp] theorem tset_cap (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).cap = s.cap := rfl
@[simp] theorem tset_ablk (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).ablk = s.ablk := rfl
@[simp] theorem tset_amax (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).amax = s.amax := rfl
@[simp] theorem tset_ary_self (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (i : Nat) (f : Ident) (v : Value) :
    (V.tset s c o i f v).ary c o = (s.ary c o).set i (Tary.setLeaf c V.structs (s.ary c o)[i]! f v) := by
  simp [tset]
theorem tset_ary_other (s : State V.np V.ni) {c c' : FieldCtx} {o o' : Obj} (h : ¬ (c' = c ∧ o' = o))
    (i : Nat) (f : Ident) (v : Value) : (V.tset s c o i f v).ary c' o' = s.ary c' o' := by
  simp [tset, h]

end VSch

variable {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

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
    | sub r f fs => exact ⟨f, fs.map .fld ++ [.fld g], rfl⟩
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
      pool := fun t po hpo => pool_keepW (hA.pool t po hpo) hpw hf' (fun w0 hw0 => by
          subst hw0; rw [overlaps_symm]; exact obj_fld_idx (V.ownerK_not_elem hpo) _ b i [.fld f])
        (fun w0 hw0 b' hb' e => by
          subst hw0
          have hbb : b = b' := by simpa [fldPath, Tary.elemP] using e
          subst hbb
          have h1 := Tpool.FreeSeg.readable (hA.pool t po hpo).seg b hb'
          exact blk_fld_idx (st := []) (by simpa [rdP, fldPath, rowP] using h1) ((hT.arr b rfl).1 i hmx).1)
      pempty := hA.pempty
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
      sbytes := fun t po b' hpo hb' f' N hsf => by
        obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t po b' hpo hb' f' N hsf
        exact ⟨vs, (awayF (.row b') f' (fun _ _ e => by cases e) (by show (rdP m (rowP b') f').isSome; rw [hvs]; rfl)).trans hvs, hlen⟩
      sval := fun t b' hb' f' N hsf => by
        obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t b' hb' f' N hsf
        exact ⟨bs, kk, (awayF (.row b') f' (fun _ _ e => by cases e) (by show (rdP m (rowP b') f').isSome; rw [h1]; rfl)).trans h1,
          (awayF (.row b') _ (fun _ _ e => by cases e) (by show (rdP m (rowP b') _).isSome; rw [h2]; rfl)).trans h2, hinv, hrepS⟩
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
      iblk := fun k o' ho' => by
        rw [(V.ix k).blk_reads m m' o'.path (ownNames k o' ho')]; exact hA.iblk k o' ho'
      ary := fun c' w' hcw' o' ho' => ?_
      apos := hA.apos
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

namespace VSch

variable (V : VSch p)

/-- `s` with the array `c` at `o` holding `es` in block `B` of `mx` rows. -/
def tupd (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    State V.np V.ni :=
  { s with ary := fun c' o' => if c' = c ∧ o' = o then es else s.ary c' o',
           ablk := fun c' o' => if c' = c ∧ o' = o then B else s.ablk c' o',
           amax := fun c' o' => if c' = c ∧ o' = o then mx else s.amax c' o' }

@[simp] theorem tupd_live (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).live = s.live := rfl
@[simp] theorem tupd_free (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).free = s.free := rfl
@[simp] theorem tupd_val (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).val = s.val := rfl
@[simp] theorem tupd_ix (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).ix = s.ix := rfl
@[simp] theorem tupd_cap (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).cap = s.cap := rfl
@[simp] theorem tupd_ary_self (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).ary c o = es := by simp [tupd]
theorem tupd_ary_other (s : State V.np V.ni) {c c' : FieldCtx} {o o' : Obj} (h : ¬ (c' = c ∧ o' = o))
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) : (V.tupd s c o es B mx).ary c' o' = s.ary c' o' := by
  simp [tupd, h]
@[simp] theorem tupd_ablk_self (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).ablk c o = B := by simp [tupd]
theorem tupd_ablk_other (s : State V.np V.ni) {c c' : FieldCtx} {o o' : Obj} (h : ¬ (c' = c ∧ o' = o))
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) : (V.tupd s c o es B mx).ablk c' o' = s.ablk c' o' := by
  simp [tupd, h]
@[simp] theorem tupd_amax_self (s : State V.np V.ni) (c : FieldCtx) (o : Obj) (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    (V.tupd s c o es B mx).amax c o = mx := by simp [tupd]
theorem tupd_amax_other (s : State V.np V.ni) {c c' : FieldCtx} {o o' : Obj} (h : ¬ (c' = c ∧ o' = o))
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) : (V.tupd s c o es B mx).amax c' o' = s.amax c' o' := by
  simp [tupd, h]

end VSch

/-- **An array's own operation** (reserve, append): its owner's three fields and its old block
written, its new representation given; every other part of the database is kept. -/
theorem ary_op (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys)
    {o : Obj} (ho : V.OwnerK s w o) {m' : Mem} {B' : Option Nat} {mx' : Nat} {es' : List Tary.Row}
    (hT' : Tary.RepB c V.structs m' o.path B' mx' es') (hpw : PWrites (Tary.opW c m o.path) m m')
    (hf' : m'.Fresh) (hB' : B' = s.ablk c o ∨ ∀ b', B' = some b' → m.next ≤ b')
    (hpos : ∀ b', B' = some b' → 0 < mx') :
    V.AbsF m' (V.tupd s c o es' B' mx') F := by
  have hT := hA.ary c w hcw o ho
  have tn := hN.tnames c w hcw
  -- the old block, if any, has an element
  have hold : ∀ b0, s.ablk c o = some b0 → ∀ r : Nat, ∀ f s1, (readMem m ⟨.blk r, .fld f :: s1⟩).isSome → r ≠ b0 := by
    intro b0 hb0 r f s1 hr e; subst e
    have hp := hA.apos c w hcw o r ho hb0
    rw [hb0] at hT
    exact blk_fld_idx' hr ((hT.arr r rfl).1 0 hp).1
  have hW : ∀ w0, Tary.opW c m o.path w0 →
      (∃ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) ∧ w0 = fldPath o.path f) ∨
      ∃ b0, s.ablk c o = some b0 ∧ w0 = ⟨.blk b0, []⟩ := by
    rintro w0 (rfl | rfl | rfl | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact Or.inl ⟨_, Or.inr (Or.inr rfl), rfl⟩
    · right
      have he := hT.elems
      rw [hb] at he
      cases hB : s.ablk c o with
      | none => rw [hB] at he; simp [Tary.blkV] at he
      | some b0 => rw [hB] at he; simp [Tary.blkV] at he; subst he; exact ⟨b, rfl, rfl⟩
  have hnc : ∀ (y : Obj) (g : Ident), V.NotNest s y g → V.ObjOk s y →
      (g ≠ Tary.eF c ∧ g ≠ Tary.nF c ∧ g ≠ Tary.mF c) →
      ∀ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) → ¬ Clash o f y g := by
    intro y g hgN hyI hg f hf
    have ht := tn f (by rcases hf with rfl | rfl | rfl <;> simp)
    refine V.noclash_of hN.subPref (WS := fun x f' => x = o ∧ f' = f) (RS := fun y' g' => y' = y ∧ g' = g)
      (fun _ f' ⟨_, e⟩ => e ▸ V.notNest_of_name ht.1 ht.2.1)
      (fun _ _ ⟨e, _⟩ => e ▸ V.taryOwner_objOk hN hcw ho)
      (fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ hgN) (fun _ _ ⟨e, _⟩ => e ▸ hyI)
      (fun x f' ⟨e1, e2⟩ ⟨e3, e4⟩ => by
        subst e2; subst e4
        rcases hf with rfl | rfl | rfl
        · exact hg.1 rfl
        · exact hg.2.1 rfl
        · exact hg.2.2 rfl) o f y g ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  -- an object's field, read away from the writes
  have awayF : ∀ (y : Obj) (g : Ident), (∀ b i, y ≠ .elem b i) → V.NotNest s y g → V.ObjOk s y →
      (g ≠ Tary.eF c ∧ g ≠ Tary.nF c ∧ g ≠ Tary.mF c) → (readMem m (fldPath y.path g)).isSome →
      rdP m' y.path g = rdP m y.path g := by
    intro y g hy hgN hyI hg hr
    refine hpw.2 _ (fun w0 hw0 => ?_) hr
    rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
    · cases e : (fldPath o.path f).overlaps (fldPath y.path g)
      · rfl
      · exact absurd (ofp_clash o y f g e) (hnc y g hgN hyI hg f hf)
    · apply overlaps_of_root_ne
      intro e
      cases y with
      | row a => simp [Obj.path, fldPath] at e; subst e
                 exact hold _ hb0 _ g [] (by simpa [fldPath, Obj.path] using hr) rfl
      | glob a => simp [Obj.path, fldPath] at e
      | inl r a j =>
        cases r with
        | glob _ => simp [Obj.path, fldPath] at e
        | ro _ => simp [Obj.path, fldPath] at e
        | blk a' => simp [Obj.path, fldPath] at e; subst e
                    exact hold _ hb0 _ a _ (by simpa [fldPath, Obj.path] using hr) rfl
      | sub r f0 fs =>
        cases r with
        | glob _ => simp [Obj.path, fldPath] at e
        | ro _ => simp [Obj.path, fldPath] at e
        | blk a' => simp [Obj.path, fldPath] at e; subst e
                    exact hold _ hb0 _ f0 _ (by simpa [fldPath, Obj.path] using hr) rfl
      | elem a j => exact hy a j rfl
  have tnN : ∀ g, (g = Tary.eF c ∨ g = Tary.nF c ∨ g = Tary.mF c) →
      g ∉ V.valNames ∧ g ∉ V.inlNames ∧ g ∉ V.subNames := fun g hg =>
    let ht := tn g (by rcases hg with rfl | rfl | rfl <;> simp)
    ⟨ht.2.2.1, ht.1, ht.2.1⟩
  have notT : ∀ g, (g ∈ V.valNames ∨ (∃ k, g ∈ (V.ix k).on ∨ g ∈ (V.ix k).rn)) →
      (g ≠ Tary.eF c ∧ g ≠ Tary.nF c ∧ g ≠ Tary.mF c) := by
    intro g hg
    have h : ∀ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) → g ≠ f := by
      intro f hf e; subst e
      have := tn g (by rcases hf with rfl | rfl | rfl <;> simp)
      rcases hg with hg | ⟨k, hg | hg⟩
      · exact this.2.2.1 hg
      · exact (this.2.2.2.2.1 k).1 hg
      · exact hN.tnamesR c w hcw g (by rcases hf with rfl | rfl | rfl <;> simp) k hg
    exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  have ro : ∀ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) → (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) := by
    rintro f (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have onrd : ∀ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) → (rdP m' o.path f).isSome := by
    rintro f (rfl | rfl | rfl)
    · rw [hT'.elems]; rfl
    · rw [hT'.n]; rfl
    · rw [hT'.max]; rfl
  -- a whole block of an index or another array is not the old block, and not an owner field
  have blkAway : ∀ (b' : Nat) (vs : List Value) (Fn : List Ident), readMem m ⟨.blk b', []⟩ = some (.arr vs) →
      (∀ v ∈ vs, ElemV Fn v) → (∀ f, (f = Tary.eF c ∨ f = Tary.nF c ∨ f = Tary.mF c) → f ∉ Fn) →
      (∀ b0, s.ablk c o = some b0 → b' ≠ b0) → readMem m' ⟨.blk b', []⟩ = readMem m ⟨.blk b', []⟩ := by
    intro b' vs Fn hvs hp hFn hne
    refine hpw.2 _ (fun w0 hw0 => ?_) (by rw [hvs]; rfl)
    rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
    · have hrf : (readMem m (fldPath o.path f)).isSome := by
        rcases hf with rfl | rfl | rfl
        · have := hT.elems; simp only [rdP] at this; rw [this]; rfl
        · have := hT.n; simp only [rdP] at this; rw [this]; rfl
        · have := hT.max; simp only [rdP] at this; rw [this]; rfl
      exact overlaps_of_root_ne (fun e => fld_not_elemarr hvs hp hrf (hFn f hf) e)
    · exact overlaps_of_root_ne (by simp; exact fun e => hne b0 hb0 e.symm)
  have ownerAway : ∀ k o', V.Owner s k o' → ∀ g ∈ (V.ix k).on, rdP m' o'.path g = rdP m o'.path g := by
    intro k o' ho' g hg
    exact awayF o' g (V.ownerK_not_elem (w := V.own k) (by unfold VSch.Owner at ho'; exact ho'))
      (V.notNest_of_name (hN.inlI k g (Or.inl hg)) (hN.subI k g (Or.inl hg)))
      (V.owner_objOk hN ho') (notT g (Or.inr ⟨k, Or.inl hg⟩))
      ((V.spec s k).repReadable (hA.rep k o' ho') _ (Or.inl ⟨o'.path, g, rfl, by rw [(V.ix k).on_eq]; exact hg, rfl⟩))
  have auxIx : ∀ k o' (w' : Path), V.Owner s k o' → (V.ix k).aux m o'.path w' → readMem m' w' = readMem m w' := by
    intro k o' w' ho' hw'
    obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o' ho') _ (by rw [(V.ix k).aux_eq]; exact hw')
    refine blkAway b' vs _ hvs hp (fun f hf h => (tn f (by rcases hf with rfl | rfl | rfl <;> simp)).2.2.2.1
      (V.auxF_sub_A k f (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))) (fun b0 hb0 e => ?_)
    subst e
    have hT0 := hT; rw [hb0] at hT0
    obtain ⟨z0, hz0, st0, g0, hst0, hg0⟩ := hN.tleaf c w hcw
    exact ary_not_arr hT0 rfl (hA.apos c w hcw o _ ho hb0) ⟨z0, hz0, st0, g0, hst0, fun h => hg0 (V.auxF_sub_A k g0
      (by rw [← (V.ix k).auxF_eq (V.key s k)]; exact h))⟩ hvs hp rfl
  refine
    { fresh := hf'
      pool := fun t po hpo => pool_keepW (hA.pool t po hpo) hpw hf' (fun w0 hw0 => ?_) (fun w0 hw0 b hb => ?_)
      pempty := hA.pempty
      freeN := hA.freeN
      clear := V.clear_keep hA.clear hpw (fun w0 hw0 t ht b hb z hz hov => ?_)
      nodup := hA.nodup
      val := fun y g hy => ?_
      sbytes := fun t po b' hpo hb' f' N hsf => ?_
      sval := fun t b' hb' f' N hsf => ?_
      rep := fun k o' ho' => (V.spec s k).repReads (hA.rep k o' ho') (fun r hr => ?_)
      empty := hA.empty
      live := hA.live
      uniq := hA.uniq
      ready := fun k b hb hno => (V.ix k).rready_reads _ m m' _ (hA.ready k b hb hno) (fun r ⟨x, g, hx, hg, e⟩ => ?_)
      room := fun k o' ho' => by
        rw [(V.ix k).room_reads m m' o'.path (fun f hf => ownerAway k o' ho' f hf)]
        exact hA.room k o' ho'
      iblk := fun k o' ho' => by
        rw [(V.ix k).blk_reads m m' o'.path (fun f hf => ownerAway k o' ho' f hf)]
        exact hA.iblk k o' ho'
      ary := fun c' w' hcw' o' ho' => ?_
      apos := fun c' w' hcw' o' b ho' hb => ?_
      aapart := fun c1 w1 c2 w2 o1 o2 bb h1 h2 ho1 ho2 hne hb1 hb2 => ?_
      apart := fun k o1 k' o2 h1 h2 hne w0 a1 a2 => ?_ }
  · -- the pools: their heads
    rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
    · refine Bool.eq_false_iff.mpr fun hov => ?_
      refine hnc po (Tpool.freeF (V.pool t))
        (V.notNest_of_name (hN.freeInl t) (hN.freeSub t)) (V.poolOwner_objOk hN hpo)
        ⟨fun e => (tn _ (Or.inr (Or.inr rfl))).2.2.2.2.2 t e.symm,
         fun e => (tn _ (Or.inl rfl)).2.2.2.2.2 t e.symm,
         fun e => (tn _ (Or.inr (Or.inl rfl))).2.2.2.2.2 t e.symm⟩ f hf (ofp_clash o po f _ hov)
    · apply overlaps_of_root_ne
      intro e
      have hhead : (readMem m (fldPath po.path (Tpool.freeF (V.pool t)))).isSome := by
        have := (hA.pool t po hpo).head; simp only [rdP] at this; rw [this]; rfl
      have hne := V.ownerK_not_elem hpo
      cases po with
      | glob _ => simp [Obj.path, fldPath] at e
      | row pb =>
        have eb : b0 = pb := by simpa [Obj.path, fldPath] using e
        subst eb; exact hold b0 hb0 b0 _ [] (by simpa [Obj.path, fldPath] using hhead) rfl
      | inl r a i =>
        cases r with
        | glob _ | ro _ => simp [Obj.path, fldPath] at e
        | blk pb =>
          have eb : b0 = pb := by simpa [Obj.path, fldPath] using e
          subst eb; exact hold b0 hb0 b0 a _ (by simpa [Obj.path, fldPath] using hhead) rfl
      | sub r f0 fs =>
        cases r with
        | glob _ | ro _ => simp [Obj.path, fldPath] at e
        | blk pb =>
          have eb : b0 = pb := by simpa [Obj.path, fldPath] using e
          subst eb; exact hold b0 hb0 b0 f0 _ (by simpa [Obj.path, fldPath] using hhead) rfl
      | elem _ _ => exact absurd rfl (hne _ _)
  · -- the pools: their free rows
    rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
    · rcases V.owner_root' ho with e | ⟨t', b', hb', e⟩
      · simp [fldPath, e]
      · simp only [fldPath, e, ne_eq, Root.blk.injEq]
        intro e'; subst e'; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hb' hb
    · simp only [ne_eq, Root.blk.injEq]
      intro e'; subst e'
      have h1 := Tpool.FreeSeg.readable (hA.pool t po hpo).seg b0 hb
      exact hold b0 hb0 b0 _ [] (by simpa [rdP, fldPath, rowP] using h1) rfl
  · -- the clearable rows
    rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
    · rw [← V.leaf_eq hN hA.nodup hA.pempty hb (V.flat_leaf ht z hz) (x := o)
        (V.notNest_of_name (tnN f hf).2.1 (tnN f hf).2.2) (V.taryOwner_objOk hN hcw ho)
        (fun _ N hsf => by
          have h := (hN.strDisj t f N hsf f (Or.inl rfl)).2.2.2.2.2 c w hcw
          rcases hf with rfl | rfl | rfl
          · exact h.2.2 rfl
          · exact h.1 rfl
          · exact h.2.1 rfl) hov]
      exact onrd f hf
    · exfalso
      obtain ⟨g, rest, hg⟩ := Delete.Zw_head V.structs (V.pool t).elem z hz
      have hr := hA.clear t ht b hb z hz
      rw [hg] at hr
      have hbb := hold b0 hb0 b g rest (by simpa [pathApp, rowP] using hr)
      rw [show (⟨.blk b0, []⟩ : Path).overlaps (pathApp (rowP b) z.1) = false from
        overlaps_of_root_ne (by simp [pathApp, rowP]; exact fun e => hbb e.symm)] at hov
      cases hov
  · -- the values
    show rdP m' y.path g = some (s.val y g)
    rw [awayF y g (fun b i e => by subst e; exact hy.elim) (V.notNest_val hN hA.nodup hA.pempty hy) (V.valAt_objOk hy)
      (notT g (Or.inl (V.valAt_name hy))) (by have := hA.val y g hy; simp only [rdP] at this; rw [this]; rfl)]
    exact hA.val y g hy
  · -- free-row tracked Smallstr byte arrays
    obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t po b' hpo hb' f' N hsf
    have hsd := hN.strDisj t f' N hsf f' (Or.inl rfl)
    have ht := hsd.2.2.2.2.2 c w hcw
    exact ⟨vs, (awayF (.row b') f' (fun _ _ e => by cases e) (V.notNest_of_name hsd.1 hsd.2.1) (V.objOk_row b')
      ⟨ht.2.2, ht.1, ht.2.1⟩ (by show (rdP m (rowP b') f').isSome; rw [hvs]; rfl)).trans hvs, hlen⟩
  · -- live-row tracked Smallstr representations
    obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t b' hb' f' N hsf
    have hkeepS : ∀ g, (g = f' ∨ g = Smallstr.cntF f') → (rdP m (rowP b') g).isSome →
        rdP m' (rowP b') g = rdP m (rowP b') g := fun g hg hrd => by
      have hsd := hN.strDisj t f' N hsf g hg
      have ht := hsd.2.2.2.2.2 c w hcw
      exact awayF (.row b') g (fun _ _ e => by cases e) (V.notNest_of_name hsd.1 hsd.2.1) (V.objOk_row b')
        ⟨ht.2.2, ht.1, ht.2.1⟩ hrd
    exact ⟨bs, kk, (hkeepS f' (Or.inl rfl) (by show (rdP m (rowP b') f').isSome; rw [h1]; rfl)).trans h1,
      (hkeepS _ (Or.inr rfl) (by show (rdP m (rowP b') _).isSome; rw [h2]; rfl)).trans h2, hinv, hrepS⟩
  · -- the representations
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · exact ownerAway k o' ho' g (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg)
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
      exact awayF (.row a) g (fun _ _ e => by cases e)
        (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg'))) (V.objOk_row a)
        (notT g (Or.inr ⟨k, Or.inr hg'⟩))
        ((V.spec s k).repReadable (hA.rep k o' ho') _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · exact auxIx k o' r ho' (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx)
  · -- readiness
    subst hx; subst e
    have hS : (V.spec s k).Ready m (rowP b) ((V.ix k).tv _ []) (rowP b) :=
      ((V.ix k).ready_tv _ _ _ _ _).mpr (hA.ready k b hb hno)
    have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
    exact awayF (.row b) g (fun _ _ e => by cases e)
      (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg'))) (V.objOk_row b)
      (notT g (Or.inr ⟨k, Or.inr hg'⟩))
      ((V.spec s k).readyReadable hS _ ⟨rowP b, g, rfl, hg, rfl⟩)
  · -- the arrays
    by_cases e : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simp only [VSch.tupd, and_self, if_true]
      exact hT'
    · simp only [VSch.tupd, if_neg e]
      have hT2 := hA.ary c' w' hcw' o' ho'
      refine ary_keep hT2 hpw (fun w0 hw0 => ?_)
      rcases hW w0 hw0 with ⟨f, hf, rfl⟩ | ⟨b0, hb0, rfl⟩
      · refine ⟨fun f' hf' => ?_, fun b2 hB2 j hj => ⟨obj_fld_idx (V.ownerK_not_elem ho) f b2 j [],
          fun z _ => obj_fld_idx (V.ownerK_not_elem ho) f b2 j z.1⟩⟩
        cases e2 : (fldPath o.path f).overlaps (fldPath o'.path f')
        · rfl
        · exfalso
          have hf2 : f' = Tary.nF c' ∨ f' = Tary.mF c' ∨ f' = Tary.eF c' := by
            rcases hf' with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have htn' := hN.tnames c' w' hcw' f' hf2
          refine V.noclash_of hN.subPref (WS := fun x fx => x = o ∧ fx = f) (RS := fun x fx => x = o' ∧ fx = f')
            (fun _ _ ⟨_, e1⟩ => e1 ▸ V.notNest_of_name (tnN f hf).2.1 (tnN f hf).2.2)
            (fun _ _ ⟨e1, _⟩ => e1 ▸ V.taryOwner_objOk hN hcw ho)
            (fun _ _ ⟨_, e1⟩ => e1 ▸ V.notNest_of_name htn'.1 htn'.2.1)
            (fun _ _ ⟨e1, _⟩ => e1 ▸ V.taryOwner_objOk hN hcw' ho')
            (fun _ _ ⟨e1, e2'⟩ ⟨e3, e4⟩ => by
              subst e1; subst e2'; subst e3
              by_cases hcc : c' = c
              · exact e ⟨hcc, rfl⟩
              · have := hN.tdist c w c' w' hcw hcw' (Ne.symm hcc) _ (ro _ hf)
                rw [e4] at this
                rcases hf' with rfl | rfl | rfl
                · exact this.1 rfl
                · exact this.2.1 rfl
                · exact this.2.2 rfl)
            o f o' f' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (ofp_clash o o' f f' e2)
      · refine ⟨fun f' hf' => ?_, fun b2 hB2 j hj => ⟨?_, fun z _ => ?_⟩⟩
        · have hrd : (readMem m (fldPath o'.path f')).isSome := by
            rcases hf' with rfl | rfl | rfl
            · have := hT2.n; simp only [rdP] at this; rw [this]; rfl
            · have := hT2.max; simp only [rdP] at this; rw [this]; rfl
            · have := hT2.elems; simp only [rdP] at this; rw [this]; rfl
          apply overlaps_of_root_ne
          intro e2
          cases o' with
          | row a => simp [Obj.path, fldPath] at e2; subst e2
                     exact hold _ hb0 _ f' [] (by simpa [fldPath, Obj.path] using hrd) rfl
          | glob a => simp [Obj.path, fldPath] at e2
          | inl r a j =>
            cases r with
            | glob _ => simp [Obj.path, fldPath] at e2
            | ro _ => simp [Obj.path, fldPath] at e2
            | blk a' => simp [Obj.path, fldPath] at e2; subst e2
                        exact hold _ hb0 _ a _ (by simpa [fldPath, Obj.path] using hrd) rfl
          | sub r f0 fs =>
            cases r with
            | glob _ => simp [Obj.path, fldPath] at e2
            | ro _ => simp [Obj.path, fldPath] at e2
            | blk a' => simp [Obj.path, fldPath] at e2; subst e2
                        exact hold _ hb0 _ f0 _ (by simpa [fldPath, Obj.path] using hrd) rfl
          | elem a j => exact V.ownerK_not_elem ho' a j rfl
        · have hne : b2 ≠ b0 := fun e2 => hA.aapart c w c' w' o o' b0 hcw hcw' ho ho'
            (fun h => e ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩) hb0 (e2 ▸ hB2)
          exact overlaps_of_root_ne (by simp [Tary.elemP]; exact fun e2 => hne e2.symm)
        · have hne : b2 ≠ b0 := fun e2 => hA.aapart c w c' w' o o' b0 hcw hcw' ho ho'
            (fun h => e ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩) hb0 (e2 ▸ hB2)
          exact overlaps_of_root_ne (by simp [Tary.elemP, pathApp]; exact fun e2 => hne e2.symm)
  · -- an array with a block has room
    by_cases e : c' = c ∧ o' = o
    · obtain ⟨rfl, rfl⟩ := e
      simp only [VSch.tupd, and_self, if_true] at hb ⊢
      exact hpos b hb
    · simp only [VSch.tupd, if_neg e] at hb ⊢
      exact hA.apos c' w' hcw' o' b ho' hb
  · -- different arrays, different blocks
    have oldlt : ∀ c3 w3 o3 b3, (c3, w3) ∈ V.tarys → V.OwnerK s w3 o3 → s.ablk c3 o3 = some b3 → b3 < m.next := by
      intro c3 w3 o3 b3 h3 ho3 hb3
      have hT3 := hA.ary c3 w3 h3 o3 ho3
      rw [hb3] at hT3
      exact readMem_root_lt hA.fresh (P := Tary.elemP b3 0) rfl ((hT3.arr b3 rfl).1 0 (hA.apos c3 w3 h3 o3 b3 ho3 hb3)).1
    by_cases e1 : c1 = c ∧ o1 = o <;> by_cases e2 : c2 = c ∧ o2 = o
    · exact hne (by rw [e1.1, e1.2, e2.1, e2.2])
    · obtain ⟨rfl, rfl⟩ := e1
      simp only [VSch.tupd, and_self, if_true, if_neg e2] at hb1 hb2
      rcases hB' with hB0 | hnew
      · rw [hB0] at hb1; exact hA.aapart c1 w1 c2 w2 o1 o2 bb h1 h2 ho1 ho2 hne hb1 hb2
      · have := hnew bb hb1; have := oldlt c2 w2 o2 bb h2 ho2 hb2; omega
    · obtain ⟨rfl, rfl⟩ := e2
      simp only [VSch.tupd, and_self, if_true, if_neg e1] at hb1 hb2
      rcases hB' with hB0 | hnew
      · rw [hB0] at hb2; exact hA.aapart c1 w1 c2 w2 o1 o2 bb h1 h2 ho1 ho2 hne hb1 hb2
      · have := hnew bb hb2; have := oldlt c1 w1 o1 bb h1 ho1 hb1; omega
    · simp only [VSch.tupd, if_neg e1, if_neg e2] at hb1 hb2
      exact hA.aapart c1 w1 c2 w2 o1 o2 bb h1 h2 ho1 ho2 hne hb1 hb2
  · -- the indexes' blocks
    have k1 : ∀ k o', V.Owner s k o' → ∀ w, (V.ix k).aux m' o'.path w ↔ (V.ix k).aux m o'.path w := by
      intro k o' ho' w
      have := (V.spec s k).auxReads (m := m) (m' := m') (o := o'.path) (fun r ⟨x, g, hx, hg, e⟩ => by
        subst hx; subst e; exact ownerAway k o' ho' g (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg)) w
      rw [(V.ix k).aux_eq] at this
      exact this
    exact hA.apart k o1 k' o2 h1 h2 hne w0 ((k1 k o1 h1 w0).mp a1) ((k1 k' o2 h2 w0).mp a2)

/-- **Reserving room in an array, on the database**: the call returns with room for at least `n`
rows, or traps exactly when the allocator refuses. -/
theorem ary_absReserve (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs)) (hz : Tpool.ZOk c V.structs p)
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ k nm, callAt p d m (c.fn "AbsReserve") (argsV c o.path ++ [.u32 n]) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false) ∨
    ∃ m' B' mx', callAt p d m (c.fn "AbsReserve") (argsV c o.path ++ [.u32 n]) = .ok (m', none) ∧
      n.toNat ≤ mx' ∧ V.AbsF m' (V.tupd s c o (s.ary c o) B' mx') F := by
  rcases Tary.absReserve_spec hlk hz hown (hA.ary c w hcw o ho) hA.fresh n hn d with
    ⟨k, nm, hc, hg, -⟩ | ⟨m', B', mx', hc, hT', hnmx, hmx, hpw, hf', heq, hB'⟩
  · exact Or.inl ⟨k, nm, hc, hg⟩
  refine Or.inr ⟨m', B', mx', hc, hnmx, ary_op hN hA hcw ho hT' hpw hf' hB' (fun b' hb' => ?_)⟩
  by_cases hle : n.toNat ≤ s.amax c o
  · obtain ⟨-, rfl, rfl⟩ := heq hle
    exact hA.apos c w hcw o b' ho hb'
  · omega

/-- **Appending a row to an array, on the database**: a zero row at the end; the call returns a
pointer to it, or traps exactly when the allocator refuses. -/
theorem ary_alloc (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Alloc") = .ok (Tary.allocDef c V.structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Tary.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs)) (hz : Tpool.ZOk c V.structs p)
    (hlen : (s.ary c o).length < 2 ^ 29) (d : Nat) :
    (∃ k nm, callAt p (d + 2) m (c.fn "Alloc") (argsV c o.path) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false) ∨
    ∃ m' B' mx', callAt p (d + 2) m (c.fn "Alloc") (argsV c o.path) =
        .ok (m', some (Tary.atV B' (s.ary c o).length)) ∧
      V.AbsF m' (V.tupd s c o (s.ary c o ++ [Tary.zrow c V.structs]) B' mx') F := by
  rcases Tary.alloc_spec hlk hlkR hlkA hz hown (hA.ary c w hcw o ho) hA.fresh hlen d with
    ⟨k, nm, hc, hg, -⟩ | ⟨m', B', mx', hc, hT', hpw, hf', hmx, -, hB'⟩
  · exact Or.inl ⟨k, nm, hc, hg⟩
  refine Or.inr ⟨m', B', mx', hc, ary_op hN hA hcw ho hT' hpw hf' hB' (fun b' _ => ?_)⟩
  have := hT'.le; simp at this; omega

/-- **Appending a row into reserved room (`(s.ary c o).length < s.amax c o`), on the database**:
never traps, does not allocate, keeps `s.ablk c o` and `s.amax c o` unchanged, appends `Tary.zrow`,
and returns a pointer to the new element at index `(s.ary c o).length`. -/
theorem ary_alloc_room (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Alloc") = .ok (Tary.allocDef c V.structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Tary.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs)) (hz : Tpool.ZOk c V.structs p)
    (hlen : (s.ary c o).length < 2 ^ 29) (hroom : (s.ary c o).length < s.amax c o) (d : Nat) :
    ∃ m', callAt p (d + 2) m (c.fn "Alloc") (argsV c o.path) =
        .ok (m', some (Tary.atV (s.ablk c o) (s.ary c o).length)) ∧
      V.AbsF m' (V.tupd s c o (s.ary c o ++ [Tary.zrow c V.structs]) (s.ablk c o) (s.amax c o)) F := by
  obtain ⟨m', hc, hT', hpw, hf'⟩ :=
    Tary.alloc_room hlk hlkR hlkA hz hown (hA.ary c w hcw o ho) hA.fresh hlen hroom d
  exact ⟨m', hc, ary_op hN hA hcw ho hT' hpw hf' (Or.inl rfl) (fun b' hb' => hA.apos c w hcw o b' ho hb')⟩

/-- **Dropping the last row of an owned array (`RemoveLast`), on the database**: the array's list
becomes `(s.ary c o).dropLast`, while `s.ablk c o` and `s.amax c o` stay unchanged. -/
theorem ary_removeLast (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (Tary.removeLastDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o.path) = .ok (m', none) ∧
      V.AbsF m' (V.tupd s c o (s.ary c o).dropLast (s.ablk c o) (s.amax c o)) F := by
  obtain ⟨m', hc, hT', hpw⟩ := Tary.removeLast_spec hlk hown (hA.ary c w hcw o ho) d
  have hpw' : PWrites (Tary.opW c m o.path) m m' :=
    ⟨hpw.1, fun r hr hs => hpw.2 r (fun w0 hw0 => hr w0 (by subst hw0; exact Or.inr (Or.inl rfl))) hs⟩
  have hf' : m'.Fresh := (callAt_fresh hc).2 hA.fresh
  exact ⟨m', hc, ary_op hN hA hcw ho hT' hpw' hf' (Or.inl rfl) (fun b' hb' => hA.apos c w hcw o b' ho hb')⟩

/-- **Emptying an owned array (`RemoveAll`), on the database**: the array's list becomes `[]`, while
`s.ablk c o` and `s.amax c o` stay unchanged so a later append into reserved room does not reallocate. -/
theorem ary_removeAll (hN : V.NamesOk) (hA : V.AbsF m s F) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (Tary.removeAllDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveAll") (argsV c o.path) = .ok (m', none) ∧
      V.AbsF m' (V.tupd s c o [] (s.ablk c o) (s.amax c o)) F := by
  obtain ⟨hc, hT', hpw⟩ := Tary.removeAll_spec hlk hown (hA.ary c w hcw o ho) d
  have hpw' : PWrites (Tary.opW c m o.path) m _ :=
    ⟨hpw.1, fun r hr hs => hpw.2 r (fun w0 hw0 => hr w0 (by subst hw0; exact Or.inr (Or.inl rfl))) hs⟩
  have hf' : (wrP m o.path (Tary.nF c) (.u32 (UInt32.ofNat 0))).Fresh := (callAt_fresh hc).2 hA.fresh
  exact ⟨_, hc, ary_op hN hA hcw ho hT' hpw' hf' (Or.inl rfl) (fun b' hb' => hA.apos c w hcw o b' ho hb')⟩

/-- Every non-empty array in a `V.Abs` database has a backing block (`s.ablk c o = some b`). -/
theorem ary_some_of_lt {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) {i : Nat} (hi : i < (s.ary c o).length) :
    ∃ b, s.ablk c o = some b := by
  obtain ⟨_, hAF⟩ := hA
  exact (hAF.ary c w hcw o ho).some_of_lt hi

/-- In a `V.Abs` database, `(s.ary c o).length ≤ s.amax c o ≤ 2 ^ 30`. -/
theorem ary_le_amax {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) :
    (s.ary c o).length ≤ s.amax c o ∧ s.amax c o ≤ 2 ^ 30 := by
  obtain ⟨_, hAF⟩ := hA
  exact ⟨(hAF.ary c w hcw o ho).le, (hAF.ary c w hcw o ho).bound⟩

namespace VSch

variable (V : VSch p)

/-- **The empty database** with arbitrary per-object zero values `rz : Obj → Ident → Value`
(covering root fields, root inline-array element fields, and root embedded-struct fields):
no rows, no free rows, every index and array empty with its zero room. -/
def emptyAt (rz : Obj → Ident → Value) : State V.np V.ni where
  live _ _ := []
  free _ _ := []
  val := rz
  ix _ _ := []
  cap k _ := (V.ix k).roomZ
  ary _ _ := []
  ablk _ _ := none
  amax _ _ := 0

/-- **The empty database** (root-field shorthand for `emptyAt`): no rows, no free rows,
the root's values `rz`, every index and array empty with its zero room. -/
abbrev empty (rz : Ident → Value) : State V.np V.ni :=
  V.emptyAt (fun y f => if y = .glob V.g then rz f else .null)

theorem allLiveFuel_emptyAt (rz : Obj → Ident → Value) : ∀ fuel t, V.allLiveFuel (V.emptyAt rz).live fuel t = []
  | 0, _ => rfl
  | fuel + 1, t => by
    unfold allLiveFuel
    cases V.poolOwn t with
    | root => rfl
    | rootInl _ n =>
      have : ∀ l : List Nat, (l.flatMap fun _ => ([] : List Nat)) = [] := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]
      exact this (List.range n)
    | rootSub _ _ => rfl
    | rows pt => simp [allLiveFuel_emptyAt rz fuel pt]
    | inl pt f n => simp [allLiveFuel_emptyAt rz fuel pt]
    | sub pt f fs => simp [allLiveFuel_emptyAt rz fuel pt]

@[simp] theorem allLive_emptyAt (rz : Obj → Ident → Value) (t : Fin V.np) : V.allLive (V.emptyAt rz) t = [] :=
  V.allLiveFuel_emptyAt rz (t.val + 1) t

theorem allLiveFuel_empty (rz : Ident → Value) : ∀ fuel t, V.allLiveFuel (V.empty rz).live fuel t = [] :=
  V.allLiveFuel_emptyAt _

@[simp] theorem allLive_empty (rz : Ident → Value) (t : Fin V.np) : V.allLive (V.empty rz) t = [] :=
  V.allLive_emptyAt _ t

end VSch

/-- **A memory with the root's zeros holds the empty database** (general per-object form,
covering root fields, root inline-array element fields, and root embedded-struct fields). -/
theorem abs_initAt (m : Mem) (hf : m.Fresh) (rz : Obj → Ident → Value)
    (hfree : ∀ t o, V.OwnerK (V.emptyAt rz) (V.poolOwn t) o → rdP m o.path (Tpool.freeF (V.pool t)) = some .null)
    (hval : ∀ y f, V.ValAt (V.emptyAt rz) y f → rdP m y.path f = some (rz y f))
    (hoz : ∀ k o, V.Owner (V.emptyAt rz) k o → ∀ x ∈ (V.ix k).oz, rdP m o.path x.1 = some x.2)
    (htz : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK (V.emptyAt rz) w o →
      ∀ x ∈ Empty.taryZ c, rdP m o.path x.1 = some x.2.val) :
    V.Abs m (V.emptyAt rz) := by
  have hpool : ∀ t o, V.OwnerK (V.emptyAt rz) (V.poolOwn t) o → Tpool.PoolRep (V.pool t) V.structs m o.path [] [] :=
    fun t o ho => by
      refine ⟨by simpa [Tpool.encR] using hfree t o ho, rfl, ?_, by simp, ?_, ?_, hf⟩
      · intro b h; cases h
      · intro b h; simp at h
      · intro b h; simp at h
  refine ⟨fun _ _ => [], ?_⟩
  refine
    { fresh := hf
      pool := hpool
      pempty := fun _ _ _ => ⟨rfl, rfl⟩
      freeN := fun _ _ => rfl
      clear := fun _ _ b hb => by simp at hb
      nodup := by
        have hnil : ∀ {α : Type} (l : List α), (l.flatMap fun _ => ([] : List Nat)) = [] := fun l => by
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        show ((List.finRange V.np).flatMap fun t =>
          (V.ownersOf (V.emptyAt rz) (V.poolOwn t)).flatMap fun _ => ([] : List Nat) ++ []).Nodup
        simp only [List.append_nil, hnil]; exact List.nodup_nil
      val := fun y f hy => hval y f hy
      sbytes := fun _ _ _ _ h => by cases h
      sval := fun _ _ hb => by simp at hb
      rep := fun k o ho => (V.ix k).repZero _ m _ (hoz k o ho)
      empty := fun _ _ _ => rfl
      live := fun _ _ _ h => by cases h
      uniq := fun _ _ _ _ h => by cases h
      ready := fun _ _ hb => by simp at hb
      room := fun k o ho => (V.ix k).roomZero m _ (hoz k o ho)
      iblk := fun k o ho => (V.ix k).blkZero m _ (hoz k o ho)
      ary := fun c w hcw o ho => Empty.Tary.rep_zero (fun x hx => htz c w hcw o ho x hx)
      apos := fun _ _ _ _ _ _ h => by cases h
      aapart := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h
      apart := fun k o _ _ ho _ _ w a1 _ => (V.ix k).auxZero m _ (hoz k o ho) w a1 }

/-- **A memory with the root's zeros holds the empty database** (root-field form for schemas
with no root inline-array or root embedded-struct value fields). -/
theorem abs_init (m : Mem) (hf : m.Fresh) (rz : Ident → Value)
    (hfree : ∀ t o, V.OwnerK (V.empty rz) (V.poolOwn t) o → rdP m o.path (Tpool.freeF (V.pool t)) = some .null)
    (hroot : ∀ f ∈ V.rootVals, rdP m V.gP f = some (rz f))
    (hoz : ∀ k o, V.Owner (V.empty rz) k o → ∀ x ∈ (V.ix k).oz, rdP m o.path x.1 = some x.2)
    (htz : ∀ c w, (c, w) ∈ V.tarys → ∀ o, V.OwnerK (V.empty rz) w o →
      ∀ x ∈ Empty.taryZ c, rdP m o.path x.1 = some x.2.val)
    (hri : ∀ a n, (a, n) ∈ V.rootInls → V.rootInlVals a = [] := by intro _ _ _; rfl)
    (hrs : ∀ p ∈ V.rootSubs, V.rootSubVals p = [] := by intro _ _; rfl) :
    V.Abs m (V.empty rz) := by
  refine abs_initAt m hf _ hfree (fun y f hy => ?_) hoz htz
  match y, hy with
  | .glob _, ⟨rfl, hf'⟩ => simp only [if_true]; exact hroot f hf'
  | .inl (.glob _) a _, ⟨rfl, n, hn, _, hf'⟩ => rw [hri a n hn] at hf'; cases hf'
  | .sub (.glob _) f1 fs, ⟨rfl, hp, hf'⟩ => rw [hrs (f1 :: fs) hp] at hf'; cases hf'
  | .row _, ⟨_, h, _⟩ => simp at h
  | .inl (.blk _) _ _, ⟨_, h, _⟩ => simp at h
  | .sub (.blk _) _ _, ⟨_, h, _⟩ => simp at h

section rules

variable {q : Program} {T : Nat → Prop} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop} {as : List Stmt}

/-- **Finding element `i`**: `qFind(i)` returns a pointer to it, in the array's block. -/
theorem tary_qfind {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path) (hlk : lookupFun p (c.fn "qFind") = .ok (Tary.qFindDef c)) (i : UInt32)
    (hi : i.toNat < (s.ary c o).length) (d : Nat) :
    V.VRead d s (c.fn "qFind") (argsV c o.path ++ [.u32 i]) (· = Tary.atV (s.ablk c o) i.toNat) :=
  fun m ⟨_, hA⟩ => ⟨_, Tary.qFind_spec hlk hown (hA.ary c w hcw o ho) i hi d, rfl⟩

/-- **`qFind(i)` as a direct `callAt` equation on `V.Abs`.** -/
theorem tary_qfind_callAt {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "qFind") = .ok (Tary.qFindDef c)) (i : UInt32)
    (hi : i.toNat < (s.ary c o).length) (d : Nat) :
    callAt p d m (c.fn "qFind") (argsV c o.path ++ [.u32 i]) =
      .ok (m, some (Tary.atV (s.ablk c o) i.toNat)) :=
  let ⟨_, hAF⟩ := hA
  Tary.qFind_spec hlk hown (hAF.ary c w hcw o ho) i hi d

/-- **Reading an array's count via `<Owner>_<fld>_N()`.** -/
theorem tary_n {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path) (hlk : lookupFun p (c.fn "N") = .ok (Tary.nDef c)) (d : Nat) :
    V.VRead d s (c.fn "N") (argsV c o.path) (· = .u32 (UInt32.ofNat (s.ary c o).length)) :=
  fun m ⟨_, hA⟩ => ⟨_, Tary.n_spec hlk hown (hA.ary c w hcw o ho) d, rfl⟩

/-- **`N()` as a direct `callAt` equation on `V.Abs`.** -/
theorem tary_n_callAt {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "N") = .ok (Tary.nDef c)) (d : Nat) :
    callAt p d m (c.fn "N") (argsV c o.path) = .ok (m, some (.u32 (UInt32.ofNat (s.ary c o).length))) :=
  let ⟨_, hAF⟩ := hA
  Tary.n_spec hlk hown (hAF.ary c w hcw o ho) d

/-- **`RemoveLast()` lifted to `V.Abs`.** -/
theorem ary_removeLast_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (Tary.removeLastDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o.path) = .ok (m', none) ∧
      V.Abs m' (V.tupd s c o (s.ary c o).dropLast (s.ablk c o) (s.amax c o)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ary_removeLast hN hAF hcw ho hown hlk d
  exact ⟨m', hc, F, hAF'⟩

/-- **`RemoveAll()` lifted to `V.Abs`.** -/
theorem ary_removeAll_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (Tary.removeAllDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveAll") (argsV c o.path) = .ok (m', none) ∧
      V.Abs m' (V.tupd s c o [] (s.ablk c o) (s.amax c o)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ary_removeAll hN hAF hcw ho hown hlk d
  exact ⟨m', hc, F, hAF'⟩

/-- **`Alloc()` into reserved room (`(s.ary c o).length < s.amax c o`), lifted to `V.Abs`.** -/
theorem ary_alloc_room_callAt (hN : V.NamesOk) {m : Mem} (hA : V.Abs m s) {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Alloc") = .ok (Tary.allocDef c V.structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Tary.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs)) (hz : Tpool.ZOk c V.structs p)
    (hlen : (s.ary c o).length < 2 ^ 29) (hroom : (s.ary c o).length < s.amax c o) (d : Nat) :
    ∃ m', callAt p (d + 2) m (c.fn "Alloc") (argsV c o.path) =
        .ok (m', some (Tary.atV (s.ablk c o) (s.ary c o).length)) ∧
      V.Abs m' (V.tupd s c o (s.ary c o ++ [Tary.zrow c V.structs]) (s.ablk c o) (s.amax c o)) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hAF'⟩ := ary_alloc_room hN hAF hcw ho hown hlk hlkR hlkA hz hlen hroom d
  exact ⟨m', hc, F, hAF'⟩

/-- **Stepping `<Owner>_<fld>_RemoveLast` inside `V.VEx`.** -/
theorem vex_ary_removeLast (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (Tary.removeLastDef c)) {args : List Expr}
    (hargs : V.VArgs s loc args (argsV c o.path))
    (hk : V.VEx q (cl q (d + 1)) as (V.tupd s c o (s.ary c o).dropLast (s.ablk c o) (s.amax c o)) loc Q T) :
    V.VEx q (cl q (d + 1)) (.call none (c.fn "RemoveLast") args :: as) s loc Q T := by
  intro m hA
  obtain ⟨m', hc, hA'⟩ := ary_removeLast_callAt hN hA hcw ho hown hlk d
  exact vex_step (x_call_none (hargs m hA) (callAt_extOf hE hc)) (callAt_io V.hf hc) hA' hk

/-- **Stepping `<Owner>_<fld>_RemoveAll` inside `V.VEx`.** -/
theorem vex_ary_removeAll (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (Tary.removeAllDef c)) {args : List Expr}
    (hargs : V.VArgs s loc args (argsV c o.path))
    (hk : V.VEx q (cl q (d + 1)) as (V.tupd s c o [] (s.ablk c o) (s.amax c o)) loc Q T) :
    V.VEx q (cl q (d + 1)) (.call none (c.fn "RemoveAll") args :: as) s loc Q T := by
  intro m hA
  obtain ⟨m', hc, hA'⟩ := ary_removeAll_callAt hN hA hcw ho hown hlk d
  exact vex_step (x_call_none (hargs m hA) (callAt_extOf hE hc)) (callAt_io V.hf hc) hA' hk

/-- **Stepping `<Owner>_<fld>_Alloc` into reserved room inside `V.VEx` (trap-free).** -/
theorem vex_ary_alloc_room (hN : V.NamesOk) (hE : ExtOf p q) {d : Nat} {c : FieldCtx} {w : Own V.np}
    (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o) (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Alloc") = .ok (Tary.allocDef c V.structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Tary.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs)) (hz : Tpool.ZOk c V.structs p)
    (hlen : (s.ary c o).length < 2 ^ 29) (hroom : (s.ary c o).length < s.amax c o)
    {x : Ident} (hx : (loc.get? x).isSome) {args : List Expr}
    (hargs : V.VArgs s loc args (argsV c o.path))
    (hk : V.VEx q (cl q (d + 3)) as
      (V.tupd s c o (s.ary c o ++ [Tary.zrow c V.structs]) (s.ablk c o) (s.amax c o))
      (loc.set x (Tary.atV (s.ablk c o) (s.ary c o).length)) Q T) :
    V.VEx q (cl q (d + 3)) (.call (some x) (c.fn "Alloc") args :: as) s loc Q T := by
  intro m hA
  obtain ⟨m', hc, hA'⟩ := ary_alloc_room_callAt hN hA hcw ho hown hlk hlkR hlkA hz hlen hroom d
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hx
  exact vex_step (x_call_some hv0 (hargs m hA) (callAt_extOf hE hc)) (callAt_io V.hf hc) hA' hk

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
    (he : V.VEval s loc e v) (hk : V.VEx q cc as (V.tset s c o i f v) loc Q T) :
    V.VEx q cc (.assign (.fld (.deref x) f) e :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  have hT := hA.ary c w hcw o ho
  rw [hB] at hT
  have hmx : i < s.amax c o := Nat.lt_of_lt_of_le hi hT.le
  obtain ⟨e0, v0, hw0⟩ := hf
  obtain ⟨w0, hw0'⟩ := Option.isSome_iff_exists.mp (((hT.arr b rfl).1 i hmx).2 _ hw0)
  exact vex_step (x_set_pq hx hw0' (he m ⟨F, hA⟩)) (wrP_io _ _ _ _) ⟨F, ary_write hN hA hcw ho hB hi ⟨e0, v0, hw0⟩ hz v⟩ hk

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
