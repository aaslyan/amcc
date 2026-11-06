import Amcc.View.Alloc
import Amcc.Gen.UnxrefOff

/-!
# Giving a row back to its pool, on the database

`<Pool>_Delete(row)` on a row of a flat pool that is in no index and owns
only empty ones: `Unxref` finds no flag set and writes `NULL` to the row's
`via`s (`Xref.unxref_off`), then the row goes on the free list. On the
database (`pool_delete`): the row leaves the pool's live rows and the free
count grows by one; nothing else changes.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP Zw Clearable PoolRep ZOk NextIn freeF nextF)

namespace VSch

variable {p : Program} (V : VSch p)

/-- The database after row `b` of pool `t` goes back to it. -/
def dealloc (s : State V.np V.ni) (t : Fin V.np) (b : Nat) : State V.np V.ni :=
  { s with live := fun t' => if t' = t then (s.live t).erase b else s.live t',
           free := fun t' => if t' = t then b :: s.free t else s.free t' }

end VSch

section frame

variable {p : Program} {V : VSch p} {m m' : Mem} {s : State V.np V.ni} {F : Fin V.np → List Nat}

/-- **The frame of a row's return**: writes inside the row and to its pool's
head keep every other part; with the pool's new representation, memory holds
the database without the row. -/
theorem dealloc_frame (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {b : Nat}
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hb : b ∈ s.live t) (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    {W : Path → Prop} (hw : PWrites W m m') (hW : ∀ w, W w → w.root = .blk b ∨ w = fldPath V.gP (freeF (V.pool t)))
    (hf' : m'.Fresh) (hpool : PoolRep (V.pool t) V.structs m' V.gP (b :: F t) ((s.live t).erase b)) :
    V.AbsF m' (V.dealloc s t b) (fun t' => if t' = t then b :: F t else F t') := by
  have away : ∀ r, r.root ≠ .blk b → r.overlaps (fldPath V.gP (freeF (V.pool t))) = false →
      (readMem m r).isSome → readMem m' r = readMem m r := fun r h1 h2 h3 =>
    hw.2 r (fun w hww => by
      rcases hW w hww with e | rfl
      · exact overlaps_of_root_ne (by rw [e]; exact h1.symm)
      · rw [overlaps_symm]; exact h2) h3
  have hlive' : ∀ t' x, x ∈ (V.dealloc s t b).live t' ↔ x ∈ s.live t' ∧ ¬ (t' = t ∧ x = b) := by
    intro t' x
    simp only [VSch.dealloc]
    by_cases e : t' = t
    · subst e
      have hnd : (s.live t').Nodup := (List.nodup_append.mp
        (nodup_of_flatMap (f := fun t => F t ++ s.live t) (List.mem_finRange t') hA.nodup)).2.1
      simp only [if_pos rfl, true_and]
      exact ⟨fun h => ⟨List.mem_of_mem_erase h, fun e => by subst e; exact (List.Nodup.not_mem_erase hnd) h⟩,
        fun ⟨h1, h2⟩ => (List.mem_erase_of_ne h2).mpr h1⟩
    · simp [e]
  have hbt : ∀ t', b ∈ s.live t' → t' = t := fun t' h => V.live_apart hA.nodup h hb
  have notb : ∀ t' x, x ∈ (V.dealloc s t b).live t' → x ≠ b := fun t' x h e => by
    subst e; obtain ⟨h1, h2⟩ := (hlive' t' x).mp h; exact h2 ⟨hbt t' h1, rfl⟩
  have owner_d : ∀ k o, V.Owner (V.dealloc s t b) k o → V.Owner s k o ∧ ¬ OfRow b o := by
    intro k o ho
    unfold VSch.Owner at ho ⊢
    cases hk : V.own k <;> rw [hk] at ho
    · exact ⟨ho, by subst ho; simp [OfRow]⟩
    · obtain ⟨b', hb', rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, rfl⟩, notb _ _ hb'⟩
    · obtain ⟨b', hb', i, hi, rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, i, hi, rfl⟩, notb _ _ hb'⟩
  have ownerK_d : ∀ w o, V.OwnerK (V.dealloc s t b) w o → V.OwnerK s w o ∧ ¬ OfRow b o := by
    intro w o ho
    unfold VSch.OwnerK at ho ⊢
    cases w with
    | root => exact ⟨ho, by subst ho; simp [OfRow]⟩
    | rows t' =>
      obtain ⟨b', hb', rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, rfl⟩, notb _ _ hb'⟩
    | inl t' f n =>
      obtain ⟨b', hb', i, hi, rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, i, hi, rfl⟩, notb _ _ hb'⟩
  have ownK_root : ∀ w o, V.OwnerK s w o → ¬ OfRow b o → o.path.root ≠ .blk b := by
    intro w o ho hob e
    unfold VSch.OwnerK at ho
    cases w with
    | root => subst ho; simp [Obj.path] at e
    | rows t' => obtain ⟨b', -, rfl⟩ := ho; simp [Obj.path] at e; subst e; exact hob rfl
    | inl t' f n => obtain ⟨b', -, i, -, rfl⟩ := ho; simp [Obj.path] at e; subst e; exact hob rfl
  -- a field of an object that is not the row's, read away from the writes
  have awayF : ∀ (y : Obj) (g : Ident), y.path.root ≠ .blk b → (y = .glob V.g → g ≠ freeF (V.pool t)) →
      (∀ a i, y ≠ .inl (.glob V.g) a i) → (readMem m (fldPath y.path g)).isSome →
      rdP m' y.path g = rdP m y.path g := by
    intro y g h1 h3 h4 h5
    refine away _ (by simpa [fldPath] using h1) ?_ h5
    cases y with
    | glob g' =>
      by_cases e : g' = V.g
      · subst e; exact fldPath_ne_disjoint (h3 rfl)
      · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
    | row a => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
    | elem a i => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
    | inl r a i =>
      cases r with
      | blk a' => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | ro _ => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | glob g' =>
        by_cases e : g' = V.g
        · subst e; exact absurd rfl (h4 a i)
        · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
  have own_root : ∀ k o, V.Owner s k o → ¬ OfRow b o → o.path.root ≠ .blk b := by
    intro k o ho hob e
    rcases V.owner_root ho with e' | ⟨t', b', hb', e'⟩
    · rw [e'] at e; cases e
    · rw [e'] at e; cases e
      unfold VSch.Owner at ho
      cases hk : V.own k <;> rw [hk] at ho
      · subst ho; simp [Obj.path] at e'
      · obtain ⟨b'', -, rfl⟩ := ho; simp [Obj.path] at e'; subst e'; exact hob rfl
      · obtain ⟨b'', -, i, -, rfl⟩ := ho; simp [Obj.path] at e'; subst e'; exact hob rfl
  have own_names : ∀ (k : Fin V.ni) (o : Obj) (g : Ident), g ∈ (V.ix k).on → (o = .glob V.g → g ≠ freeF (V.pool t)) :=
    fun k o g hg _ e => hN.free k t (e ▸ hg)
  have aux_away : ∀ k o w, V.Owner s k o → (V.ix k).aux m o.path w → readMem m' w = readMem m w := by
    intro k o w ho hw'
    obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o ho) _ (by rw [(V.ix k).aux_eq]; exact hw')
    have hbb : b' ≠ b := fun e => by
      subst e
      obtain ⟨z, hz, hz1⟩ := hn
      have hr := hA.clear t hflat b' hb z hz
      rw [hz1] at hr
      exact fld_not_elemarr' hvs hp (x := rowP b') (f := nextF (V.pool t)) (by simpa [pathApp, fldPath] using hr)
        (fun i st h => by simp [rowP] at h) rfl
    exact away _ (by simpa using hbb) (overlaps_of_root_ne (by simp [fldPath, VSch.gP])) (by rw [hvs]; rfl)
  have rep_old : ∀ k o, V.Owner s k o → ¬ OfRow b o → (V.spec s k).Rep m' o.path (V.viewOf s k o) := by
    intro k o ho hob
    have h0 := hA.rep k o ho
    refine (V.spec s k).repReads h0 (fun r hr => ?_)
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · exact awayF o g (own_root k o ho hob) (own_names k o g (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg))
        (V.owner_not_inl_glob ho) ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      have hab : a ≠ b := fun e => hout k o (e ▸ ha)
      exact awayF (.row a) g (by simpa [Obj.path] using hab) (fun e => by cases e) (fun _ _ e => by cases e)
        ((V.spec s k).repReadable h0 _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · exact aux_away k o r ho (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx)
  have aux_old : ∀ k o, V.Owner s k o → ¬ OfRow b o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho hob w
    have h0 := hA.rep k o ho
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path) (fun r ⟨x, g, hx, hg, e⟩ => by
      subst hx; subst e
      exact awayF o g (own_root k o ho hob) (own_names k o g (by rw [← (V.ix k).on_eq (V.key s k)]; exact hg))
        (V.owner_not_inl_glob ho) ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))) w
    rw [(V.ix k).aux_eq] at this
    exact this
  refine
    { fresh := hf'
      pool := fun t' => ?_
      freeN := fun t' => ?_
      clear := fun t' ht' b' hb' => ?_
      nodup := ?_
      val := fun y f hy => ?_
      rep := fun k o ho => ?_
      empty := fun k o hno => ?_
      live := fun k o b' hb' => (hlive' _ b').mpr ⟨hA.live k o b' hb', fun ⟨_, e⟩ => hout k o (e ▸ hb')⟩
      uniq := hA.uniq
      ready := fun k b' hb' hno => ?_
      room := fun k o ho => ?_
      ary := fun c w hcw o ho => ?_
      apos := fun c w hcw o bb ho hb => hA.apos c w hcw o bb (ownerK_d w o ho).1 hb
      aapart := fun c w c' w' o o' bb hcw hcw' ho ho' hne hb1 => ?_
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · -- the pools
    by_cases e : t' = t
    · subst e; simpa [VSch.dealloc] using hpool
    · simp only [VSch.dealloc, e, if_false]
      refine pool_keepW (hA.pool t') hw hf' (fun w hww => ?_) (fun w hww b' hb' => ?_)
      · rcases hW w hww with e' | rfl
        · exact overlaps_of_root_ne (by rw [e']; simp [fldPath, VSch.gP])
        · exact fldPath_ne_disjoint (hZ.free t t' (fun e'' => e e''.symm))
      · rcases hW w hww with e' | rfl
        · rw [e']; intro e''
          have : b = b' := by simpa using e''
          subst this
          exact V.live_not_free hA.nodup hb hb'
        · simp [fldPath, VSch.gP]
  · -- the free counts
    by_cases e : t' = t
    · subst e; simp [VSch.dealloc, hA.freeN t']
    · simp [VSch.dealloc, e, hA.freeN t']
  · -- every live row can be cleared
    intro z hz
    have ⟨hb0, hne⟩ := (hlive' t' b').mp hb'
    have hbb : b' ≠ b := notb t' b' hb'
    have hr0 := hA.clear t' ht' b' hb0 z hz
    rw [away _ (by simpa [pathApp, rowP] using hbb) (overlaps_of_root_ne (by simp [pathApp, rowP, fldPath, VSch.gP])) hr0]
    exact hr0
  · -- no row twice
    have hp : ((List.finRange V.np).flatMap fun t' =>
        (if t' = t then b :: F t else F t') ++ (V.dealloc s t b).live t').Perm
        ((List.finRange V.np).flatMap fun t' => F t' ++ s.live t') :=
      nodup_perm_flatMap (fun t' => by
        by_cases e : t' = t
        · subst e
          simp only [VSch.dealloc, if_pos rfl]
          exact List.perm_middle.symm.trans (List.Perm.append_left _ (List.perm_cons_erase hb).symm)
        · simp only [VSch.dealloc, e, if_false]; exact .refl _) _
    exact hp.nodup_iff.mpr hA.nodup
  · -- the values
    have hy0 : V.ValAt s y f ∧ y.path.root ≠ .blk b := by
      match y, hy with
      | .glob _, hy => exact ⟨hy, by simp [Obj.path]⟩
      | .row b', ⟨t'', hb'', hf''⟩ =>
        exact ⟨⟨t'', ((hlive' _ _).mp hb'').1, hf''⟩, by simpa [Obj.path] using notb _ _ hb''⟩
      | .inl (.blk b') a i, ⟨t'', hb'', n, hn', hi, hf''⟩ =>
        exact ⟨⟨t'', ((hlive' _ _).mp hb'').1, n, hn', hi, hf''⟩, by simpa [Obj.path] using notb _ _ hb''⟩
    have hv := hA.val y f hy0.1
    show rdP m' y.path f = some (s.val y f)
    rw [← hv]
    exact awayF y f hy0.2 (fun e => by subst e; exact fun e' => hN.freeV t (e' ▸ hy0.1.2))
      (fun a i e => by subst e; exact hy0.1.elim) (by simp only [rdP] at hv; rw [hv]; rfl)
  · -- the representations
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    exact rep_old k o ho0 hob
  · -- empty at a non-owner
    by_cases ho : V.Owner s k o
    · by_cases hob : OfRow b o
      · exact hown0 k o hob
      · exfalso; apply hno
        unfold VSch.Owner at ho ⊢
        cases hk : V.own k <;> rw [hk] at ho
        · exact ho
        · obtain ⟨b', hb', rfl⟩ := ho
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, rfl⟩
        · obtain ⟨b', hb', i, hi, rfl⟩ := ho
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, i, hi, rfl⟩
    · exact hA.empty k o ho
  · -- readiness
    have hb0 : b' ∈ s.live (V.elem k) := ((hlive' _ _).mp hb').1
    have hbb : b' ≠ b := notb _ _ hb'
    have h0 := hA.ready k b' hb0 hno
    refine (V.ix k).rready_reads _ m m' _ h0 (fun r ⟨x, g, hx, hg, e'⟩ => ?_)
    subst hx; subst e'
    have hS : (V.spec s k).Ready m (rowP b') ((V.ix k).tv _ []) (rowP b') := ((V.ix k).ready_tv _ _ _ _ _).mpr h0
    exact awayF (.row b') g (by simpa [Obj.path] using hbb) (fun e => by cases e) (fun _ _ e => by cases e)
      ((V.spec s k).readyReadable hS _ ⟨rowP b', g, rfl, hg, rfl⟩)
  · -- the rooms
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    rw [(V.ix k).room_reads m m' o.path (fun f hf => awayF o f (own_root k o ho0 hob) (own_names k o f hf)
      (V.owner_not_inl_glob ho0) ((V.spec s k).repReadable (hA.rep k o ho0) _
        (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
    exact hA.room k o ho0
  · -- the arrays
    obtain ⟨ho0, hob⟩ := ownerK_d w o ho
    have hT := hA.ary c w hcw o ho0
    have tn := hN.tnames c w hcw
    refine ary_keep hT hw (fun w0 hw0 => ⟨fun f hf => ?_, fun b' hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
    · rcases hW w0 hw0 with e | rfl
      · exact overlaps_of_root_ne (by rw [e]; simp [fldPath]; exact fun e' => ownK_root w o ho0 hob e'.symm)
      · rcases V.owner_root' ho0 with e | ⟨t', b'', hb'', e⟩
        · have : o = .glob V.g := by
            unfold VSch.OwnerK at ho0
            cases w with
            | root => exact ho0
            | rows _ => obtain ⟨_, _, rfl⟩ := ho0; simp [Obj.path] at e
            | inl _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := ho0; simp [Obj.path] at e
          subst this
          exact fldPath_ne_disjoint (fun e' => (tn f hf).2.2.2.2 t e'.symm)
        · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, e])
    · rcases hW w0 hw0 with e | rfl
      · have hbb : b' ≠ b := by
          intro e'; subst e'
          obtain ⟨z0, hz0, hz1⟩ := hn
          have h1 := hA.clear t hflat b' hb z0 hz0
          rw [hz1] at h1
          exact blk_fld_idx (st := []) h1 ((hT.arr b' hB).1 i hi).1
        exact overlaps_of_root_ne (by rw [e]; simp [Tary.elemP]; intro e'; exact hbb e'.symm)
      · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, Tary.elemP])
    · rcases hW w0 hw0 with e | rfl
      · have hbb : b' ≠ b := by
          intro e'; subst e'
          obtain ⟨z0, hz0, hz1⟩ := hn
          have h1 := hA.clear t hflat b' hb z0 hz0
          rw [hz1] at h1
          exact blk_fld_idx (st := []) h1 ((hT.arr b' hB).1 i hi).1
        exact overlaps_of_root_ne (by rw [e]; simp [pathApp, Tary.elemP]; intro e'; exact hbb e'.symm)
      · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP, pathApp, Tary.elemP])
  · -- different arrays, different blocks
    exact hA.aapart c w c' w' o o' bb hcw hcw' (ownerK_d w o ho).1 (ownerK_d w' o' ho').1 hne hb1
  · -- the blocks
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    obtain ⟨ho0', hob'⟩ := owner_d k' o' ho'
    exact hA.apart k o k' o' ho0 ho0' hne w ((aux_old k o ho0 hob w).mp a1) ((aux_old k' o' ho0' hob' w).mp a2)

/-- **Giving a row back to its pool, on the database.** -/
theorem pool_delete (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p) {b : Nat} (hb : b ∈ s.live t)
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") (argsV (V.pool t) V.gP ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.dealloc s t b) := by
  have hown : OwnerAt (V.pool t) V.gP := by unfold OwnerAt; rw [hZ.root t]; rfl
  have hflag : ∀ x ∈ xs, rdP m (rowP b) (x.ix.ctx.xfN "in") = some (.bool false) := by
    intro x hx
    obtain ⟨k, hk, he⟩ := hxs x hx
    have hr := hA.ready k b (he ▸ hb) (hout k)
    have := (V.spec s k).readyFlag (((V.ix k).ready_tv _ _ (rowP b) [] _).mpr hr)
    rw [← hk]; exact this
  have hvia : ∀ x ∈ xs, ∀ v, x.via = some v → (rdP m (rowP b) v).isSome := fun x hx v hv => by
    have h1 : rdP m (rowP b) v = some (s.val (.row b) v) := field_read hA (y := .row b) ⟨t, hb, hvs x hx v hv⟩
    rw [h1]; rfl
  obtain ⟨m1, hu, hnull, hpw1⟩ := Xref.unxref_off (d := d) hlkU hflag hvia
  have hf1 : m1.Fresh := (callAt_fresh hu).2 hA.fresh
  have hW1 : ∀ w, (∃ x ∈ xs, ∃ v, x.via = some v ∧ w = fldPath (rowP b) v) → w.root = .blk b := by
    rintro w ⟨x, -, v, -, rfl⟩; rfl
  have hpool1 := pool_keepW (hA.pool t) hpw1 hf1
    (fun w hw => overlaps_of_root_ne (by rw [hW1 w hw]; simp [fldPath, VSch.gP]))
    (fun w hw b' hb' e => V.live_not_free hA.nodup hb (by rw [hW1 w hw] at e; cases e; exact hb'))
  have hcl1 := V.clear_keep hA.clear hpw1 (fun w hw t' ht' b' hb' z hz hov => by
    obtain ⟨x, hx, v, hv, rfl⟩ := hw
    have hy : V.ValAt s (.row b) v := ⟨t, hb, hvs x hx v hv⟩
    rw [← V.leaf_eq hA.nodup hb' (V.flat_leaf ht' z hz) (x := .row b) (V.notInl_val hN hA.nodup hy)
      (V.inlOk_row b) hov]
    show (rdP m1 (rowP b) v).isSome
    rw [hnull x hx v hv]; rfl) t hflat b hb
  obtain ⟨m', hc, hpool', hpw2⟩ := Tpool.delete_after hlkD hz hn hown ((hA.pool t).glob hown) hu hpool1 hb hcl1
  have hf' : m'.Fresh := (callAt_fresh hc).2 hA.fresh
  refine ⟨m', hc, _, dealloc_frame hN hZ hA hflat hn hb hout hown0
    ((hpw1.mono (fun w h => Or.inl h)).trans (hpw2.mono (fun w h => Or.inr h))) (fun w hw => ?_) hf' hpool'⟩
  rcases hw with h | h | h
  · exact Or.inl (hW1 w h)
  · rw [h]; exact Or.inl rfl
  · exact Or.inr h

section rules

variable {q : Program} {T : Nat → Prop} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop} {as : List Stmt}

/-- **Giving a row back**: `<pool>_Delete(x)`; the block goes on without the row. -/
theorem vex_delete (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np} (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p) {b : Nat} (hb : b ∈ s.live t)
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t)
    {args : List Expr} (hargs : V.VArgs s loc args [.ptr (rowP b)])
    (hk : V.VEx q (cl q (d + 2)) as (V.dealloc s t b) loc Q T) :
    V.VEx q (cl q (d + 2)) (.call none ((V.pool t).fn "Delete") args :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  obtain ⟨m', hc, hA'⟩ := pool_delete hN hZ hA hflat hn hz hb hout hown0 hlkU hlkD hxs hvs d
  have hargsV : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root t]
  rw [hargsV, List.nil_append] at hc
  exact vex_step (x_call_none (hargs m ⟨F, hA⟩) (callAt_extOf hE hc)) (callAt_io V.hf hc) hA' hk

end rules

end frame

end Amcc.View
