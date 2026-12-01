import Amcc.View.Alloc
import Amcc.Gen.UnxrefOff

/-!
# Giving a row back to its pool, on the database

`<Pool>_Delete(row)` on a row of a flat pool that is in no index and owns
only empty indexes and empty pools: `Unxref` finds no flag set and writes `NULL`
to the row's `via`s (`Xref.unxref_off`), then the row goes on the free list. On the
database (`pool_deleteAt` / `pool_delete`): the row leaves the pool's live rows
at its owner and the free list grows by one; nothing else changes.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.Tpool (rowP Zw Clearable PoolRep ZOk NextIn freeF nextF)

namespace VSch

variable {p : Program} (V : VSch p)

/-- The database after row `b` of pool `t` at owner `po` goes back to it. -/
def deallocAt (s : State V.np V.ni) (t : Fin V.np) (po : Obj) (b : Nat) : State V.np V.ni :=
  { s with live := fun t' o => if t' = t ∧ o = po then (s.live t po).erase b else s.live t' o,
           free := fun t' o => if t' = t ∧ o = po then b :: s.free t po else s.free t' o }

/-- Root-pool shorthand for `deallocAt`. -/
abbrev dealloc (s : State V.np V.ni) (t : Fin V.np) (b : Nat) : State V.np V.ni :=
  V.deallocAt s t (.glob V.g) b

end VSch

section frame

variable {p : Program} {V : VSch p} {m m' : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

private theorem split_erase_nodup {α : Type} [DecidableEq α] {b : α} :
    ∀ {l : List α}, l.Nodup → b ∈ l → ∃ a1 a2, l = a1 ++ b :: a2 ∧ l.erase b = a1 ++ a2
  | a :: l, hnd, hb => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    by_cases e : a = b
    · subst e
      exact ⟨[], l, rfl, by simp⟩
    · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm e)
      obtain ⟨a1, a2, h1, h2⟩ := split_erase_nodup hl hb'
      refine ⟨a :: a1, a2, by simp [h1], ?_⟩
      simp [show (a == b) = false from beq_false_of_ne e, h2]

theorem flatMap_erase_at {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → List β} {o : α} {b : β} :
    ∀ {l : List α}, l.Nodup → o ∈ l → (f o).Nodup → b ∈ f o →
      ∃ l1 l2, l.flatMap f = l1 ++ b :: l2 ∧
        (l.flatMap fun x => if x = o then (f x).erase b else f x) = l1 ++ l2
  | a :: l, hnd, ho, hfo, hbf => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    by_cases e : a = o
    · subst e
      have hrest : l.flatMap (fun x => if x = a then (f x).erase b else f x) = l.flatMap f := by
        clear hl ho hnd hfo hbf
        induction l with
        | nil => rfl
        | cons y l ih =>
          simp only [List.flatMap_cons]
          have hne : y ≠ a := fun e => ha (e ▸ List.mem_cons_self ..)
          rw [if_neg hne, ih (fun h => ha (List.mem_cons_of_mem _ h))]
      obtain ⟨a1, a2, h1, h2⟩ := split_erase_nodup hfo hbf
      refine ⟨a1, a2 ++ l.flatMap f, ?_, ?_⟩
      · rw [List.flatMap_cons, h1]; simp [List.append_assoc]
      · rw [List.flatMap_cons, if_pos rfl, h2, hrest, List.append_assoc]
    · have ho' : o ∈ l := (List.mem_cons.mp ho).resolve_left (Ne.symm e)
      obtain ⟨l1, l2, h1, h2⟩ := flatMap_erase_at hl ho' hfo hbf
      refine ⟨f a ++ l1, l2, ?_, ?_⟩
      · rw [List.flatMap_cons, h1]; simp [List.append_assoc]
      · rw [List.flatMap_cons, if_neg e, h2, List.append_assoc]

theorem allLive_deallocAt_aux (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive s t).Nodup) (hnd_po : (s.live t po).Nodup) (hb : b ∈ s.live t po)
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = []) :
    ∀ (k : Nat) (t' : Fin V.np), t'.val < k →
      if t' = t then
        ∃ l1 l2, V.allLive s t = l1 ++ b :: l2 ∧ V.allLive (V.deallocAt s t po b) t = l1 ++ l2
      else
        V.allLive (V.deallocAt s t po b) t' = V.allLive s t'
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, t', hlt => by
    let s' := V.deallocAt s t po b
    have hlive_ne : ∀ t'' o, t'' ≠ t → s'.live t'' o = s.live t'' o := by
      intro t'' o hne; simp [s', VSch.deallocAt, hne]
    by_cases he : t' = t
    · subst t'
      rw [if_pos rfl]
      have heq_own : V.ownersOf s' (V.poolOwn t) = V.ownersOf s (V.poolOwn t) := by
        cases hpw : V.poolOwn t with
        | root | rootInl _ _ | rootSub _ _ => rfl
        | rows pt =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
        | inl pt f n =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
        | sub pt f fs =>
          have hltp : pt.val < t.val := hord t pt (by simp [hpw, Own.parentPool])
          have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
          rw [if_neg (Fin.ne_of_lt hltp)] at ih
          simp [VSch.ownersOf, s', ih]
      rw [V.allLive_eq_flatMap hord s t, V.allLive_eq_flatMap hord s' t, heq_own]
      have hpo_mem : po ∈ V.ownersOf s (V.poolOwn t) := (V.mem_ownersOf_iff' s _ _).mpr hpo
      obtain ⟨l1, l2, h1, h2⟩ := flatMap_erase_at (f := fun o => s.live t o) hpo_nd hpo_mem hnd_po hb
      refine ⟨l1, l2, h1, ?_⟩
      refine (flatMap_congr_eq fun o _ => ?_).trans h2
      by_cases eo : o = po
      · subst eo; simp [s', VSch.deallocAt]
      · simp [s', VSch.deallocAt, eo]
    · rw [if_neg he]
      rw [V.allLive_eq_flatMap hord s' t', V.allLive_eq_flatMap hord s t']
      cases hpw : V.poolOwn t' with
      | root | rootSub _ _ => simp [VSch.ownersOf, hlive_ne t' _ he]
      | rootInl f n =>
        simp only [VSch.ownersOf, List.flatMap_map]
        exact flatMap_congr_eq (fun i _ => hlive_ne t' _ he)
      | rows pt =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
            rw [h1, List.nodup_append] at hnd_t
            exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [h1, h2]
          exact (flatMap_eq_of_insert (b := b) (hownP0 t' (.row b) rfl)
            (fun x _ => (hlive_ne t' (.row x) he).symm)
            (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => hlive_ne t' (.row x) he)
      | inl pt f n =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
            rw [h1, List.nodup_append] at hnd_t
            exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
          simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
          rw [h1, h2]
          refine (flatMap_eq_of_insert (b := b) ?_ (fun x _ => flatMap_congr_eq fun i _ => (hlive_ne t' _ he).symm)
            (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
          have : ∀ l : List Nat, (l.flatMap fun i => s.live t' (.inl (.blk b) f i)) = [] := by
            intro l; induction l with
            | nil => rfl
            | cons i is ih => rw [List.flatMap_cons, hownP0 t' (.inl (.blk b) f i) rfl, List.nil_append, ih]
          exact this (List.range n)
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => flatMap_congr_eq fun i _ => hlive_ne t' _ he)
      | sub pt f fs =>
        have hltp : pt.val < t'.val := hord t' pt (by simp [hpw, Own.parentPool])
        have ih := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 k pt (by omega)
        by_cases ept : pt = t
        · subst pt
          rw [if_pos rfl] at ih
          obtain ⟨l1, l2, h1, h2⟩ := ih
          have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
            rw [h1, List.nodup_append] at hnd_t
            exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [h1, h2]
          exact (flatMap_eq_of_insert (b := b) (hownP0 t' (.sub (.blk b) f fs) rfl)
            (fun x _ => (hlive_ne t' (.sub (.blk x) f fs) he).symm)
            (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
        · rw [if_neg ept] at ih
          simp only [VSch.ownersOf, List.flatMap_map]
          rw [ih]
          exact flatMap_congr_eq (fun x _ => hlive_ne t' (.sub (.blk x) f fs) he)

theorem allLive_deallocAt_ne (hord : V.PoolOrd) {t t' : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive s t).Nodup) (hnd_po : (s.live t po).Nodup) (hb : b ∈ s.live t po)
    (hownP0 : ∀ t'' o, OfRow b o → s.live t'' o = []) (hne : t' ≠ t) :
    V.allLive (V.deallocAt s t po b) t' = V.allLive s t' := by
  have h := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 V.np t' t'.isLt
  rwa [if_neg hne] at h

theorem allLive_deallocAt_split (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive s t).Nodup) (hnd_po : (s.live t po).Nodup) (hb : b ∈ s.live t po)
    (hownP0 : ∀ t'' o, OfRow b o → s.live t'' o = []) :
    ∃ l1 l2, V.allLive s t = l1 ++ b :: l2 ∧ V.allLive (V.deallocAt s t po b) t = l1 ++ l2 := by
  have h := allLive_deallocAt_aux hord hpo hpo_nd hnd_t hnd_po hb hownP0 V.np t t.isLt
  rwa [if_pos rfl] at h

theorem mem_allLive_deallocAt (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive s t).Nodup) (hnd_po : (s.live t po).Nodup) (hb : b ∈ s.live t po)
    (hownP0 : ∀ t'' o, OfRow b o → s.live t'' o = []) (t' : Fin V.np) (x : Nat) :
    x ∈ V.allLive (V.deallocAt s t po b) t' ↔ x ∈ V.allLive s t' ∧ ¬ (t' = t ∧ x = b) := by
  by_cases e : t' = t
  · subst e
    obtain ⟨l1, l2, h1, h2⟩ := allLive_deallocAt_split hord hpo hpo_nd hnd_t hnd_po hb hownP0
    have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
      rw [h1, List.nodup_append] at hnd_t
      exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
    rw [h1, h2]
    simp only [List.mem_append, List.mem_cons, true_and]
    constructor
    · intro h
      refine ⟨h.elim Or.inl (fun h => Or.inr (Or.inr h)), fun ex => ?_⟩
      subst ex; exact h.elim hnd12.1 hnd12.2
    · rintro ⟨h1 | h2 | h3, hne⟩
      · exact Or.inl h1
      · exact absurd h2 hne
      · exact Or.inr h3
  · rw [allLive_deallocAt_ne hord hpo hpo_nd hnd_t hnd_po hb hownP0 e]
    simp [e]

theorem ownersOf_deallocAt_eq (hord : V.PoolOrd) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup)
    (hnd_t : (V.allLive s t).Nodup) (hnd_po : (s.live t po).Nodup) (hb : b ∈ s.live t po)
    (hownP0 : ∀ t'' o, OfRow b o → s.live t'' o = [])
    {w : Own V.np} (hw : w.parentPool ≠ some t) :
    V.ownersOf (V.deallocAt s t po b) w = V.ownersOf s w := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => rfl
  | rows pt =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_deallocAt_ne hord hpo hpo_nd hnd_t hnd_po hb hownP0 hne]
  | inl pt f n =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_deallocAt_ne hord hpo hpo_nd hnd_t hnd_po hb hownP0 hne]
  | sub pt f fs =>
    have hne : pt ≠ t := fun e => hw (by simp [Own.parentPool, e])
    simp [VSch.ownersOf, allLive_deallocAt_ne hord hpo hpo_nd hnd_t hnd_po hb hownP0 hne]

/-- **The frame of a row's return**: writes inside the row and to its pool's
head keep every other part; with the pool's new representation, memory holds
the database without the row. -/
theorem dealloc_frame (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj} {b : Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po)
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hb : b ∈ s.live t po)
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {W : Path → Prop} (hw : PWrites W m m') (hW : ∀ w, W w → w.root = .blk b ∨ w = fldPath po.path (freeF (V.pool t)))
    (hWstr : ∀ f N, (f, N) ∈ V.strFlds t → ∀ w, W w → w.overlaps (fldPath (rowP b) f) = false)
    (hf' : m'.Fresh) (hpool : PoolRep (V.pool t) V.structs m' po.path (b :: F t po) ((s.live t po).erase b)) :
    V.AbsF m' (V.deallocAt s t po b) (fun t' o => if t' = t ∧ o = po then b :: F t po else F t' o) := by
  have hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup := V.ownersOf_nodup hN.poolOrd hA.nodup (V.poolOwn t)
  have hnd_t : (V.allLive s t).Nodup := V.allLive_nodup hN.poolOrd hA.nodup t
  have hnd_po : (s.live t po).Nodup := (List.nodup_append.mp (V.pool_nodup_at hA.nodup hpo)).2.1
  have hownP0L : ∀ t' o, OfRow b o → s.live t' o = [] := fun t' o h => (hownP0 t' o h).1
  have hpo_objOk : V.ObjOk s po := V.poolOwner_objOk hN hpo
  have hbAll : b ∈ V.allLive s t := (V.mem_allLive_iff hN.poolOrd s t b).mpr ⟨po, hpo, hb⟩
  have away : ∀ r, r.root ≠ .blk b → r.overlaps (fldPath po.path (freeF (V.pool t))) = false →
      (readMem m r).isSome → readMem m' r = readMem m r := fun r h1 h2 h3 =>
    hw.2 r (fun w hww => by
      rcases hW w hww with e | rfl
      · exact overlaps_of_root_ne (by rw [e]; exact h1.symm)
      · rw [overlaps_symm]; exact h2) h3
  have awayF : ∀ (y : Obj) (g : Ident), y.path.root ≠ .blk b → ¬ Clash y g po (freeF (V.pool t)) →
      (readMem m (fldPath y.path g)).isSome → rdP m' y.path g = rdP m y.path g := by
    intro y g h1 h3 h5
    exact away _ (by simpa [fldPath] using h1) (Bool.eq_false_iff.mpr fun hov => h3 (ofp_clash y po g _ hov)) h5
  have noClash_pool : ∀ (y : Obj) (g : Ident), V.ObjOk s y → V.NotNest s y g →
      (y = po → g ≠ freeF (V.pool t)) → ¬ Clash y g po (freeF (V.pool t)) := fun y g hyI hyN hne =>
    V.noclash_of hN.subPref (WS := fun x f => x = y ∧ f = g) (RS := fun x f => x = po ∧ f = freeF (V.pool t))
      (by rintro _ _ ⟨rfl, rfl⟩; exact hyN) (by rintro _ _ ⟨rfl, rfl⟩; exact hyI)
      (by rintro _ _ ⟨rfl, rfl⟩; exact V.notNest_of_name (hN.freeInl t) (hN.freeSub t))
      (by rintro _ _ ⟨rfl, rfl⟩; exact hpo_objOk)
      (by rintro _ _ ⟨rfl, rfl⟩ ⟨e1, e2⟩; exact hne e1 e2)
      y g po _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hlive' : ∀ t' x, x ∈ V.allLive (V.deallocAt s t po b) t' ↔ x ∈ V.allLive s t' ∧ ¬ (t' = t ∧ x = b) :=
    mem_allLive_deallocAt hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
  have hbt : ∀ t', b ∈ V.allLive s t' → t' = t := fun t' h => V.live_apart hN.poolOrd hA.nodup hA.pempty h hbAll
  have notb : ∀ t' x, x ∈ V.allLive (V.deallocAt s t po b) t' → x ≠ b := fun t' x h e => by
    subst e; obtain ⟨h1, h2⟩ := (hlive' t' x).mp h; exact h2 ⟨hbt t' h1, rfl⟩
  have ownerK_d : ∀ w o, V.OwnerK (V.deallocAt s t po b) w o → V.OwnerK s w o ∧ ¬ OfRow b o := by
    intro w o ho
    unfold VSch.OwnerK at ho ⊢
    cases w with
    | root => exact ⟨ho, by subst ho; simp [OfRow]⟩
    | rootInl f n => obtain ⟨i, hi, rfl⟩ := ho; exact ⟨⟨i, hi, rfl⟩, by simp [OfRow]⟩
    | rootSub f fs => exact ⟨ho, by subst ho; simp [OfRow]⟩
    | rows t' =>
      obtain ⟨b', hb', rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, rfl⟩, notb _ _ hb'⟩
    | inl t' f n =>
      obtain ⟨b', hb', i, hi, rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, i, hi, rfl⟩, notb _ _ hb'⟩
    | sub t' f fs =>
      obtain ⟨b', hb', rfl⟩ := ho
      exact ⟨⟨b', ((hlive' _ _).mp hb').1, rfl⟩, notb _ _ hb'⟩
  have owner_d : ∀ k o, V.Owner (V.deallocAt s t po b) k o → V.Owner s k o ∧ ¬ OfRow b o :=
    fun k o ho => ownerK_d (V.own k) o ho
  have ownK_root : ∀ w o, V.OwnerK s w o → ¬ OfRow b o → o.path.root ≠ .blk b := by
    intro w o ho hob e
    unfold VSch.OwnerK at ho
    cases w with
    | root => subst ho; simp [Obj.path] at e
    | rootInl _ _ => obtain ⟨_, _, rfl⟩ := ho; simp [Obj.path] at e
    | rootSub _ _ => subst ho; simp [Obj.path] at e
    | rows t' => obtain ⟨b', -, rfl⟩ := ho; simp [Obj.path] at e; subst e; exact hob rfl
    | inl t' f n => obtain ⟨b', -, i, -, rfl⟩ := ho; simp [Obj.path] at e; subst e; exact hob rfl
    | sub t' f fs => obtain ⟨b', -, rfl⟩ := ho; simp [Obj.path] at e; subst e; exact hob rfl
  have own_root : ∀ k o, V.Owner s k o → ¬ OfRow b o → o.path.root ≠ .blk b :=
    fun k o ho hob => ownK_root (V.own k) o ho hob
  -- po is not an array block
  have po_not_arr : ∀ b' vs, readMem m ⟨.blk b', []⟩ = some (.arr vs) → po.path.root ≠ .blk b' := by
    intro b' vs hvs er
    have hhead : (readMem m (fldPath po.path (freeF (V.pool t)))).isSome := by
      have := (hA.pool t po hpo).head
      simp only [rdP] at this; rw [this]; rfl
    rw [readMem_blk_root] at hvs
    have hne := V.ownerK_not_elem hpo
    cases po with
    | row _ | glob _ | inl _ _ _ | sub _ _ _ =>
      simp only [Obj.path, fldPath, List.nil_append, List.cons_append] at er hhead
      rw [er] at hhead
      simp [readMem, Store.readPath, Store.rootVal, Mem.toStore, hvs,
        Value.getPath, Value.getStep] at hhead
    | elem _ _ => exact absurd rfl (hne _ _)
  have aux_away : ∀ k o w, V.Owner s k o → (V.ix k).aux m o.path w → readMem m' w = readMem m w := by
    intro k o w ho hw'
    obtain ⟨b', vs, rfl, hvs, hp⟩ := (V.spec s k).auxPtr (hA.rep k o ho) _ (by rw [(V.ix k).aux_eq]; exact hw')
    have hbb : b' ≠ b := fun e => by
      subst e
      obtain ⟨z, hz, hz1⟩ := hn
      have hr := hA.clear t hflat b' hbAll z hz
      rw [hz1] at hr
      exact fld_not_elemarr' hvs hp (x := rowP b') (f := nextF (V.pool t)) (by simpa [pathApp, fldPath] using hr)
        (fun i st h => by simp [rowP] at h) rfl
    have hpo_ne : (⟨.blk b', []⟩ : Path).root ≠ (fldPath po.path (freeF (V.pool t))).root :=
      fun e => po_not_arr b' vs hvs (by simpa [fldPath] using e.symm)
    exact away _ (by simpa using hbb) (overlaps_of_root_ne hpo_ne) (by rw [hvs]; rfl)
  have rep_old : ∀ k o, V.Owner s k o → ¬ OfRow b o → (V.spec s k).Rep m' o.path (V.viewOf s k o) := by
    intro k o ho hob
    have h0 := hA.rep k o ho
    refine (V.spec s k).repReads h0 (fun r hr => ?_)
    rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
    · have hg' : g ∈ (V.ix k).on := by rw [← (V.ix k).on_eq (V.key s k)]; exact hg
      exact awayF o g (own_root k o ho hob) (noClash_pool o g (V.owner_objOk hN ho)
        (V.notNest_of_name (hN.inlI k g (Or.inl hg')) (hN.subI k g (Or.inl hg'))) (fun _ e => hN.free k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      have hab : a ≠ b := fun e => hout k o (e ▸ ha)
      have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
      exact awayF (.row a) g (by simpa [Obj.path] using hab)
        (noClash_pool (.row a) g (V.objOk_row a)
          (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg')))
          (fun _ e => hN.freeR k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inr ⟨rowP a, g, hx, hg, rfl⟩))
    · exact aux_away k o r ho (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx)
  have aux_old : ∀ k o, V.Owner s k o → ¬ OfRow b o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho hob w
    have h0 := hA.rep k o ho
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path) (fun r ⟨x, g, hx, hg, e⟩ => by
      subst hx; subst e
      have hg' : g ∈ (V.ix k).on := by rw [← (V.ix k).on_eq (V.key s k)]; exact hg
      exact awayF o g (own_root k o ho hob) (noClash_pool o g (V.owner_objOk hN ho)
        (V.notNest_of_name (hN.inlI k g (Or.inl hg')) (hN.subI k g (Or.inl hg'))) (fun _ e => hN.free k t (e ▸ hg')))
        ((V.spec s k).repReadable h0 _ (Or.inl ⟨o.path, g, rfl, hg, rfl⟩))) w
    rw [(V.ix k).aux_eq] at this
    exact this
  let F' : Fin V.np → Obj → List Nat := fun t' o => if t' = t ∧ o = po then b :: F t po else F t' o
  refine
    { fresh := hf'
      pool := fun t' po' hpo' => ?_
      pempty := fun t' po' hno => ?_
      freeN := fun t' po' => ?_
      clear := fun t' ht' b' hb' => ?_
      nodup := ?_
      val := fun y f hy => ?_
      sbytes := fun t' po' b' hpo' hb' f N hsf => ?_
      sval := fun t' b' hb' f N hsf => ?_
      rep := fun k o ho => ?_
      empty := fun k o hno => ?_
      live := fun k o b' hb' => (hlive' _ b').mpr ⟨hA.live k o b' hb', fun ⟨_, e⟩ => hout k o (e ▸ hb')⟩
      uniq := hA.uniq
      ready := fun k b' hb' hno => ?_
      room := fun k o ho => ?_
      iblk := fun k o ho => ?_
      ary := fun c w hcw o ho => ?_
      apos := fun c w hcw o bb ho hb => hA.apos c w hcw o bb (ownerK_d w o ho).1 hb
      aapart := fun c w c' w' o o' bb hcw hcw' ho ho' hne hb1 => ?_
      apart := fun k o k' o' ho ho' hne w a1 a2 => ?_ }
  · -- the pools
    by_cases e : t' = t ∧ po' = po
    · obtain ⟨rfl, rfl⟩ := e; simpa [VSch.deallocAt, F'] using hpool
    · have hne : (t', po') ≠ (t, po) := fun h => e (Prod.mk.inj h)
      obtain ⟨ho0, hob⟩ := ownerK_d (V.poolOwn t') po' hpo'
      simp only [VSch.deallocAt, e, ↓reduceIte]
      refine pool_keepW (hA.pool t' po' ho0) hw hf' (fun w hww => ?_) (fun w hww b' hb' => ?_)
      · rcases hW w hww with e' | rfl
        · exact overlaps_of_root_ne (by rw [e']; exact (ownK_root (V.poolOwn t') po' ho0 hob).symm)
        · refine Bool.eq_false_iff.mpr fun hov => ?_
          have hc := ofp_clash po po' (freeF (V.pool t)) (freeF (V.pool t')) hov
          refine noClash_pool po' (freeF (V.pool t')) (V.poolOwner_objOk hN ho0)
            (V.notNest_of_name (hN.freeInl t') (hN.freeSub t')) (fun epo ef => ?_) (clash_symm hc)
          subst epo
          have hnt : t' ≠ t := fun ht => hne (Prod.ext ht rfl)
          exact V.ownerK_apart hN.poolOrd hA.nodup hA.pempty ho0 hpo (hZ.free t' t hnt ef)
      · rcases hW w hww with e' | rfl
        · rw [e']; intro e''
          have : b = b' := by simpa using e''
          subst this
          exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hbAll hb'
        · simp only [fldPath]
          rcases V.owner_root' hpo with er | ⟨pt, pb, hpb, er⟩
          · simp [er]
          · rw [er]; intro eb; cases eb; exact V.live_not_free hN.poolOrd hA.nodup hA.pempty hpb hb'
  · -- empty at non-owners
    have hnot_po : ¬ (t' = t ∧ po' = po) := by
      rintro ⟨rfl, rfl⟩
      apply hno
      have heq := ownersOf_deallocAt_eq hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
        (w := V.poolOwn t') (fun h => Nat.lt_irrefl t'.val (hN.poolOrd t' t' h))
      exact (V.mem_ownersOf_iff' _ _ _).mp (heq.symm ▸ (V.mem_ownersOf_iff' s _ _).mpr hpo)
    simp only [VSch.deallocAt, hnot_po, ↓reduceIte]
    by_cases ho0 : V.OwnerK s (V.poolOwn t') po'
    · by_cases hob : OfRow b po'
      · obtain ⟨hL, hFr⟩ := hownP0 t' po' hob
        exact ⟨(hA.freeN t' po').trans hFr, hL⟩
      · exfalso; apply hno
        unfold VSch.OwnerK at ho0 ⊢
        cases hpw' : V.poolOwn t' with
        | root => rw [hpw'] at ho0; exact ho0
        | rootInl _ _ => rw [hpw'] at ho0; exact ho0
        | rootSub _ _ => rw [hpw'] at ho0; exact ho0
        | rows pt =>
          rw [hpw'] at ho0; obtain ⟨b', hb', rfl⟩ := ho0
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, rfl⟩
        | inl pt a n =>
          rw [hpw'] at ho0; obtain ⟨b', hb', i, hi, rfl⟩ := ho0
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, i, hi, rfl⟩
        | sub pt f fs =>
          rw [hpw'] at ho0; obtain ⟨b', hb', rfl⟩ := ho0
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, rfl⟩
    · exact hA.pempty t' po' ho0
  · -- the free lists
    by_cases e : t' = t ∧ po' = po
    · obtain ⟨rfl, rfl⟩ := e; simp [VSch.deallocAt, hA.freeN t' po']
    · simp [VSch.deallocAt, e, hA.freeN t' po']
  · -- every live row can be cleared
    intro zz hzz
    have ⟨hb0, _⟩ := (hlive' t' b').mp hb'
    have hbb : b' ≠ b := notb t' b' hb'
    have hr0 := hA.clear t' ht' b' hb0 zz hzz
    cases hov : (pathApp (rowP b') zz.1).overlaps (fldPath po.path (freeF (V.pool t)))
    · rw [away _ (by simpa [pathApp, rowP] using hbb) hov hr0]; exact hr0
    · have heq : pathApp (rowP b') zz.1 = fldPath po.path (freeF (V.pool t)) :=
        (V.leaf_eq hN hA.nodup hA.pempty hb0 (V.flat_leaf ht' zz hzz)
          (V.notNest_of_name (hN.freeInl t) (hN.freeSub t)) hpo_objOk
          (fun _ N hsf => (hN.strDisj t' _ N hsf _ (Or.inl rfl)).2.2.2.2.1 t |>.1 rfl)
          (by rw [overlaps_symm]; exact hov)).symm
      rw [heq]
      have hh := hpool.head; simp only [rdP] at hh; rw [hh]; rfl
  · -- no row twice
    have hp : (V.poolRows (V.deallocAt s t po b) F').Perm (V.poolRows s F) := by
      unfold VSch.poolRows
      refine nodup_perm_flatMap (fun t' => ?_) _
      by_cases e : t' = t
      · subst e
        have heq := ownersOf_deallocAt_eq hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
          (w := V.poolOwn t') (fun h => Nat.lt_irrefl t'.val (hN.poolOrd t' t' h))
        rw [heq]
        refine nodup_perm_flatMap (fun o => ?_) _
        by_cases eo : o = po
        · subst eo
          simp only [VSch.deallocAt, F', and_self, ↓reduceIte]
          exact List.perm_middle.symm.trans (List.Perm.append_left _ (List.perm_cons_erase hb).symm)
        · simp only [VSch.deallocAt, F', eo, and_false, ↓reduceIte]; exact .refl _
      · have hfg : ∀ o, F' t' o ++ (V.deallocAt s t po b).live t' o = F t' o ++ s.live t' o := fun o => by
          simp [F', VSch.deallocAt, e]
        have hof : ∀ o, OfRow b o → F t' o ++ s.live t' o = [] := fun o hob => by
          obtain ⟨hL, hFr⟩ := hownP0 t' o hob
          rw [(hA.freeN t' o).trans hFr, hL]; rfl
        have hinner : ((V.ownersOf (V.deallocAt s t po b) (V.poolOwn t')).flatMap fun o =>
            F' t' o ++ (V.deallocAt s t po b).live t' o) =
            ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F t' o ++ s.live t' o) := by
          cases hpw' : V.poolOwn t' with
          | root | rootSub _ _ => simp [VSch.ownersOf, hfg]
          | rootInl f n =>
            simp only [VSch.ownersOf, List.flatMap_map]
            exact flatMap_congr_eq (fun i _ => hfg _)
          | rows pt =>
            by_cases ept : pt = t
            · subst pt
              obtain ⟨l1, l2, h1, h2⟩ := allLive_deallocAt_split hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
              have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
                rw [h1, List.nodup_append] at hnd_t
                exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
              simp only [VSch.ownersOf, List.flatMap_map]
              rw [h1, h2]
              exact (flatMap_eq_of_insert (b := b) (hof (.row b) rfl) (fun x _ => (hfg (.row x)).symm)
                (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
            · have heq := ownersOf_deallocAt_eq hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
                (w := .rows pt) (by simp [Own.parentPool, ept])
              rw [heq]; exact flatMap_congr_eq (fun o _ => hfg o)
          | inl pt f n =>
            by_cases ept : pt = t
            · subst pt
              obtain ⟨l1, l2, h1, h2⟩ := allLive_deallocAt_split hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
              have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
                rw [h1, List.nodup_append] at hnd_t
                exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
              simp only [VSch.ownersOf, List.flatMap_assoc, List.flatMap_map]
              rw [h1, h2]
              refine (flatMap_eq_of_insert (b := b) ?_ (fun x _ => flatMap_congr_eq fun i _ => (hfg _).symm)
                (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
              have : ∀ l : List Nat, (l.flatMap fun i => F t' (.inl (.blk b) f i) ++ s.live t' (.inl (.blk b) f i)) = [] := by
                intro l; induction l with
                | nil => rfl
                | cons i is ih => rw [List.flatMap_cons, hof (.inl (.blk b) f i) rfl, List.nil_append, ih]
              exact this (List.range n)
            · have heq := ownersOf_deallocAt_eq hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
                (w := .inl pt f n) (by simp [Own.parentPool, ept])
              rw [heq]; exact flatMap_congr_eq (fun o _ => hfg o)
          | sub pt f fs =>
            by_cases ept : pt = t
            · subst pt
              obtain ⟨l1, l2, h1, h2⟩ := allLive_deallocAt_split hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
              have hnd12 : b ∉ l1 ∧ b ∉ l2 := by
                rw [h1, List.nodup_append] at hnd_t
                exact ⟨fun h => hnd_t.2.2 b h b (List.mem_cons_self ..) rfl, (List.nodup_cons.mp hnd_t.2.1).1⟩
              simp only [VSch.ownersOf, List.flatMap_map]
              rw [h1, h2]
              exact (flatMap_eq_of_insert (b := b) (hof (.sub (.blk b) f fs) rfl)
                (fun x _ => (hfg (.sub (.blk x) f fs)).symm)
                (fun x hx ex => hnd12.1 (ex ▸ hx)) (fun x hx ex => hnd12.2 (ex ▸ hx))).symm
            · have heq := ownersOf_deallocAt_eq hN.poolOrd hpo hpo_nd hnd_t hnd_po hb hownP0L
                (w := .sub pt f fs) (by simp [Own.parentPool, ept])
              rw [heq]; exact flatMap_congr_eq (fun o _ => hfg o)
        rw [hinner]
    exact hp.nodup_iff.mpr hA.nodup
  · -- the values
    have hy0 : V.ValAt s y f ∧ y.path.root ≠ .blk b := by
      match y, hy with
      | .glob _, hy => exact ⟨hy, by simp [Obj.path]⟩
      | .inl (.glob _) _ _, hy => exact ⟨hy, by simp [Obj.path]⟩
      | .sub (.glob _) _ _, hy => exact ⟨hy, by simp [Obj.path]⟩
      | .row b', ⟨t'', hb'', hf''⟩ =>
        exact ⟨⟨t'', ((hlive' _ _).mp hb'').1, hf''⟩, by simpa [Obj.path] using notb _ _ hb''⟩
      | .inl (.blk b') a i, ⟨t'', hb'', n, hn', hi, hf''⟩ =>
        exact ⟨⟨t'', ((hlive' _ _).mp hb'').1, n, hn', hi, hf''⟩, by simpa [Obj.path] using notb _ _ hb''⟩
      | .sub (.blk b') f1 fs1, ⟨t'', hb'', hp, hf''⟩ =>
        exact ⟨⟨t'', ((hlive' _ _).mp hb'').1, hp, hf''⟩, by simpa [Obj.path] using notb _ _ hb''⟩
    have hv := hA.val y f hy0.1
    show rdP m' y.path f = some (s.val y f)
    rw [← hv]
    exact awayF y f hy0.2 (noClash_pool y f (V.valAt_objOk hy0.1) (V.notNest_val hN hA.nodup hA.pempty hy0.1)
      (fun _ ef => hN.freeV t (ef ▸ V.valAt_name hy0.1))) (by simp only [rdP] at hv; rw [hv]; rfl)
  · -- free-row tracked Smallstr byte arrays
    obtain ⟨ho0, _⟩ := ownerK_d (V.poolOwn t') po' hpo'
    by_cases eb : b' = b
    · subst eb
      have het : t' = t := by
        by_cases e : t' = t ∧ po' = po
        · exact e.1
        · simp only [e, ↓reduceIte] at hb'
          exact absurd hb' (fun h => V.live_not_free hN.poolOrd hA.nodup hA.pempty hbAll h)
      subst het
      obtain ⟨bs, _, h1, _, hinv, _⟩ := hA.sval t' b' hbAll f N hsf
      have heq : rdP m' (rowP b') f = rdP m (rowP b') f :=
        hw.2 (fldPath (rowP b') f) (hWstr f N hsf) (by show (rdP m (rowP b') f).isSome; rw [h1]; rfl)
      exact ⟨bs.map .u8, heq.trans h1, by rw [List.length_map]; exact hinv.size⟩
    · have hbF : b' ∈ F t' po' := by
        by_cases e : t' = t ∧ po' = po
        · obtain ⟨rfl, rfl⟩ := e
          simp only [and_self, ↓reduceIte, List.mem_cons] at hb'
          exact hb'.resolve_left eb
        · simp only [e, ↓reduceIte] at hb'; exact hb'
      obtain ⟨vs, hvs, hlen⟩ := hA.sbytes t' po' b' ho0 hbF f N hsf
      have hsd := hN.strDisj t' f N hsf f (Or.inl rfl)
      have heq := awayF (.row b') f (by simpa [Obj.path] using eb)
        (noClash_pool (.row b') f (V.objOk_row b') (V.notNest_of_name hsd.1 hsd.2.1)
          (fun _ ef => (hsd.2.2.2.2.1 t).1 ef))
        (by show (rdP m (rowP b') f).isSome; rw [hvs]; rfl)
      exact ⟨vs, heq.trans hvs, hlen⟩
  · -- live-row tracked Smallstr representations
    have hb0 : b' ∈ V.allLive s t' := ((hlive' _ _).mp hb').1
    have hbb : b' ≠ b := notb t' b' hb'
    obtain ⟨bs, kk, h1, h2, hinv, hrepS⟩ := hA.sval t' b' hb0 f N hsf
    have hkeepS : ∀ g, (g = f ∨ g = Smallstr.cntF f) → (rdP m (rowP b') g).isSome →
        rdP m' (rowP b') g = rdP m (rowP b') g := fun g hg hrd => by
      have hsd := hN.strDisj t' f N hsf g hg
      exact awayF (.row b') g (by simpa [Obj.path] using hbb)
        (noClash_pool (.row b') g (V.objOk_row b') (V.notNest_of_name hsd.1 hsd.2.1)
          (fun _ ef => (hsd.2.2.2.2.1 t).1 ef)) hrd
    exact ⟨bs, kk, (hkeepS f (Or.inl rfl) (by rw [h1]; rfl)).trans h1,
      (hkeepS _ (Or.inr rfl) (by rw [h2]; rfl)).trans h2, hinv, hrepS⟩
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
        · exact ho
        · exact ho
        · obtain ⟨b', hb', rfl⟩ := ho
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, rfl⟩
        · obtain ⟨b', hb', i, hi, rfl⟩ := ho
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, i, hi, rfl⟩
        · obtain ⟨b', hb', rfl⟩ := ho
          exact ⟨b', (hlive' _ _).mpr ⟨hb', fun ⟨_, e⟩ => hob e⟩, rfl⟩
    · exact hA.empty k o ho
  · -- readiness
    have hb0 : b' ∈ V.allLive s (V.elem k) := ((hlive' _ _).mp hb').1
    have hbb : b' ≠ b := notb _ _ hb'
    have h0 := hA.ready k b' hb0 hno
    refine (V.ix k).rready_reads _ m m' _ h0 (fun r ⟨x, g, hx, hg, e'⟩ => ?_)
    subst hx; subst e'
    have hS : (V.spec s k).Ready m (rowP b') ((V.ix k).tv _ []) (rowP b') := ((V.ix k).ready_tv _ _ _ _ _).mpr h0
    have hg' : g ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hg
    exact awayF (.row b') g (by simpa [Obj.path] using hbb)
      (noClash_pool (.row b') g (V.objOk_row b')
        (V.notNest_of_name (hN.inlI k g (Or.inr hg')) (hN.subI k g (Or.inr hg')))
        (fun _ ef => hN.freeR k t (ef ▸ hg')))
      ((V.spec s k).readyReadable hS _ ⟨rowP b', g, rfl, hg, rfl⟩)
  · -- the rooms
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    rw [(V.ix k).room_reads m m' o.path (fun f hf => awayF o f (own_root k o ho0 hob)
      (noClash_pool o f (V.owner_objOk hN ho0)
        (V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf)))
        (fun _ ef => hN.free k t (ef ▸ hf)))
      ((V.spec s k).repReadable (hA.rep k o ho0) _
        (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
    exact hA.room k o ho0
  · -- the backing blocks
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    rw [(V.ix k).blk_reads m m' o.path (fun f hf => awayF o f (own_root k o ho0 hob)
      (noClash_pool o f (V.owner_objOk hN ho0)
        (V.notNest_of_name (hN.inlI k f (Or.inl hf)) (hN.subI k f (Or.inl hf)))
        (fun _ ef => hN.free k t (ef ▸ hf)))
      ((V.spec s k).repReadable (hA.rep k o ho0) _
        (Or.inl ⟨o.path, f, rfl, by rw [(V.ix k).on_eq]; exact hf, rfl⟩)))]
    exact hA.iblk k o ho0
  · -- the arrays
    obtain ⟨ho0, hob⟩ := ownerK_d w o ho
    have hT := hA.ary c w hcw o ho0
    have tn := hN.tnames c w hcw
    have hpo_step : ∃ g0 rest0, (fldPath po.path (freeF (V.pool t))).steps = .fld g0 :: rest0 := by
      have hne := V.ownerK_not_elem hpo
      cases po with
      | glob _ | row _ => exact ⟨freeF (V.pool t), [], rfl⟩
      | inl _ a i => exact ⟨a, [.idx i, .fld (freeF (V.pool t))], rfl⟩
      | sub _ f fs => exact ⟨f, fs.map .fld ++ [.fld (freeF (V.pool t))], rfl⟩
      | elem _ _ => exact absurd rfl (hne _ _)
    refine ary_keep hT hw (fun w0 hw0 => ⟨fun f hf => ?_, fun b' hB i hi => ⟨?_, fun z hz => ?_⟩⟩)
    · rcases hW w0 hw0 with e | rfl
      · exact overlaps_of_root_ne (by rw [e]; simp [fldPath]; exact fun e' => ownK_root w o ho0 hob e'.symm)
      · refine Bool.eq_false_iff.mpr fun hov => ?_
        exact noClash_pool o f (V.taryOwner_objOk hN hcw ho0) (V.notNest_of_name (tn f hf).1 (tn f hf).2.1)
          (fun _ ef => (tn f hf).2.2.2.2.2 t ef) (clash_symm (ofp_clash po o _ f hov))
    · rcases hW w0 hw0 with e | rfl
      · have hbb : b' ≠ b := by
          intro e'; subst e'
          obtain ⟨z0, hz0, hz1⟩ := hn
          have h1 := hA.clear t hflat b' hbAll z0 hz0
          rw [hz1] at h1
          exact blk_fld_idx (st := []) h1 ((hT.arr b' hB).1 i hi).1
        exact overlaps_of_root_ne (by rw [e]; simp [Tary.elemP]; intro e'; exact hbb e'.symm)
      · obtain ⟨g0, rest0, hst⟩ := hpo_step
        have h1 := fld_idx_disj (fldPath po.path (freeF (V.pool t))).root (.blk b') g0 i rest0 []
        cases hp0 : fldPath po.path (freeF (V.pool t)) with
        | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [Tary.elemP] using h1
    · rcases hW w0 hw0 with e | rfl
      · have hbb : b' ≠ b := by
          intro e'; subst e'
          obtain ⟨z0, hz0, hz1⟩ := hn
          have h1 := hA.clear t hflat b' hbAll z0 hz0
          rw [hz1] at h1
          exact blk_fld_idx (st := []) h1 ((hT.arr b' hB).1 i hi).1
        exact overlaps_of_root_ne (by rw [e]; simp [pathApp, Tary.elemP]; intro e'; exact hbb e'.symm)
      · obtain ⟨g0, rest0, hst⟩ := hpo_step
        have h1 := fld_idx_disj (fldPath po.path (freeF (V.pool t))).root (.blk b') g0 i rest0 z.1
        cases hp0 : fldPath po.path (freeF (V.pool t)) with
        | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [pathApp, Tary.elemP] using h1
  · -- different arrays, different blocks
    exact hA.aapart c w c' w' o o' bb hcw hcw' (ownerK_d w o ho).1 (ownerK_d w' o' ho').1 hne hb1
  · -- the blocks
    obtain ⟨ho0, hob⟩ := owner_d k o ho
    obtain ⟨ho0', hob'⟩ := owner_d k' o' ho'
    exact hA.apart k o k' o' ho0 ho0' hne w ((aux_old k o ho0 hob w).mp a1) ((aux_old k' o' ho0' hob' w).mp a2)

/-- **Giving a row back to its pool at owner `po`, on the database.** -/
theorem pool_deleteAt (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np} {po : Obj}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p) {b : Nat} (hb : b ∈ s.live t po)
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.deallocAt s t po b) := by
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  have hbAll : b ∈ V.allLive s t := (V.mem_allLive_iff hN.poolOrd s t b).mpr ⟨po, hpo, hb⟩
  have hflag : ∀ x ∈ xs, rdP m (rowP b) (x.ix.ctx.xfN "in") = some (.bool false) := by
    intro x hx
    obtain ⟨k, hk, he⟩ := hxs x hx
    have hr := hA.ready k b (he ▸ hbAll) (hout k)
    have := (V.spec s k).readyFlag (((V.ix k).ready_tv _ _ (rowP b) [] _).mpr hr)
    rw [← hk]; exact this
  have hvia : ∀ x ∈ xs, ∀ v, x.via = some v → (rdP m (rowP b) v).isSome := fun x hx v hv => by
    have h1 : rdP m (rowP b) v = some (s.val (.row b) v) := field_read hA (y := .row b) ⟨t, hbAll, hvs x hx v hv⟩
    rw [h1]; rfl
  obtain ⟨m1, hu, hnull, hpw1⟩ := Xref.unxref_off (d := d) hlkU hflag hvia
  have hf1 : m1.Fresh := (callAt_fresh hu).2 hA.fresh
  have hW1 : ∀ w, (∃ x ∈ xs, ∃ v, x.via = some v ∧ w = fldPath (rowP b) v) → w.root = .blk b := by
    rintro w ⟨x, -, v, -, rfl⟩; rfl
  have hpool1 := pool_keepW (hA.pool t po hpo) hpw1 hf1
    (fun w hw => overlaps_of_root_ne (by
      rw [hW1 w hw]; exact ((hA.pool t po hpo).sep b (List.mem_append_right _ hb)).symm))
    (fun w hw b' hb' e => V.live_not_free hN.poolOrd hA.nodup hA.pempty hbAll (by rw [hW1 w hw] at e; cases e; exact hb'))
  have hcl1 := V.clear_keep hA.clear hpw1 (fun w hw t' ht' b' hb' z hz hov => by
    obtain ⟨x, hx, v, hv, rfl⟩ := hw
    have hy : V.ValAt s (.row b) v := ⟨t, hbAll, hvs x hx v hv⟩
    rw [← V.leaf_eq hN hA.nodup hA.pempty hb' (V.flat_leaf ht' z hz) (x := .row b)
      (V.notNest_val hN hA.nodup hA.pempty hy) (V.objOk_row b)
      (fun e N hsf => by
        cases e
        obtain rfl := V.live_apart hN.poolOrd hA.nodup hA.pempty hbAll hb'
        exact (hN.strDisj t v N hsf v (Or.inl rfl)).2.2.1 (hvs x hx v hv)) hov]
    show (rdP m1 (rowP b) v).isSome
    rw [hnull x hx v hv]; rfl) t hflat b hbAll
  obtain ⟨m', hc, hpool', hpw2⟩ := Tpool.delete_after hlkD hz hn hown ((hA.pool t po hpo).glob hown) hu hpool1 hb hcl1
  have hf' : m'.Fresh := (callAt_fresh hc).2 hA.fresh
  refine ⟨m', hc, _, dealloc_frame hN hZ hA hpo hflat hn hb hout hown0 hownP0
    ((hpw1.mono (fun w h => Or.inl h)).trans (hpw2.mono (fun w h => Or.inr h))) (fun w hw => ?_)
    (fun f N hsf w hw => by
      have hsd := hN.strDisj t f N hsf f (Or.inl rfl)
      rcases hw with ⟨x, hx, v, hv, rfl⟩ | rfl | rfl
      · have hnv : v ≠ f := fun e => hsd.2.2.1 (e ▸ hvs x hx v hv)
        simp [fldPath, rowP, Path.overlaps, List.isPrefixOf, hnv, hnv.symm]
      · have hnx : nextF (V.pool t) ≠ f := (hsd.2.2.2.2.1 t).2.symm
        simp [fldPath, rowP, Path.overlaps, List.isPrefixOf, hnx, hnx.symm]
      · exact overlaps_of_root_ne (by simpa [fldPath, rowP] using (hA.pool t po hpo).sep b (List.mem_append_right _ hb)))
    hf' hpool'⟩
  rcases hw with h | h | h
  · exact Or.inl (hW1 w h)
  · rw [h]; exact Or.inl rfl
  · exact Or.inr h

/-- **Giving a row back to a root-owned pool, on the database.** -/
theorem pool_delete (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.AbsF m s F) {t : Fin V.np}
    (hroot : V.poolOwn t = .root) (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p) {b : Nat} (hb : b ∈ s.live t (.glob V.g))
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") (argsV (V.pool t) V.gP ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.dealloc s t b) :=
  pool_deleteAt hN hZ hA (by simp [VSch.OwnerK, hroot]) hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d

section rules

variable {q : Program} {T : Nat → Prop} {loc : Env} {Q : State V.np V.ni → Env → Outcome → Prop} {as : List Stmt}

/-- **Giving a row back (root-owned pool)**: `<pool>_Delete(x)`; the block goes on without the row. -/
theorem vex_delete (hN : V.NamesOk) (hZ : V.ZeroOk) (hE : ExtOf p q) {d : Nat} {t : Fin V.np}
    (hroot : V.poolOwn t = .root) (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p) {b : Nat} (hb : b ∈ s.live t (.glob V.g))
    (hout : ∀ k o, b ∉ s.ix k o) (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t)
    {args : List Expr} (hargs : V.VArgs s loc args [.ptr (rowP b)])
    (hk : V.VEx q (cl q (d + 2)) as (V.dealloc s t b) loc Q T) :
    V.VEx q (cl q (d + 2)) (.call none ((V.pool t).fn "Delete") args :: as) s loc Q T := by
  intro m ⟨F, hA⟩
  obtain ⟨m', hc, hA'⟩ := pool_delete hN hZ hA hroot hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d
  have hargsV : argsV (V.pool t) V.gP = [] := by unfold argsV; rw [hZ.root hroot]
  rw [hargsV, List.nil_append] at hc
  exact vex_step (x_call_none (hargs m ⟨F, hA⟩) (callAt_extOf hE hc)) (callAt_io V.hf hc) hA' hk

end rules

end frame

end Amcc.View
