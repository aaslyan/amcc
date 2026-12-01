import Amcc.View.Op

/-!
# Insert and remove, on the database

For every index of every schema: inserting a live row that is in no
instance of the index, at a live owner, either traps (a refused growth) or
returns and memory holds the database with the row added to that owner's
list (`ix_insert`); removing a member returns and memory holds the database
with the row erased from it (`ix_remove`). Nothing else in the database
changes: both are `op_frame` with the index's own call specification.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

theorem rowP_inj {a b : Nat} (h : rowP a = rowP b) : a = b := by simpa [rowP] using h

theorem mem_map_rowP {l : List Nat} {b : Nat} : rowP b ∈ l.map rowP ↔ b ∈ l := by
  constructor
  · intro h; obtain ⟨a, ha, e⟩ := List.mem_map.mp h; rwa [rowP_inj e] at ha
  · exact List.mem_map_of_mem

theorem map_rowP_erase (b : Nat) : ∀ l : List Nat, (l.map rowP).erase (rowP b) = (l.erase b).map rowP
  | [] => rfl
  | a :: l => by
    by_cases e : a = b
    · subst e; simp
    · have e' : rowP a ≠ rowP b := fun h => e (rowP_inj h)
      simp [List.erase_cons, e, e', map_rowP_erase b l]

theorem sep_rowP (a b : Nat) : Sep (rowP a) (rowP b) := by
  by_cases e : a = b
  · subst e; exact Sep.refl _
  · exact Or.inr (overlaps_of_root_ne (by simp [rowP, e]))

namespace VSch

variable {p : Program} (V : VSch p)

theorem mem_insN (k : Fin V.ni) (key : Path → Nat) (v : List Nat) (b r : Nat) :
    r ∈ (V.ix k).insN key v b ↔ r = b ∨ r ∈ v := by
  rw [← mem_map_rowP, (V.ix k).insN_map, (V.ix k).mem_insL, mem_map_rowP]
  exact ⟨fun h => h.imp_left rowP_inj, fun h => h.imp_left (congrArg rowP)⟩

theorem ownerAt (hN : V.NamesOk) {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) :
    OwnerAt (V.ixc k) o.path := by
  unfold Owner at ho
  unfold OwnerAt
  cases hk : V.own k with
  | root => rw [hk] at ho; subst ho; rw [hN.root k hk]; rfl
  | rootInl _ _ | rootSub _ _ | rows _ | inl _ _ _ | sub _ _ _ =>
    rw [hN.nonroot k (by rw [hk]; intro h; cases h)]; trivial

/-- An owner and the live rows of its index's element pool are separate. -/
theorem owner_sep (hN : V.NamesOk) {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat} (hA : V.AbsF m s F)
    {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) {a : Nat} (ha : a ∈ V.allLive s (V.elem k)) :
    Sep o.path (rowP a) := by
  unfold Owner at ho
  cases hk : V.own k with
  | root => rw [hk] at ho; subst ho; exact Or.inr (overlaps_of_root_ne (by simp [rowP]))
  | rootInl _ _ => rw [hk] at ho; obtain ⟨_, -, rfl⟩ := ho; exact Or.inr (overlaps_of_root_ne (by simp [rowP]))
  | rootSub _ _ => rw [hk] at ho; subst ho; exact Or.inr (overlaps_of_root_ne (by simp [rowP]))
  | rows t => rw [hk] at ho; obtain ⟨b, -, rfl⟩ := ho; exact sep_rowP b a
  | inl t f n =>
    rw [hk] at ho
    obtain ⟨b, hb, i, -, rfl⟩ := ho
    have hba : b ≠ a := fun e => hN.inlElem k t f n hk (V.live_apart hN.poolOrd hA.nodup hA.pempty ha (e ▸ hb))
    exact Or.inr (overlaps_of_root_ne (by simp [rowP, hba]))
  | sub t f fs =>
    rw [hk] at ho
    obtain ⟨b, hb, rfl⟩ := ho
    have hba : b ≠ a := fun e => hN.subElem k t f fs hk (V.live_apart hN.poolOrd hA.nodup hA.pempty ha (e ▸ hb))
    exact Or.inr (overlaps_of_root_ne (by simp [rowP, hba]))

end VSch

section ops

variable {p : Program} {V : VSch p} {m : Mem} {s : State V.np V.ni} {F : Fin V.np → Obj → List Nat}

/-- **Insert into an index, on the database, with the index kind's exact length bound.**
A live row of the element pool that is in no instance of index `k` goes in at the live
owner `o`, which either has room or belongs to a non-growing index (`Llist`, `Rbtree`);
the call returns. -/
theorem ix_insert_exact (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (V.ix k).okBound (s.ix k o).length)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o ∨ (V.ix k).noGrow = true ∨
      ∃ c, (V.ix k).roomC = some c ∧ (s.ix k o).length + 1 ≤ c)
    (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.AbsF m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) F := by
  have hRep := hA.rep k o ho
  have hrdy := hA.ready k b hb hout
  have hv : ∀ r ∈ s.ix k o, r ∈ V.allLive s (V.elem k) := fun r hr => hA.live k o r hr
  have hok : (V.spec s k).Ok o.path (V.viewOf s k o) (rowP b) := by
    refine (V.ix k).okOfExact _ _ _ _ ?_ (by simpa using hlen)
    have hS : ∀ x, (x = o.path ∨ x = rowP b ∨ x ∈ (s.ix k o).map rowP) →
        x = o.path ∨ ∃ a ∈ V.allLive s (V.elem k), x = rowP a := by
      rintro x (rfl | rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact Or.inr ⟨a, hv a ha, rfl⟩
    intro x y hx hy
    rcases hS x hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hS y hy with rfl | ⟨c, hc, rfl⟩
    · exact Sep.refl _
    · exact V.owner_sep hN hA ho hc
    · exact (V.owner_sep hN hA ho ha).symm
    · exact sep_rowP a c
  have hown := V.ownerAt hN ho
  obtain ⟨m1, r1, hc1, hr1, hb1⟩ : ∃ m' r, callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
      (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', r) ∧
      (V.ix k).room m' o.path = (V.ix k).room m o.path ∧ (V.ix k).blk m' o.path = (V.ix k).blk m o.path := by
    rcases hroom with h | hng | ⟨c, hc, h⟩
    · exact (V.ix k).insRoom (V.key s k) m o.path _ (rowP b) d hA.fresh hown hRep hrdy hok
        (by rw [hA.room k o ho]; simpa using h)
    · exact (V.ix k).insNoGrow hng (V.key s k) m o.path _ (rowP b) d hA.fresh hown hRep hrdy hok
    · exact (V.ix k).insRoom (V.key s k) m o.path _ (rowP b) d hA.fresh hown hRep hrdy hok
        (by rw [(V.ix k).room_const c hc]; simpa using h)
  rw [← (V.ix k).kIns_eq (V.key s k)] at hc1 ⊢
  rcases (V.spec s k).insert d hA.fresh hown hRep (((V.ix k).ready_tv _ _ _ _ _).mpr hrdy) hfit hok with
    ⟨m', hc, hrep', -, hpw, haux⟩ | ⟨e, hc⟩
  · refine ⟨m', hc, ?_⟩
    rw [hc] at hc1; cases hc1
    have hf' := (callAt_fresh hc).2 hA.fresh
    have hmem := V.mem_insN k (V.key s k) (s.ix k o) b
    refine op_frame (R := fun r => r = b ∨ r ∈ s.ix k o) hN hA ho
      (fun r hr => hr.elim (fun e => e ▸ hb) (hv r))
      (fun r o' hr hr' => hr.elim (fun e => absurd (e ▸ hr') (hout o')) (fun h => hA.uniq k o' o r hr' h))
      (fun r hr => Or.inr hr)
      (fun r hr f hf => ?_) (hpw.mono (fun w hw => ?_)) hf' ?_ ?_
      (fun r hr => ((hmem r).mp hr).elim (fun e => e ▸ hb) (hv r))
      (fun r hr o' hne hr' => ((hmem r).mp hr).elim (fun e => hout o' (e ▸ hr'))
        (fun h => hne (hA.uniq k o' o r hr' h)))
      (fun r hr hn => absurd ((hmem r).mpr hr) hn) (hr1.trans (hA.room k o ho)) (hb1.trans (hA.iblk k o ho))
    · rcases hr with rfl | hr
      · exact (V.spec s k).readyReadable (((V.ix k).ready_tv _ _ o.path [] _).mpr hrdy) _
          ⟨rowP r, f, rfl, by rw [(V.ix k).rn_eq]; exact hf, rfl⟩
      · exact (V.spec s k).repReadable hRep _ (Or.inr ⟨rowP r, f,
          ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩)
    · rcases hw with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | hx
      · exact Or.inl ⟨_, f, rfl, by rw [← (V.ix k).on_eq (V.key s k)]; exact hf, rfl⟩
      · refine Or.inr (Or.inl ⟨x, f, ?_, by rw [← (V.ix k).wn_eq (V.key s k)]; exact hf, rfl⟩)
        rcases hx with rfl | hx
        · exact ⟨b, Or.inl rfl, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
          exact ⟨a, Or.inr ha, rfl⟩
      · exact Or.inr (Or.inr (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx))
    · rw [(V.ix k).insN_map, ← (V.ix k).ins_tv]; exact hrep'
    · intro w hw
      rw [← (V.ix k).aux_eq (V.key s k)] at hw ⊢
      exact haux w hw
  · rw [hc] at hc1; cases hc1

/-- **Insert into an index, on the database.** A live row of the element pool
that is in no instance of index `k` goes in at the live owner `o`, which has
room for it; the call returns. -/
theorem ix_insert (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ V.allLive s (V.elem k)) (hout : ∀ o', b ∉ s.ix k o')
    (hfit : (V.spec s k).Fit m o.path (V.viewOf s k o) (rowP b))
    (hlen : (s.ix k o).length + 3 < 2 ^ 29)
    (hroom : (s.ix k o).length + 1 ≤ s.cap k o ∨ ∃ c, (V.ix k).roomC = some c ∧ (s.ix k o).length + 1 ≤ c)
    (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn (V.spec s k).insOp)
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', (V.spec s k).insRet) ∧
      V.AbsF m' (s.setIx k o ((V.ix k).insN (V.key s k) (s.ix k o) b)) F :=
  ix_insert_exact hN hA ho hb hout hfit ((V.ix k).okBound_of_lt29 _ hlen) (hroom.imp_right Or.inr) d

/-- **Remove from an index, on the database.** A member of index `k` at `o`
leaves it; the call returns. -/
theorem ix_remove (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} {b : Nat}
    (ho : V.Owner s k o) (hb : b ∈ s.ix k o) (d : Nat) :
    ∃ m', callAt p (d + (V.ix k).kRem) m ((V.ixc k).fn "Remove")
        (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.AbsF m' (s.setIx k o ((s.ix k o).erase b)) F := by
  have hRep := hA.rep k o ho
  have hown := V.ownerAt hN ho
  rw [← (V.ix k).kRem_eq (V.key s k)]
  obtain ⟨m', hc, hrep', hrdy', -, hpw, haux⟩ := (V.spec s k).remove d hown hRep
    (((V.ix k).mem_tv _ _ _).mpr (mem_map_rowP.mpr hb))
  have ⟨hr1, hb1⟩ := (V.ix k).remRoom (V.key s k) m m' o.path _ (rowP b) d hown hRep (mem_map_rowP.mpr hb)
    (by rw [← (V.ix k).kRem_eq (V.key s k)]; exact hc)
  refine ⟨m', hc, ?_⟩
  have hf' := (callAt_fresh hc).2 hA.fresh
  refine op_frame (R := fun r => r ∈ s.ix k o) hN hA ho
    (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
    (fun r hr f hf => (V.spec s k).repReadable hRep _ (Or.inr ⟨rowP r, f,
      ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
    (hpw.mono (fun w hw => ?_)) hf' ?_ (fun w hw => ?_)
    (fun r hr => hA.live k o r (List.mem_of_mem_erase hr))
    (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' (List.mem_of_mem_erase hr)))
    (fun r hr hn => ?_) (hr1.trans (hA.room k o ho)) (hb1.trans (hA.iblk k o ho))
  · rcases hw with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | hx
    · exact Or.inl ⟨_, f, rfl, by rw [← (V.ix k).on_eq (V.key s k)]; exact hf, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
      exact Or.inr (Or.inl ⟨rowP a, f, ⟨a, ha, rfl⟩, by rw [← (V.ix k).wn_eq (V.key s k)]; exact hf, rfl⟩)
    · exact Or.inr (Or.inr (by rw [← (V.ix k).aux_eq (V.key s k)]; exact hx))
  · rw [← map_rowP_erase, ← (V.ix k).del_tv]; exact hrep'
  · rw [← (V.ix k).aux_eq (V.key s k)] at hw ⊢
    exact Or.inl (haux w hw)
  · have hrb : r = b := by
      refine Classical.byContradiction fun e => ?_
      exact hn ((List.mem_erase_of_ne e).mpr hr)
    subst hrb
    rw [(V.ix k).del_tv, (V.ix k).ready_tv] at hrdy'
    exact hrdy'

/-- **Reserving room in an index, on the database** (`AbsReserve(n)`, the hashes): the list
unchanged, the room at least `n`; or a trap exactly when the allocator refuses. -/
theorem ix_absReserve (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj}
    (ho : V.Owner s k o) (hr : (V.ix k).absRsv = true) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29)
    (hvn : (s.ix k o).length ≤ n.toNat) (d : Nat) :
    (∃ kt r, callAt p d m ((V.ixc k).fn "AbsReserve") (argsV (V.ixc k) o.path ++ [.u32 n]) = .error (.trap kt) ∧
      m.al.grant m.ah r = false) ∨
    ∃ m' c' b', callAt p d m ((V.ixc k).fn "AbsReserve") (argsV (V.ixc k) o.path ++ [.u32 n]) = .ok (m', none) ∧
      n.toNat ≤ c' ∧ V.AbsF m' (s.setIxCB k o (s.ix k o) c' b') F := by
  have hRep := hA.rep k o ho
  rcases (V.ix k).absRsvSpec hr (V.key s k) m o.path ((s.ix k o).map rowP) n d hA.fresh (V.ownerAt hN ho) hRep hn
    (by simpa using hvn) with ⟨kt, r, hc, hg⟩ | ⟨m', hc, hrep', hroom, hpw, haux⟩
  · exact Or.inl ⟨kt, r, hc, hg⟩
  refine Or.inr ⟨m', _, _, hc, hroom, op_frameB (R := fun r => r ∈ s.ix k o) hN hA ho
    (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
    (fun r hr f hf => (V.spec s k).repReadable hRep _ (Or.inr ⟨rowP r, f,
      ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
    (hpw.mono (fun w hw => ?_)) ((callAt_fresh hc).2 hA.fresh) hrep' haux
    (fun r hr => hA.live k o r hr) (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' hr))
    (fun r hr hn => absurd hr hn) rfl rfl⟩
  rcases hw with h | ⟨x, f, hx, hf, rfl⟩ | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inl ⟨rowP a, f, ⟨a, ha, rfl⟩, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

/-- **Reserving room for one more row, on the database** (`Reserve(1)`, the heaps): the list
unchanged, the room more than its length; or a trap exactly when the allocator refuses. -/
theorem ix_reserve1 (hN : V.NamesOk) (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj}
    (ho : V.Owner s k o) (hr : (V.ix k).rsv1 = true) (hn : (s.ix k o).length + 1 ≤ 2 ^ 29) (d : Nat) :
    (∃ kt r, callAt p d m ((V.ixc k).fn "Reserve") (argsV (V.ixc k) o.path ++ [.u32 (UInt32.ofNat 1)]) = .error (.trap kt) ∧
      m.al.grant m.ah r = false) ∨
    ∃ m' c' b', callAt p d m ((V.ixc k).fn "Reserve") (argsV (V.ixc k) o.path ++ [.u32 (UInt32.ofNat 1)]) = .ok (m', none) ∧
      (s.ix k o).length + 1 ≤ c' ∧ V.AbsF m' (s.setIxCB k o (s.ix k o) c' b') F := by
  have hRep := hA.rep k o ho
  rcases (V.ix k).rsv1Spec hr (V.key s k) m o.path ((s.ix k o).map rowP) d hA.fresh (V.ownerAt hN ho) hRep
    (by simpa using hn) with ⟨kt, r, hc, hg⟩ | ⟨m', hc, hrep', hroom, hpw, haux⟩
  · exact Or.inl ⟨kt, r, hc, hg⟩
  refine Or.inr ⟨m', _, _, hc, by simpa using hroom, op_frameB (R := fun r => r ∈ s.ix k o) hN hA ho
    (fun r hr => hA.live k o r hr) (fun r o' hr hr' => hA.uniq k o' o r hr' hr) (fun r hr => hr)
    (fun r hr f hf => (V.spec s k).repReadable hRep _ (Or.inr ⟨rowP r, f,
      ((V.ix k).rows_tv _ _ _).mpr (mem_map_rowP.mpr hr), by rw [(V.ix k).rn_eq]; exact hf, rfl⟩))
    (hpw.mono (fun w hw => ?_)) ((callAt_fresh hc).2 hA.fresh) hrep' haux
    (fun r hr => hA.live k o r hr) (fun r hr o' hne hr' => hne (hA.uniq k o' o r hr' hr))
    (fun r hr hn => absurd hr hn) rfl rfl⟩
  rcases hw with h | ⟨x, f, hx, hf, rfl⟩ | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inl ⟨rowP a, f, ⟨a, ha, rfl⟩, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

end ops

end Amcc.View
