import Amcc.Gen.OhashFind

/-!
# The open `Thash`: the memory after an insert

`InsertMaybe`, past its probe, writes the row and its hash into the empty
slot the probe stopped at, sets the row's flag and counts it. This module
proves, as a statement about memory alone, that those four writes take the
representation of `rs` to that of `q :: rs` (`ins_final`): the table gains
`q` at that slot (`Ohash.insert_at`), and nothing the representation reads
of the other rows, of the owner or of the other slots moves.

Also here: the distinctness of the field's names (`Valid`), and the footprint
of a write into a fresh block (`PWrites.wrP_fresh`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV overlaps_root_ne)
open Amcc.Gen.Ohash (wrap dist slot HashOK insert_at slot_set_self slot_set_ne)

/-- A write inside a block at or past the counter keeps every path readable
before it. -/
theorem Ins.PWrites.wrP_fresh {W : Path → Prop} {m M : Mem} (h : PWrites W m M) (hf : m.Fresh) {P : Path} {b : Nat}
    (hP : P.root = .blk b) (hb : m.next ≤ b) (f : Ident) (w : Value) : PWrites W m (wrP M P f w) := by
  refine ⟨by rw [wrP_next]; exact h.1, fun r hr hs => ?_⟩
  have : r.root ≠ .blk b := by
    intro e
    simp only [readMem, Store.readPath, Mem.toStore, e, Store.rootVal] at hs
    rw [hf b hb] at hs; simp at hs
  rw [readMem_wrP_of (overlaps_root_ne (by simp [fldPath, hP]; exact Ne.symm this))]
  exact h.2 r hr hs

/-- The table invariant does not care how the index is listed. -/
theorem Ins.HashOK.perm {T : List (Option Path)} {n : Nat} {hv : Path → Nat} {idx idx' : List Path}
    (h : HashOK T n hv idx) (hp : idx.Perm idx') : HashOK T n hv idx' where
  len := h.len
  cnt := by rw [h.cnt, hp.length_eq]
  perm := h.perm.trans hp
  nodup := hp.nodup_iff.mp h.nodup
  pc := h.pc

theorem Ins.ofNat_succ {n : Nat} (h : n + 1 < 2 ^ 32) : UInt32.ofNat n + 1 = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt h]
  show (n + 1) % 2 ^ 32 = n + 1
  exact Nat.mod_eq_of_lt h

/-- A field read over a write to another field of a separated object. -/
theorem Ins.rdP_wrP_other {m : Mem} {a r : Path} {f g : Ident} {w : Value} (hs : Sep a r) (h : a = r → f ≠ g) :
    rdP (wrP m a f w) r g = rdP m r g :=
  readMem_wrP_of (ThashC.fld_nov hs h)

namespace Oh

variable (t : Oh)

/-- The field's six names, two by two distinct (from `Valid`). -/
structure Distinct : Prop where
  key_hv : t.key ≠ t.hv
  key_inl : t.key ≠ t.inl
  hv_inl : t.hv ≠ t.inl
  row_par : ∀ f ∈ t.rowFields, ∀ g ∈ t.parFields, f ≠ g
  sE_sN : t.sE ≠ t.sN
  sE_cnt : t.sE ≠ t.cnt
  sN_cnt : t.sN ≠ t.cnt

theorem Valid.distinct {t : Oh} (hv : t.Valid) : t.Distinct := by
  have hne : ∀ {f g : Ident}, f ∈ t.rowFields ++ t.parFields → g ∈ t.rowFields ++ t.parFields →
      (t.rowFields ++ t.parFields).idxOf f ≠ (t.rowFields ++ t.parFields).idxOf g → f ≠ g := by
    intro f g _ _ h e; exact h (by rw [e])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro e; unfold Valid rowFields parFields at hv; rw [e] at hv; simp at hv)
    | (intro f hf g hg e
       simp only [rowFields, parFields, List.mem_cons, List.not_mem_nil, or_false] at hf hg
       unfold Valid rowFields parFields at hv
       rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> (rw [e] at hv; simp at hv))

/-- **The four writes of a successful insert.** On the representation of
`rs` with the table `T` in block `b`, a row `q` (not in `rs`, outside the
block, its key `kq` held by no row of `rs`, its stored hash its key's, its
flag clear) written into the empty slot `u` its probe stopped at, with its
hash; then its flag set and the count incremented: the memory holds
`q :: rs`. -/
theorem ins_final (hd : t.Distinct) {m : Mem} {o q : Path} {rs : List Path} {j b u : Nat} {T : List (Option Path)}
    {kvq : Value} {kq : Nat} (hj2 : 2 ≤ j) (hj : j ≤ 30)
    (hsN : rdP m o t.sN = some (.u32 (UInt32.ofNat (2 ^ j))))
    (hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)))
    (hsE : rdP m o t.sE = some (.ptr ⟨.blk b, []⟩)) (hTl : T.length = 2 ^ j) (hT : t.Tab m b T)
    (hsl : Slots m b (2 ^ j)) (hob : o.root ≠ .blk b) (hrb : ∀ r ∈ rs, r.root ≠ .blk b)
    (hok : HashOK T rs.length (t.hvN m) rs) (hrows : ∀ r ∈ rs, t.Row m r)
    (hkeys : rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b)) (hsep : SepOn o (q :: rs)) (hq : q ∉ rs)
    (hqb : q.root ≠ .blk b) (hqkey : rdP m q t.key = some kvq) (hkq : decKey t.kt (some kvq) = some kq)
    (hqhv : rdP m q t.hv = some (.u32 (hashV kvq))) (hqin : rdP m q t.inl = some (.bool false))
    (hnone : ∀ a ∈ rs, t.keyN m a ≠ some kq) (hul : u < 2 ^ j) (hus : slot T u = none)
    (hpre : ∀ d < dist (2 ^ j) ((hashV kvq).toNat % 2 ^ j) u,
      (slot T (wrap (2 ^ j) ((hashV kvq).toNat % 2 ^ j) d)).isSome)
    (hroom : rs.length + 1 < 2 ^ j) (hcap : rs.length + 3 < 2 ^ 29) :
    t.Rep (wrP (wrP (wrP (wrP m (slotP b u) Ohash.rowF (.ptr q)) (slotP b u) Ohash.hcF (.u32 (hashV kvq)))
      q t.inl (.bool true)) o t.cnt (.u32 (UInt32.ofNat rs.length + 1))) o (q :: rs) := by
  generalize hm1 : wrP m (slotP b u) Ohash.rowF (.ptr q) = m1
  generalize hm2 : wrP m1 (slotP b u) Ohash.hcF (.u32 (hashV kvq)) = m2
  generalize hm3 : wrP m2 q t.inl (.bool true) = m3
  generalize hm4 : wrP m3 o t.cnt (.u32 (UInt32.ofNat rs.length + 1)) = m4
  have hSq : ∀ x ∈ rs, Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSo : ∀ x, x = q ∨ x ∈ rs → Sep o x := fun x hx => hsep o x (Or.inl rfl) (Or.inr (by
    rcases hx with rfl | hx
    · simp
    · simp [hx]))
  have hqne : ∀ x ∈ rs, q ≠ x := fun x hx e => hq (e ▸ hx)
  -- a field outside the block, apart from `q`'s flag and the owner's count, reads the same
  have hkeep : ∀ x g, x.root ≠ .blk b → (fldPath q t.inl).overlaps (fldPath x g) = false →
      (fldPath o t.cnt).overlaps (fldPath x g) = false → rdP m4 x g = rdP m x g := fun x g hx h3 h4 => by
    rw [← hm4, ← hm3, ← hm2, ← hm1]
    show readMem _ (fldPath x g) = readMem _ (fldPath x g)
    rw [readMem_wrP_of h4, readMem_wrP_of h3,
      readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hx)),
      readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hx))]
  have hnoQ : ∀ x ∈ rs, ∀ g, (fldPath q t.inl).overlaps (fldPath x g) = false := fun x hx g =>
    ThashC.fld_nov (hSq x hx) (fun e => absurd e (hqne x hx))
  have hnoO : ∀ x, x = q ∨ x ∈ rs → ∀ g ∈ t.rowFields, (fldPath o t.cnt).overlaps (fldPath x g) = false :=
    fun x hx g hg => ThashC.fld_nov (hSo x hx) (fun _ e => hd.row_par g hg t.cnt (by simp [parFields]) e.symm)
  have hrowR : ∀ x ∈ rs, ∀ g ∈ t.rowFields, rdP m4 x g = rdP m x g := fun x hx g hg =>
    hkeep x g (hrb x hx) (hnoQ x hx g) (hnoO x (Or.inr hx) g hg)
  have hO : ∀ g ∈ t.parFields, g ≠ t.cnt → rdP m4 o g = rdP m o g := fun g hg hgc =>
    hkeep o g hob (ThashC.fld_nov (hSo q (Or.inl rfl)).symm (fun _ e => hd.row_par t.inl (by simp [rowFields]) g hg e))
      (fldPath_ne_disjoint (Ne.symm hgc))
  have hqk : ∀ g ∈ t.rowFields, g ≠ t.inl → rdP m4 q g = rdP m q g := fun g hg hgi =>
    hkeep q g hqb (fldPath_ne_disjoint (Ne.symm hgi)) (hnoO q (Or.inl rfl) g hg)
  have hqin4 : rdP m4 q t.inl = some (.bool true) := by
    rw [← hm4, Ins.rdP_wrP_other (hSo q (Or.inl rfl)) (fun _ => (hd.row_par t.inl (by simp [rowFields]) t.cnt (by simp [parFields])).symm),
      ← hm3]
    refine rdP_wrP_self ?_ _
    rw [← hm2, ← hm1]
    show (readMem _ (fldPath q t.inl)).isSome
    rw [readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hqb)),
      readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hqb))]
    show (rdP m q t.inl).isSome; rw [hqin]; rfl
  have hqhv4 : rdP m4 q t.hv = some (.u32 (hashV kvq)) := by
    rw [hqk _ (by simp [rowFields]) hd.hv_inl]; exact hqhv
  have hqkey4 : rdP m4 q t.key = some kvq := by
    rw [hqk _ (by simp [rowFields]) hd.key_inl]; exact hqkey
  have hkey4 : ∀ x ∈ rs, t.keyN m4 x = t.keyN m x := fun x hx => by
    unfold keyN; rw [hrowR x hx _ (by simp [rowFields])]
  have hhvN : ∀ x ∈ rs, t.hvN m4 x = t.hvN m x := fun x hx => by
    unfold hvN; rw [hrowR x hx _ (by simp [rowFields])]
  have hhvq4 : t.hvN m4 q = (hashV kvq).toNat := by unfold hvN; rw [hqhv4]
  have hhvq : t.hvN m q = (hashV kvq).toNat := by unfold hvN; rw [hqhv]
  have hkq4 : t.keyN m4 q = some kq := by unfold keyN; rw [hqkey4]; exact hkq
  -- the slots
  have hslot : ∀ i (g : Ident), rdP m4 (slotP b i) g = rdP m2 (slotP b i) g := by
    intro i g
    rw [← hm4, ← hm3]
    exact (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact hob))).trans
      (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact hqb)))
  have hdisj : ∀ i, i ≠ u → ∀ f g, (fldPath (slotP b u) f).overlaps (fldPath (slotP b i) g) = false := by
    intro i hiu f g
    simp [Path.overlaps, fldPath, Tary.elemP, List.isPrefixOf, hiu, Ne.symm hiu]
  have hTu := hT u (by rw [hTl]; exact hul)
  obtain ⟨-, hrowu, hcu, hcuv, -⟩ := hTu
  have hrow4u : rdP m4 (slotP b u) Ohash.rowF = some (.ptr q) := by
    rw [hslot u, ← hm2, rdP_wrP_fld _ _ (by decide), ← hm1]
    exact rdP_wrP_self (by rw [hrowu]; rfl) _
  have hhc4u : rdP m4 (slotP b u) Ohash.hcF = some (.u32 (hashV kvq)) := by
    rw [hslot u, ← hm2]
    refine rdP_wrP_self ?_ _
    rw [← hm1, rdP_wrP_fld _ _ (by decide), hcuv]; rfl
  have hother : ∀ i, i ≠ u → ∀ g ∈ slotNames, rdP m4 (slotP b i) g = rdP m (slotP b i) g := fun i hiu g hg => by
    rw [hslot i g, ← hm2, ← hm1]
    exact (readMem_wrP_of (hdisj i hiu _ _)).trans (readMem_wrP_of (hdisj i hiu _ _))
  -- the table
  have hok' : HashOK (T.set u (some q)) (rs.length + 1) (t.hvN m) (rs ++ [q]) :=
    insert_at hok hq (by rw [hTl]; exact hroom) (by rw [hTl]; exact hul) hus (by rw [hTl, hhvq]; exact hpre)
  have hok4 : HashOK (T.set u (some q)) (q :: rs).length (t.hvN m4) (q :: rs) := by
    refine (Ins.HashOK.perm hok' (List.perm_append_singleton q rs)).congr (fun a ha => ?_)
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hhvq4, hhvq]
    · exact hhvN a ha
  have hlen' : (T.set u (some q)).length = 2 ^ j := by rw [List.length_set, hTl]
  refine ⟨2 ^ j, T.set u (some q), by rw [hO _ (by simp [parFields]) hd.sN_cnt]; exact hsN, ?_,
    Or.inr ⟨⟨j, hj2, hj, rfl⟩, b, by rw [hO _ (by simp [parFields]) hd.sE_cnt]; exact hsE, hlen', fun i hi => ?_, ?_,
      hob, fun r hr => ?_, hok4⟩, fun r hr => ?_, ?_, hsep, by simp; omega⟩
  · have h3 : rdP m3 o t.cnt = rdP m o t.cnt := by
      rw [← hm3, ← hm2, ← hm1]
      exact ((readMem_wrP_of (ThashC.fld_nov (hSo q (Or.inl rfl)).symm
          (fun _ e => hd.row_par t.inl (by simp [rowFields]) t.cnt (by simp [parFields]) e))).trans
        (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hob)))).trans
        (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hob)))
    rw [← hm4, rdP_wrP_self (by rw [h3, hcnt]; rfl), Ins.ofNat_succ (show rs.length + 1 < 2 ^ 32 by omega)]
    rfl
  · rw [hlen'] at hi
    by_cases hiu : i = u
    · subst hiu
      refine ⟨Amcc.Gen.readMem_prefix (s := [.idx i]) (t := [.fld Ohash.rowF])
          (show (rdP m4 (slotP b i) Ohash.rowF).isSome by rw [hrow4u]; rfl),
        by rw [hrow4u, slot_set_self (by rw [hTl]; exact hi)]; rfl, hashV kvq, hhc4u, fun a ha => ?_⟩
      rw [slot_set_self (by rw [hTl]; exact hi)] at ha
      cases ha; rw [hhvq4]
    · obtain ⟨_, hr2, hc, hc2, hc3⟩ := hT i (by rw [hTl]; exact hi)
      have hr4 : rdP m4 (slotP b i) Ohash.rowF = rdP m (slotP b i) Ohash.rowF := hother i hiu _ (by simp [slotNames])
      refine ⟨Amcc.Gen.readMem_prefix (s := [.idx i]) (t := [.fld Ohash.rowF])
          (show (rdP m4 (slotP b i) Ohash.rowF).isSome by rw [hr4, hr2]; rfl),
        by rw [hr4, hr2, slot_set_ne (Ne.symm hiu)], hc, by rw [hother i hiu _ (by simp [slotNames])]; exact hc2,
        fun a ha => ?_⟩
      rw [slot_set_ne (Ne.symm hiu)] at ha
      rw [hc3 a ha, hhvN a (hok.mem.mpr ⟨i, ha⟩)]
  · rw [← hm4, ← hm3]
    refine Slots.wrP_other (Slots.wrP_other ?_ hqb _ _) hob _ _
    rw [← hm2, ← hm1]
    exact Slots.wrP_slot (Slots.wrP_slot hsl (by simp [slotNames]) (show LeafV (.ptr q) from trivial))
      (by simp [slotNames]) (show LeafV (.u32 (hashV kvq)) from trivial)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hqb
    · exact hrb r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hqin4, kvq, hqkey4, by rw [hkq]; rfl, hqhv4⟩
    · obtain ⟨h1, kv, h2, h3, h4⟩ := hrows r hr
      exact ⟨by rw [hrowR r hr _ (by simp [rowFields])]; exact h1, kv,
        by rw [hrowR r hr _ (by simp [rowFields])]; exact h2, h3,
        by rw [hrowR r hr _ (by simp [rowFields])]; exact h4⟩
  · rw [List.pairwise_cons]
    refine ⟨fun a ha => ?_, hkeys.imp_of_mem (fun {a b'} ha hb' hne => by rw [hkey4 a ha, hkey4 b' hb']; exact hne)⟩
    rw [hkq4, hkey4 a ha]
    exact fun e => hnone a ha e.symm

end Oh

end Amcc.Gen.OhashC
