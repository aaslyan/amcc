import Amcc.View.Abs

/-!
# The frame: what an operation's writes leave alone

`Wr A m m' WS WB` says an operation from `m` to `m'` wrote only the object
fields `WS` and the whole blocks `WB` (each new, or an array of records named
in `A`). For each part of `Abs` this module states what it reads and that it
is kept when no written field clashes with a read one: a pool (`pool_keep`),
a value field (`Wr.agree`), an index's representation at one owner
(`rep_keep`), a row's readiness (`ready_keep`), and an index's blocks
(`aux_keep`). The operations then prove `Abs` after a call by keeping every
part they do not change, each by one of these.

Ported from the exchange's `Store/A/Keep.lean` and `Facts.lean` (one schema),
here for every schema.
-/

namespace Amcc.View

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.Xref
open Amcc.Gen.Tpool (rowP)

/-- An operation's writes: object fields `WS`, whole blocks `WB`. -/
structure Wr (A : List Ident) (m m' : Mem) (WS : Obj → Ident → Prop) (WB : Nat → Prop) : Prop where
  pw : ∃ W : Path → Prop, PWrites W m m' ∧ ∀ w, W w → WFp WS WB w
  blk : ∀ b, WB b → BlkOK A m b
  fresh : m.Fresh
  fresh' : m'.Fresh

section wr

variable {A : List Ident}

/-- Writes in sequence. -/
theorem Wr.trans {m1 m2 m3 : Mem} {WS : Obj → Ident → Prop} {WB : Nat → Prop}
    (h1 : Wr A m1 m2 WS WB) (h2 : Wr A m2 m3 WS WB) : Wr A m1 m3 WS WB := by
  obtain ⟨⟨W1, p1, s1⟩, b1, f1, -⟩ := h1
  obtain ⟨⟨W2, p2, s2⟩, -, -, f3⟩ := h2
  exact ⟨⟨fun w => W1 w ∨ W2 w, (p1.mono (fun _ h => Or.inl h)).trans (p2.mono (fun _ h => Or.inr h)),
    fun w hw => hw.elim (s1 w) (s2 w)⟩, b1, f1, f3⟩

theorem Wr.mono {m m' : Mem} {WS WS' : Obj → Ident → Prop} {WB WB' : Nat → Prop} (h : Wr A m m' WS WB)
    (hs : ∀ x f, WS x f → WS' x f) (hb : ∀ b, WB b → WB' b) (hb' : ∀ b, WB' b → BlkOK A m b) :
    Wr A m m' WS' WB' := by
  obtain ⟨⟨W, p, s⟩, -, f, f'⟩ := h
  refine ⟨⟨W, p, fun w hw => ?_⟩, hb', f, f'⟩
  rcases s w hw with ⟨x, g, hx, e⟩ | ⟨b, hb0, e⟩
  · exact Or.inl ⟨x, g, hs x g hx, e⟩
  · exact Or.inr ⟨b, hb b hb0, e⟩

/-- A field write is a write of that field. -/
theorem Wr.wrP {m : Mem} (hf : m.Fresh) (x : Obj) (f : Ident) (v : Value) :
    Wr A m (wrP m x.path f v) (fun y g => y = x ∧ g = f) (fun _ => False) := by
  refine ⟨⟨fun w => w = fldPath x.path f, ⟨by rw [wrP_next]; exact Nat.le_refl _,
    fun r hr _ => readMem_wrP_of (hr _ rfl)⟩, fun w hw => Or.inl ⟨x, f, ⟨rfl, rfl⟩, hw⟩⟩,
    fun _ h => h.elim, hf, ThashC.wrP_fresh hf _ _ _⟩

/-- **Fields read and not written keep their values.** -/
theorem Wr.agree {m m' : Mem} {WS RS : Obj → Ident → Prop} {WB : Nat → Prop} (hw : Wr A m m' WS WB)
    (hd : NoClash WS RS) (hr : ∀ y g, RS y g → (readMem m (fldPath y.path g)).isSome)
    (he : ∀ y g, RS y g → AFree A y g) : ∀ y g, RS y g → rdP m' y.path g = rdP m y.path g := by
  obtain ⟨⟨W, p, s⟩, hb, hf, -⟩ := hw
  exact keep (A := A) (P := fun m'' => ∀ y g, RS y g → rdP m'' y.path g = rdP m y.path g)
    (fun _ h y g hy => h _ ⟨y, g, hy, rfl⟩) p s hd hb hr he hf

end wr

/-- A record array of names `F` is one of names `F'` when `F ⊆ F'`. -/
theorem ElemV.mono {F F' : List Ident} (h : ∀ f ∈ F, f ∈ F') : ∀ {v : Value}, ElemV F v → ElemV F' v
  | .null, _ => trivial
  | .ptr _, _ => trivial
  | .strct _, hv => fun fv hfv => ⟨h _ (hv fv hfv).1, (hv fv hfv).2⟩
  | .u8 _, hv | .u32 _, hv | .u64 _, hv | .bool _, hv | .arr _, hv => hv.elim

namespace VSch

variable {p : Program} (V : VSch p)

/-- Every index's record names: the blocks an operation may write whole hold records of these. -/
def A : List Ident := (List.finRange V.ni).flatMap fun k => (V.ix k).auxF

theorem auxF_sub_A (k : Fin V.ni) : ∀ f ∈ (V.ix k).auxF, f ∈ V.A := fun _ hf =>
  List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hf⟩

/-- What index `k`'s representation at `o` reads by name in `s`. -/
def repRS (s : State V.np V.ni) (k : Fin V.ni) (o : Obj) (y : Obj) (g : Ident) : Prop :=
  (y = o ∧ g ∈ (V.ix k).on) ∨ (∃ b ∈ s.ix k o, y = .row b ∧ g ∈ (V.ix k).rn)

/-- An owner is a row, an inline element or the root: never an array element. -/
theorem owner_afree {s : State V.np V.ni} {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o) (B : List Ident) (g : Ident) :
    AFree B o g := by
  unfold Owner at ho
  split at ho
  · subst ho; exact AFree.glob B _ g
  · obtain ⟨b, -, rfl⟩ := ho; exact AFree.row B b g
  · obtain ⟨b, -, i, -, rfl⟩ := ho; exact AFree.inl B _ _ _ g

end VSch

section keeps

variable {p : Program} {V : VSch p} {m m' : Mem} {s : State V.np V.ni} {F : Fin V.np → List Nat}
  {WS : Obj → Ident → Prop} {WB : Nat → Prop}

/-- **A pool is kept** by writes to no field of its head and no part of a free row. -/
theorem pool_keep {t : Fin V.np} {L : List Nat} (hw : Wr V.A m m' WS WB)
    (hr : Tpool.PoolRep (V.pool t) V.structs m V.gP (F t) L)
    (hx : ∀ x f, WS x f → (x = .glob V.g → f ≠ Tpool.freeF (V.pool t)) ∧
      (∀ i, x ≠ .inl (.glob V.g) (Tpool.freeF (V.pool t)) i) ∧ ∀ b ∈ F t, x.path.root ≠ .blk b) :
    Tpool.PoolRep (V.pool t) V.structs m' V.gP (F t) L := by
  obtain ⟨⟨W, pw, sw⟩, hb, hf, hf'⟩ := hw
  have hk : ∀ r, (∀ w, W w → w.overlaps r = false) → (readMem m r).isSome → readMem m' r = readMem m r :=
    fun r h1 h2 => pw.2 r h1 h2
  have hfree : ∀ b ∈ F t, ∀ st, (readMem m (pathApp (rowP b) st)).isSome →
      readMem m' (pathApp (rowP b) st) = readMem m (pathApp (rowP b) st) := by
    intro b hbF st hs
    refine hk _ (fun w hww => overlaps_of_root_ne ?_) hs
    rcases sw w hww with ⟨x, f, hxf, rfl⟩ | ⟨b', hbb, rfl⟩
    · simpa [pathApp, rowP, fldPath] using (hx _ _ hxf).2.2 b hbF
    · simp only [pathApp, rowP, ne_eq, Root.blk.injEq]
      intro e; subst b'
      have hrd := Tpool.FreeSeg.readable hr.seg b hbF
      rcases hb b hbb with hn | ⟨vs, hvs, hp⟩
      · have := readMem_root_lt hf (P := fldPath (rowP b) (Tpool.nextF (V.pool t))) rfl hrd; omega
      · exact fld_not_elemarr' hvs hp hrd (fun i st h => by simp [rowP] at h) rfl
  refine ⟨?_, hr.seg.frame (fun b hbF => ?_), fun b hbF w hw' => ?_, hr.nodup,
    fun b hbL => Nat.lt_of_lt_of_le (hr.lt b hbL) pw.1, hr.sep, hf'⟩
  · have := hr.head
    simp only [rdP] at this ⊢
    refine (hk _ (fun w hww => ?_) (by rw [this]; rfl)).trans this
    rcases sw w hww with ⟨x, f, hxf, rfl⟩ | ⟨b, -, rfl⟩
    · cases x with
      | glob g =>
        by_cases e : g = V.g
        · subst e; exact fldPath_ne_disjoint ((hx _ _ hxf).1 rfl)
        · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
      | row a => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | inl r a i =>
        cases r with
        | blk b => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
        | glob g =>
          by_cases e : g = V.g
          · subst e
            have hne := (hx _ _ hxf).2.1 i
            simp only [Obj.path, fldPath, VSch.gP, Path.overlaps]
            by_cases ha : a = Tpool.freeF (V.pool t)
            · subst ha; exact absurd rfl hne
            · simp [List.isPrefixOf, Ne.symm ha]
          · exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP, e])
        | ro g => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
      | elem a i => exact overlaps_of_root_ne (by simp [Obj.path, fldPath, VSch.gP])
    · exact overlaps_of_root_ne (by simp [fldPath, VSch.gP])
  · have := hfree b hbF [.fld (Tpool.nextF (V.pool t))] (by
      have := Tpool.FreeSeg.readable hr.seg b hbF
      simpa [rdP, fldPath, pathApp, rowP] using this)
    simpa [rdP, fldPath, pathApp, rowP] using this
  · rw [hfree b hbF w.1 (hr.clear b hbF w hw')]; exact hr.clear b hbF w hw'

/-- **An index's representation at an owner is kept** by writes that clash
with none of its fields and write none of its blocks whole. -/
theorem rep_keep (hA : V.AbsF m s F) {k : Fin V.ni} {o : Obj} (ho : V.Owner s k o)
    (hw : Wr V.A m m' WS WB) (hd : NoClash WS (V.repRS s k o))
    (hwo : ∀ x f, WS x f → (∃ g, (readMem m (fldPath x.path g)).isSome ∧ AFree V.A x g) ∨
      ∃ b, x.path.root = .blk b ∧ m.next ≤ b)
    (hbb : ∀ b, WB b → ¬ (V.ix k).aux m o.path ⟨.blk b, []⟩) :
    (V.spec s k).Rep m' o.path (V.viewOf s k o) := by
  have hR := hA.rep k o ho
  have hon : (V.spec s k).on = (V.ix k).on := (V.ix k).on_eq _
  have hrn : (V.spec s k).rn = (V.ix k).rn := (V.ix k).rn_eq _
  have hax : (V.spec s k).aux = (V.ix k).aux := (V.ix k).aux_eq _
  have haf : (V.spec s k).auxF = (V.ix k).auxF := (V.ix k).auxF_eq _
  obtain ⟨⟨W, pw, sw⟩, hb, hf, -⟩ := hw
  have hag := keepB (A := V.A) (P := fun m'' => ∀ r, WFp (V.repRS s k o)
      (fun b => (V.ix k).aux m o.path ⟨.blk b, []⟩) r → readMem m'' r = readMem m r)
    (fun _ h => h) pw sw hd hb
    (fun y g hy => by
      rcases hy with ⟨rfl, hg⟩ | ⟨b, hb', rfl, hg⟩
      · exact (V.spec s k).repReadable hR _ (Or.inl ⟨y.path, g, rfl, hon ▸ hg, rfl⟩)
      · exact (V.spec s k).repReadable hR _ (Or.inr ⟨rowP b, g, ((V.ix k).rows_tv _ _ _).mpr (List.mem_map_of_mem hb'),
          hrn ▸ hg, rfl⟩))
    (fun y g hy => by
      rcases hy with ⟨rfl, -⟩ | ⟨b, -, rfl, -⟩
      · exact V.owner_afree ho _ g
      · exact AFree.row _ b g)
    (fun b hb' => by
      obtain ⟨b', vs, e, hvs, hp⟩ := (V.spec s k).auxPtr hR _ (hax ▸ hb')
      simp only [Path.mk.injEq, Root.blk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact ⟨vs, hvs, fun v hv => ElemV.mono (fun f hf => V.auxF_sub_A k f (haf ▸ hf)) (hp v hv)⟩)
    hwo (fun b b' h1 h2 e => hbb b h1 (e ▸ h2)) hf
  refine (V.spec s k).repReads hR (fun r hr => hag r ?_)
  rcases hr with ⟨x, g, rfl, hg, rfl⟩ | ⟨x, g, hx, hg, rfl⟩ | hx
  · exact Or.inl ⟨o, g, Or.inl ⟨rfl, hon ▸ hg⟩, rfl⟩
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
    exact Or.inl ⟨.row b, g, Or.inr ⟨b, hb', rfl, hrn ▸ hg⟩, rfl⟩
  · obtain ⟨b', vs, rfl, -, -⟩ := (V.spec s k).auxPtr hR _ hx
    exact Or.inr ⟨b', hax ▸ hx, rfl⟩

/-- **A row's readiness for an index is kept** by writes that clash with none of its fields. -/
theorem ready_keep {k : Fin V.ni} {b : Nat} (hw : Wr V.A m m' WS WB)
    (hr : (V.ix k).RReady (V.key s k) m (rowP b))
    (hd : NoClash WS (fun y g => y = .row b ∧ g ∈ (V.ix k).rn)) :
    (V.ix k).RReady (V.key s k) m' (rowP b) := by
  have hrn : (V.spec s k).rn = (V.ix k).rn := (V.ix k).rn_eq _
  have hS : (V.spec s k).Ready m (rowP b) ((V.ix k).tv _ []) (rowP b) := ((V.ix k).ready_tv _ _ _ _ _).mpr hr
  have hag := hw.agree hd (fun y g ⟨e, hg⟩ => by
      subst e; exact (V.spec s k).readyReadable hS _ ⟨rowP b, g, rfl, hrn ▸ hg, rfl⟩)
    (fun y g ⟨e, _⟩ => by subst e; exact AFree.row _ b g)
  refine (V.ix k).rready_reads _ m m' _ hr (fun r ⟨x, g, hx, hg, e⟩ => ?_)
  subst hx; subst e
  exact hag (.row b) g ⟨rfl, hrn ▸ hg⟩

/-- **An index's blocks at an owner are kept** by writes to none of the owner's names. -/
theorem aux_keep {k : Fin V.ni} {o : Obj} (hR : (V.spec s k).Rep m o.path (V.viewOf s k o))
    (ho : V.Owner s k o) (hw : Wr V.A m m' WS WB)
    (hd : NoClash WS (fun y g => y = o ∧ g ∈ (V.ix k).on)) :
    ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
  have hon : (V.spec s k).on = (V.ix k).on := (V.ix k).on_eq _
  have hax : (V.spec s k).aux = (V.ix k).aux := (V.ix k).aux_eq _
  have hag := hw.agree hd (fun y g ⟨e, hg⟩ => by
      subst e; exact (V.spec s k).repReadable hR _ (Or.inl ⟨y.path, g, rfl, hon ▸ hg, rfl⟩))
    (fun y g ⟨e, _⟩ => by subst e; exact V.owner_afree ho _ g)
  have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path) (fun r ⟨x, g, hx, hg, e⟩ => by
    subst hx; subst e; exact hag o g ⟨rfl, hon ▸ hg⟩)
  rw [hax] at this
  exact this

/-! ## The arrays -/

/-- A path that starts with a field step never overlaps one that starts with an index step. -/
theorem fld_idx_disj (r r' : Root) (f : Ident) (i : Nat) (s1 s2 : List PathStep) :
    (⟨r, .fld f :: s1⟩ : Path).overlaps ⟨r', .idx i :: s2⟩ = false := by
  simp only [Path.overlaps, List.isPrefixOf, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
  right; simp

/-- A field of an object other than an array element starts with a field step, so it never
overlaps a path into an array block's elements. -/
theorem obj_fld_idx {x : Obj} (hx : ∀ b i, x ≠ .elem b i) (f : Ident) (b i : Nat) (st : List PathStep) :
    (fldPath x.path f).overlaps ⟨.blk b, .idx i :: st⟩ = false := by
  cases x with
  | row a => simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf]
  | glob g => simp [Obj.path, fldPath, Path.overlaps]
  | inl r a j => cases r <;> simp [Obj.path, fldPath, Path.overlaps, List.isPrefixOf]
  | elem a j => exact absurd rfl (hx a j)

/-- A block holds a struct or an array, not both. -/
theorem blk_fld_idx' {m : Mem} {b : Nat} {f : Ident} {s1 : List PathStep} {i : Nat} {st : List PathStep}
    (h1 : (readMem m ⟨.blk b, .fld f :: s1⟩).isSome) (h2 : (readMem m ⟨.blk b, .idx i :: st⟩).isSome) : False := by
  simp only [readMem, Store.readPath, Store.rootVal, Mem.toStore] at h1 h2
  cases e : m.hp.get? b with
  | none => simp [e] at h1
  | some v =>
    simp only [e] at h1 h2
    cases v <;> simp [Value.getPath, Value.getStep] at h1 h2

theorem blk_fld_idx {m : Mem} {b : Nat} {f : Ident} {i : Nat} {st : List PathStep}
    (h1 : (readMem m ⟨.blk b, [.fld f]⟩).isSome) (h2 : (readMem m ⟨.blk b, .idx i :: st⟩).isSome) : False :=
  blk_fld_idx' h1 h2

/-- **An array keeps its representation** under writes overlapping neither its owner's three
fields nor its elements. -/
theorem ary_keep {c : FieldCtx} {structs : List StructDef} {o : Path} {B : Option Nat} {mx : Nat}
    {es : List Tary.Row} {m m' : Mem} {W : Path → Prop} (hr : Tary.RepB c structs m o B mx es)
    (hw : PWrites W m m')
    (hW : ∀ w, W w → (∀ f, (f = Tary.nF c ∨ f = Tary.mF c ∨ f = Tary.eF c) → w.overlaps (fldPath o f) = false) ∧
      ∀ b, B = some b → ∀ i < mx, w.overlaps (Tary.elemP b i) = false ∧
        ∀ z ∈ Tpool.Zw structs c.elem, w.overlaps (pathApp (Tary.elemP b i) z.1) = false) :
    Tary.RepB c structs m' o B mx es := by
  refine Tary.rep_reads o B mx es m m' (fun r hr' => hw.2 r (fun w hww => ?_) ?_) hr
  · rcases hr' with rfl | rfl | rfl | ⟨b, hB, i, hi, rfl | ⟨z, hz, rfl⟩⟩
    · exact (hW w hww).1 _ (Or.inl rfl)
    · exact (hW w hww).1 _ (Or.inr (Or.inl rfl))
    · exact (hW w hww).1 _ (Or.inr (Or.inr rfl))
    · exact ((hW w hww).2 b hB i hi).1
    · exact ((hW w hww).2 b hB i hi).2 z hz
  · rcases hr' with rfl | rfl | rfl | ⟨b, hB, i, hi, rfl | ⟨z, hz, rfl⟩⟩
    · have := hr.n; simp only [rdP] at this; rw [this]; rfl
    · have := hr.max; simp only [rdP] at this; rw [this]; rfl
    · have := hr.elems; simp only [rdP] at this; rw [this]; rfl
    · exact ((hr.arr b hB).1 i hi).1
    · exact ((hr.arr b hB).1 i hi).2 z hz

/-- An array's block is no block of records of names `F`, when its elements have a leaf named outside `F`. -/
theorem ary_not_arr {c : FieldCtx} {structs : List StructDef} {o : Path} {B : Option Nat} {mx : Nat}
    {es : List Tary.Row} {m : Mem} (hr : Tary.RepB c structs m o B mx es) {b : Nat} (hB : B = some b)
    {i : Nat} (hi : i < mx) {F : List Ident}
    (hl : ∃ z ∈ Tpool.Zw structs c.elem, ∃ st g, z.1 = st ++ [.fld g] ∧ g ∉ F)
    {b' : Nat} {vs : List Value} (hb' : readMem m ⟨.blk b', []⟩ = some (.arr vs)) (hp : ∀ v ∈ vs, ElemV F v) :
    b ≠ b' := by
  obtain ⟨z, hz, st, g, hst, hg⟩ := hl
  have hrd := ((hr.arr b hB).1 i hi).2 z hz
  rw [hst] at hrd
  have := fld_not_elemarr hb' hp (x := pathApp (Tary.elemP b i) st) (f := g)
    (by simpa [pathApp, fldPath, Tary.elemP] using hrd) hg
  simpa [pathApp, Tary.elemP] using this

end keeps

end Amcc.View
