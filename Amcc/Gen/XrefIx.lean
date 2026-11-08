import Amcc.Gen.XrefProof
import Amcc.Gen.LlistProof
import Amcc.Gen.RbtreeProof
import Amcc.Gen.ThashInsert
import Amcc.Gen.PtraryHIns
import Amcc.Gen.PtrIx

/-!
# The indexes `xref` composes

Each reftype that can index an element offers its `IxSpec`
(`Amcc/Gen/XrefProof.lean`), built from its own call specifications: what
`Rep` means, what `Insert` and `Remove` do to it, and which names they touch.
With these, `xrefMaybe_spec` and `unxref_spec` hold for any element whose
indexes are all of these reftypes.

* `Llist`: the view is the list of rows; a ready row has its links readable
  and its flag clear; an insert appends.
* `Rbtree`: the view is the rows in key order; the spec is given the key
  function (the rows' keys, read before the call), so an insert is
  `insertBy key`; a ready row decodes as a node, its links are readable, its
  flag is clear and its key is the one given. No index writes a key, so the
  keys stay put across the call.
* `Thash`: the view is the set of rows; its block (`aux`) is the bucket
  array its owner points at; a ready row has its link and stored hash
  readable, its key decodable and its flag clear; it fits when no row of the
  set has its key, which `Find` decides, so the hash is a unique index.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Xref

open CSubset Amcc.Logic Amcc.Gen Amcc.Containers

/-! ## `Llist` -/

section llist
open Amcc.Gen.Llist

variable (c : FieldCtx)

theorem fp_nameFp {o : Path} {R : Path → Prop} {w : Path} (h : fp c o R w) :
    NameFp (· = o) (ownerNames c) w ∨ NameFp R (rowNames c) w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr ⟨x, f, hx, hf, rfl⟩

theorem nameFp_fp {o : Path} {R : Path → Prop} {w : Path}
    (h : NameFp (· = o) (ownerNames c) w ∨ NameFp R (rowNames c) w) : fp c o R w := by
  rcases h with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩
  · exact Or.inl ⟨f, hf, rfl⟩
  · exact Or.inr ⟨x, f, hx, hf, rfl⟩

theorem isSome_of_rdP {m : Mem} {q : Path} {f : Ident} {w : Value} (h : rdP m q f = some w) :
    (readMem m (fldPath q f)).isSome := by
  simp only [rdP] at h; simp [h]

/-- A row ready for a list: its links readable, its flag clear. -/
def LReady (m : Mem) (q : Path) : Prop := ∃ k : Link Path, EncE c m q k ∧ k.inl = false

theorem lready_reads (q : Path) : PReads (NameFp (· = q) (rowNames c)) (fun m => LReady c m q) := by
  intro m m' hag ⟨k, ⟨h1, h2, h3⟩, hk⟩
  have hR : ∀ f, f ∈ rowNames c → rdP m' q f = rdP m q f := fun f hf => hag _ ⟨q, f, rfl, hf, rfl⟩
  exact ⟨k, ⟨(hR _ (by simp [rowNames])).trans h1, (hR _ (by simp [rowNames])).trans h2,
    (hR _ (by simp [rowNames])).trans h3⟩, hk⟩

theorem llist_flag_of_rep {m : Mem} {o : Path} {qs : List Path} (hr : Rep c m o qs) {q : Path} (hq : q ∈ qs) :
    rdP m q (c.xfN "in") = some (.bool true) := by
  obtain ⟨s, hc, he, -⟩ := hr
  have := (he.2 q hq).2.2
  rw [show (s.elem q).inl = true from hc.flag q hq] at this
  exact this

/-- **A list as an index.** -/
def llistIx (p : Program) (hv : Valid c) (hlkI : lookupFun p (c.fn "Insert") = .ok (insertDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (removeDef c)) : IxSpec p c where
  V := List Path
  Rep := Rep c
  mem v q := q ∈ v
  ins v q := v ++ [q]
  del v q := v.erase q
  rows v x := x ∈ v
  on := ownerNames c
  wn := rowNames c
  rn := rowNames c
  aux _ _ _ := False
  Ready m _ _ q := LReady c m q
  Fit _ _ _ _ := True
  Ok o v q := SepOn o (· ∈ q :: v)
  insOp := "Insert"
  insRet := none
  kIns := 0
  kRem := 0
  kFind := 0
  insert := by
    intro m o v q d _ hown hr ⟨k, hk, hkf⟩ _ hsep
    have hq : q ∉ v := fun h => by
      have h1 := llist_flag_of_rep c hr h
      have h2 : rdP m q (c.xfN "in") = some (.bool k.inl) := hk.2.2
      rw [hkf] at h2; rw [h1] at h2; cases h2
    obtain ⟨m', hcall, hr', hw⟩ := rep_insert hv hlkI hown hr hq hk hkf hsep (d + 0)
    exact Or.inl ⟨m', hcall, hr', by simp, hw.mono (fun w h => by
      rcases fp_nameFp c h with h | ⟨x, f, hx, hf, e⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨x, f, ?_, hf, e⟩)
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (List.mem_of_getLast? hx)), fun _ h => h.elim⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hcall, hr', henc, hw⟩ := rep_remove hv hlkR hown hr hq (d + 0)
    exact ⟨m', hcall, hr', ⟨_, henc, rfl⟩, henc.2.2, hw.mono (fun w h => by
      rcases fp_nameFp c h with h | ⟨x, f, hx, hf, e⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨x, f, ?_, hf, e⟩)
        rcases hx with rfl | hx | hx
        · exact hq
        · rcases prevB_mem hx with h | h
          · cases h
          · exact h
        · exact nextAfter_mem hx), fun _ h => h⟩
  repReads := by
    intro m m' o v h hag
    exact rep_reads (c := c) o v m m' (fun r hr => hag r (by
      rcases fp_nameFp c hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))) h
  readyReads := by
    intro m m' o v q _ h hag
    exact lready_reads c q m m' (fun r hr => hag r (Or.inl hr)) h
  fitReads := fun _ _ _ _ => trivial
  auxReads := fun _ _ => Iff.rfl
  auxPtr := fun _ _ h => h.elim
  repReadable := by
    intro m o v hr r h
    obtain ⟨s, -, ⟨⟨h1, h2, h3⟩, he⟩, -⟩ := hr
    rcases h with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩
    · simp only [ownerNames, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact isSome_of_rdP h1
      · exact isSome_of_rdP h2
      · exact isSome_of_rdP h3
    · obtain ⟨k1, k2, k3⟩ := he x hx
      simp only [rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact isSome_of_rdP k1
      · exact isSome_of_rdP k2
      · exact isSome_of_rdP k3
  readyReadable := by
    rintro m o v q ⟨k, ⟨k1, k2, k3⟩, -⟩ r ⟨x, f, hx, hf, e⟩
    subst hx; subst e
    simp only [rowNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact isSome_of_rdP k1
    · exact isSome_of_rdP k2
    · exact isSome_of_rdP k3
  memFlag hr hq := llist_flag_of_rep c hr hq
  readyFlag := by
    intro m o v q ⟨k, hk, hkf⟩
    have h : rdP m q (c.xfN "in") = some (.bool k.inl) := hk.2.2
    rw [hkf] at h; exact h
  memRows h := h
  insRows h := by
    rcases List.mem_append.mp h with h | h
    · exact Or.inr h
    · simp at h; exact Or.inl h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [rowNames, inF]
  wnR _ h := h
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end llist

/-! ## `Rbtree` -/

section rbtree
open Amcc.Gen.RbtreeC Amcc.Gen.Rbtree
open Amcc.Gen.Rbtree.Tree (Node keyOf)
open Amcc.Gen.Rbtree.Side (insertBy mem_insertBy length_insertBy insertBy_congr)

variable (t : Tr)

theorem sideFp_nameFp {o : Path} {S : List Path} {w : Path} (h : t.sideFp o S w) :
    NameFp (· = o) t.parFields w ∨ NameFp (· ∈ S) t.wFields w := by
  rcases h with ⟨a, f, ha, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact Or.inr ⟨a, f, ha, hf, rfl⟩
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩

theorem key_not_written (hv : t.Valid) : t.key ∉ t.wFields ++ t.parFields :=
  (List.nodup_cons.mp (show (t.key :: (t.wFields ++ t.parFields)).Nodup from hv)).1

/-- A row's key is kept by a side function on rows separated from it. -/
theorem key_keep (hv : t.Valid) {m m' : Mem} {o a : Path} {S : List Path} (hw : PWrites (t.sideFp o S) m m')
    (hsep : SepOn o (a :: S)) (hs : (rdP m a t.key).isSome) : rdP m' a t.key = rdP m a t.key :=
  rd_keep hw (fun w hw' => by
    have hfp : NameFp (· = a) [t.key] (fldPath a t.key) := ⟨a, t.key, rfl, by simp, rfl⟩
    have hk := key_not_written t hv
    rcases sideFp_nameFp t hw' with h | h
    · exact nameFp_disj (S := (· = o)) (T := (· = a))
        (fun x y (hx : x = o) (hy : y = a) => hsep x y (Or.inl hx) (Or.inr (by simp [hy])))
        (fun f hf hf' => by simp at hf'; subst hf'; exact hk (List.mem_append_right _ hf)) w _ h hfp
    · exact nameFp_disj (S := (· ∈ S)) (T := (· = a))
        (fun x y (hx : x ∈ S) (hy : y = a) => hsep x y (Or.inr (List.mem_cons_of_mem _ hx)) (Or.inr (by simp [hy])))
        (fun f hf hf' => by simp at hf'; subst hf'; exact hk (List.mem_append_left _ hf)) w _ h hfp) hs

theorem keyOf_keep {m m' : Mem} {a : Path} (hn : ∃ n, node t m a = some n) (hn' : ∃ n, node t m' a = some n)
    (hk : rdP m' a t.key = rdP m a t.key) : keyOf (node t m') a = keyOf (node t m) a := by
  obtain ⟨n, h⟩ := hn
  obtain ⟨n', h'⟩ := hn'
  have e := (Lens.node_some h).1
  have e' := (Lens.node_some h').1
  rw [hk, e] at e'
  have : n'.key = n.key := (Option.some.inj e').symm
  simp [keyOf, h, h', this]

theorem keyOf_congr {m m' : Mem} {a : Path} (h : node t m' a = node t m a) :
    keyOf (node t m') a = keyOf (node t m) a := by simp [keyOf, h]

theorem isSome_node_key {m : Mem} {a : Path} (hn : ∃ n, node t m a = some n) : (rdP m a t.key).isSome := by
  obtain ⟨n, h⟩ := hn
  have := (Lens.node_some h).1
  cases e : rdP m a t.key with
  | none => rw [e] at this; cases t.kt <;> simp [decKey] at this
  | some _ => rfl

/-- A tree with its rows' keys pinned to `key`, and room for one more. -/
def RRep (key : Path → Nat) (m : Mem) (o : Path) (zs : List Path) : Prop :=
  t.Rep m o zs ∧ (∀ a ∈ zs, keyOf (node t m) a = key a) ∧ zs.length + 1 < 2 ^ 32

/-- A row ready for a tree, with key `key q`. -/
def RReady (key : Path → Nat) (m : Mem) (q : Path) : Prop :=
  (∃ nq, node t m q = some nq) ∧ IsP (rdP m q t.next) ∧ IsP (rdP m q t.prev) ∧
    rdP m q t.inl = some (.bool false) ∧ keyOf (node t m) q = key q

/-- What a node's decoding reads. -/
theorem node_reads {m m' : Mem} {a : Path} (h : ∀ f ∈ t.rowFields, rdP m' a f = rdP m a f) :
    node t m' a = node t m a := by
  unfold node
  rw [h t.key (by simp [Tr.rowFields]), h t.left (by simp [Tr.rowFields]), h t.right (by simp [Tr.rowFields]),
    h t.parent (by simp [Tr.rowFields]), h t.red (by simp [Tr.rowFields])]

theorem isSome_of_isP {o : Option Value} (h : IsP o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem isSome_of_isB {o : Option Value} (h : IsB o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl
theorem isSome_of_isU {o : Option Value} (h : IsU o) : o.isSome := by obtain ⟨v, rfl⟩ := h; rfl

/-- The five fields a decoded node reads are readable. -/
theorem node_readable {m : Mem} {a : Path} (hn : ∃ n, node t m a = some n) :
    ∀ f ∈ [t.key, t.left, t.right, t.parent, t.red], (rdP m a f).isSome := by
  obtain ⟨n, h⟩ := hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := Lens.node_some h
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact isSome_node_key t ⟨n, h⟩
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
  · rw [h5]; rfl

/-- **An ordered tree as an index**, its rows keyed by `key`. -/
def rbtreeIx (p : Program) (key : Path → Nat) (hv : t.Valid) (hok : TreeNamesOk p t)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (removeDef t.c)) : IxSpec p t.c where
  V := List Path
  Rep := RRep t key
  mem v q := q ∈ v
  ins v q := insertBy key true q v
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  aux _ _ _ := False
  Ready m _ _ q := RReady t key m q
  Fit _ _ _ _ := True
  Ok o v q := SepOn o (q :: v) ∧ v.length + 2 < 2 ^ 32
  insOp := "Insert"
  insRet := none
  kIns := 3
  kRem := 4
  kFind := 0
  insert := by
    rintro m o v q d - hown ⟨hr, hkeys, -⟩ ⟨hn, hP, hQ, hI, hkq⟩ - ⟨hsep, hc⟩
    have hq : q ∉ v := fun h => by have := hr.flag h; rw [hI] at this; cases this
    obtain ⟨nq, hnq⟩ := hn
    obtain ⟨m', hcall, hr', hw⟩ := rep_insert hv hok hlkII hlkI hown hr hq hsep hnq hP hQ hI hc d
    have hcg : insertBy (keyOf (node t m)) true q v = insertBy key true q v :=
      insertBy_congr (fun a ha => by
        rcases ha with rfl | ha
        · exact hkq
        · exact hkeys a ha)
    rw [hcg] at hr'
    refine Or.inl ⟨m', hcall, ⟨hr', fun a ha => ?_, by rw [length_insertBy]; omega⟩, mem_insertBy.mpr (Or.inl rfl),
      hw.mono (fun w h => by
        rcases sideFp_nameFp t h with h | ⟨x, f, hx, hf, e⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨x, f, by simpa using hx, hf, e⟩)), fun _ h => h.elim⟩
    have haq : a = q ∨ a ∈ v := mem_insertBy.mp ha
    have hn0 : ∃ n, node t m a = some n := by
      rcases haq with rfl | ha'
      · exact ⟨nq, hnq⟩
      · exact Tr.Rep.node hr ha'
    have hsepa : SepOn o (a :: q :: v) := fun x y hx hy => hsep x y
      (by rcases hx with hx | hx
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · rcases haq with rfl | h <;> simp_all
            · exact Or.inr hx)
      (by rcases hy with hy | hy
          · exact Or.inl hy
          · rcases List.mem_cons.mp hy with rfl | hy
            · rcases haq with rfl | h <;> simp_all
            · exact Or.inr hy)
    rw [keyOf_keep t hn0 (Tr.Rep.node hr' ha) (key_keep t hv hw hsepa (isSome_node_key t hn0))]
    rcases haq with rfl | ha'
    · exact hkq
    · exact hkeys a ha'
  remove := by
    intro m o v q d hown ⟨hr, hkeys, hc⟩ hq
    obtain ⟨m', hcall, hr', hfl, hw, ⟨nq, hnq⟩, hnx, hpv⟩ := rep_remove hv hok hlkRI hlkR hown hr hq hc d
    have hsep := hr.2.2.1
    have hsepq : SepOn o (q :: v) := fun x y hx hy => hsep x y
      (by rcases hx with hx | hx
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr hq
            · exact Or.inr hx)
      (by rcases hy with hy | hy
          · exact Or.inl hy
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr hq
            · exact Or.inr hy)
    have hn0q := Tr.Rep.node hr hq
    refine ⟨m', hcall, ⟨hr', fun a ha => ?_, by
        have := List.length_erase_le (l := v) (a := q); omega⟩,
      ⟨⟨nq, hnq⟩, ⟨none, hnx⟩, ⟨none, hpv⟩, hfl, by
        rw [keyOf_keep t hn0q ⟨nq, hnq⟩ (key_keep t hv hw hsepq (isSome_node_key t hn0q))]; exact hkeys q hq⟩, hfl,
      hw.mono (fun w h => by
        rcases sideFp_nameFp t h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)), fun _ h => h⟩
    have ha' : a ∈ v := List.mem_of_mem_erase ha
    have hsepa : SepOn o (a :: v) := fun x y hx hy => hsep x y
      (by rcases hx with hx | hx
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr ha'
            · exact Or.inr hx)
      (by rcases hy with hy | hy
          · exact Or.inl hy
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr ha'
            · exact Or.inr hy)
    have hn0 := Tr.Rep.node hr ha'
    rw [keyOf_keep t hn0 (Tr.Rep.node hr' ha) (key_keep t hv hw hsepa (isSome_node_key t hn0))]
    exact hkeys a ha'
  repReads := by
    intro m m' o v ⟨hr, hkeys, hc⟩ hag
    have hag' : ∀ r, repFp t o v r → readMem m' r = readMem m r := fun r hr' => hag r (by
      rcases hr' with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩
      · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
      · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩))
    refine ⟨rep_reads (t := t) o v m m' hag' hr, fun a ha => ?_, hc⟩
    rw [keyOf_congr t (node_reads t (fun f hf => hag' _ (Or.inr ⟨a, f, ha, hf, rfl⟩)))]
    exact hkeys a ha
  readyReads := by
    intro m m' o v q _ ⟨hn, hP, hQ, hI, hk⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩)
    have hnd := node_reads t hR
    refine ⟨by rw [hnd]; exact hn, ?_, ?_, ?_, by rw [keyOf_congr t hnd]; exact hk⟩
    · rw [hR _ (by simp [Tr.rowFields])]; exact hP
    · rw [hR _ (by simp [Tr.rowFields])]; exact hQ
    · rw [hR _ (by simp [Tr.rowFields])]; exact hI
  fitReads := fun _ _ _ _ => trivial
  auxReads := fun _ _ => Iff.rfl
  auxPtr := fun _ _ h => h.elim
  repReadable := by
    rintro m o v ⟨hr, -, -⟩ r h
    have hok0 := hr.2.1
    rcases h with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩
    · simp only [Tr.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact isSome_of_isP hok0.root
      · exact isSome_of_isU hok0.cnt
      · exact isSome_of_isP hok0.head
      · exact isSome_of_isP hok0.tail
    · have hn := node_readable t (Tr.Rep.node hr hx)
      simp only [Tr.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hn _ (by simp)
      · exact hn _ (by simp)
      · exact hn _ (by simp)
      · exact hn _ (by simp)
      · exact hn _ (by simp)
      · exact isSome_of_isP (hok0.next x hx)
      · exact isSome_of_isP (hok0.prev x hx)
      · exact isSome_of_isB (hok0.inl x hx)
  readyReadable := by
    rintro m o v q ⟨hnq, hP, hQ, hI, -⟩ r ⟨x, f, rfl, hf, rfl⟩
    have hn := node_readable t hnq
    simp only [Tr.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact hn _ (by simp)
    · exact isSome_of_isP hP
    · exact isSome_of_isP hQ
    · show (rdP m x _).isSome; rw [hI]; rfl
  memFlag hr hq := hr.1.flag hq
  readyFlag h := h.2.2.2.1
  memRows h := h
  insRows h := mem_insertBy.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [Tr.wFields, Rbtree.I]
  wnR f h := by
    simp only [Tr.wFields, Tr.rowFields, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | h | h <;> simp [h]
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end rbtree

/-! ## `Thash` -/

section thash
open Amcc.Gen.ThashC
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)

variable (t : Th)

/-- What a hash's representation reads by name can be read. -/
theorem thash_readable {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ r, (NameFp (· = o) t.parFields r ∨ NameFp (· ∈ rs) t.rowFields r) → (readMem m r).isSome := by
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, -, -⟩ := hr
  rintro r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · simp only [Th.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> exact isSome_of_rdP h
    · exact isSome_of_rdP hbN
    · exact isSome_of_rdP hcnt
  · obtain ⟨i, hi, hxi⟩ := Th.mem_chain hperm hx
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, hchs⟩, -⟩
    · simp at hi
    obtain ⟨kv, hk, -, hh, -⟩ := (hchs i hi).2 x hxi
    simp only [Th.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact isSome_of_rdP hk
    · exact (hchs i hi).1.readable x hxi
    · exact isSome_of_rdP hh
    · exact isSome_of_rdP (hfl x hx)

theorem thash_opW {m : Mem} {o : Path} {S : Path → Prop} {w : Path} (h : t.opW m o S w) :
    NameFp (· = o) t.parFields w ∨ NameFp S t.wFields w ∨ t.blkW m o w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | h
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

/-- A hash's ready row is not in it. -/
theorem thash_not_mem {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path}
    (hq : rdP m q t.inl = some (.bool false)) : q ∉ rs := fun h => by
  obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
  rw [hfl q h] at hq; cases hq

/-- **A unique hash as an index.** -/
def thashIx (p : Program) (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c)) : IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := q :: v
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  aux := t.blkW
  Ready m _ _ q := t.Ready m q
  Fit m _ v q := ∀ r ∈ v, t.keyN m r ≠ t.keyN m q
  Ok o v q := SepOn o (q :: v) ∧ v.length + 3 < 2 ^ 29
  insOp := "InsertMaybe"
  insRet := some (.bool true)
  kIns := 2
  kRem := 0
  kFind := 1
  insert := by
    intro m o v q d hf hown hr hrdy hfit ⟨hsep, hcap⟩
    rcases t.insertMaybe_spec hv hlkI hlkH hlkR hlkA hown hr hf (thash_not_mem t hr hrdy.1) hrdy hsep hcap d with
      ⟨kt, -, hc, -, -⟩ | ⟨m', w, hc, hiff, htrue, -, hpw, hblk, -⟩
    · exact Or.inr ⟨kt, hc⟩
    · have hw : w = true := hiff.mpr hfit
      subst hw
      refine Or.inl ⟨m', hc, htrue rfl, List.mem_cons_self .., hpw.mono (fun w h => thash_opW t h), fun w hw' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hw'
      rcases hblk b hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hc, hr', hfl, hpw, hbE, hnx, hhv, hkey, -⟩ := t.remove_spec hv hlkD hown hr hq (d + 0)
    obtain ⟨kv, hk, hdk⟩ := t.rep_key hr q hq
    have hready : t.Ready m' q :=
      ⟨hfl, by rw [hnx]; rfl, by rw [hhv]; exact t.rep_hv hr q hq, kv, by rw [hkey]; exact hk, hdk⟩
    exact ⟨m', hc, hr', hready, hfl, hpw.mono (fun w h => thash_opW t h), fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hbE]; exact hb, e⟩⟩
  repReads := by
    intro m m' o v hr hag
    exact t.rep_frame hr (fun r hrfp => hag r (by
      rcases hrfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | h
      · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
      · exact Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩)
      · exact Or.inr (Or.inr h)))
  readyReads := by
    intro m m' o v q _ ⟨h1, h2, h3, kv, h4, h5⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩)
    exact ⟨by rw [hR _ (by simp [Th.rowFields])]; exact h1, by rw [hR _ (by simp [Th.rowFields])]; exact h2,
      by rw [hR _ (by simp [Th.rowFields])]; exact h3, kv, by rw [hR _ (by simp [Th.rowFields])]; exact h4, h5⟩
  fitReads := by
    intro m m' o v q _ _ hfit hag r hr
    have hk : ∀ x, (x = q ∨ x ∈ v) → t.keyN m' x = t.keyN m x := fun x hx => by
      unfold Th.keyN
      rcases hx with rfl | hx
      · simp only [rdP]; rw [hag _ (Or.inl ⟨x, t.key, rfl, by simp [Th.rowFields], rfl⟩)]
      · simp only [rdP]; rw [hag _ (Or.inr (Or.inr (Or.inl ⟨x, t.key, hx, by simp [Th.rowFields], rfl⟩)))]
    rw [hk r (Or.inr hr), hk q (Or.inl rfl)]; exact hfit r hr
  auxReads := by
    intro m m' o hag w
    have h : rdP m' o t.bE = rdP m o t.bE := hag _ ⟨o, t.bE, rfl, by simp [Th.parFields], rfl⟩
    exact ⟨fun ⟨b, hb, e⟩ => ⟨b, by rw [← h]; exact hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, by rw [h]; exact hb, e⟩⟩
  auxPtr := by
    intro m o v hr w ⟨b, hb, e⟩
    subst e
    obtain ⟨vs, hvs, hp⟩ := t.rep_blk hr hb
    exact ⟨b, vs, rfl, hvs, fun x hx => (hp x hx).elemV _⟩
  repReadable := fun hr r h => thash_readable t hr r h
  readyReadable := by
    rintro m o v q ⟨h1, h2, h3, kv, h4, -⟩ r ⟨x, f, rfl, hf, rfl⟩
    simp only [Th.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact isSome_of_rdP h4
    · exact h2
    · exact h3
    · exact isSome_of_rdP h1
  memFlag := by
    intro m o v q hr hq
    obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
    exact hfl q hq
  readyFlag h := h.1
  memRows h := h
  insRows h := List.mem_cons.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [Th.wFields, Thash.inF]
  wnR f h := by
    simp only [Th.wFields, Th.rowFields, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]
  uniqKey := some t.key
  find := by
    rintro m o v q key d hk hown hr ⟨h1, -, -, kv, hkv, hdec⟩
    cases hk
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdec
    have hkq : t.keyN m q = some k := by unfold Th.keyN; rw [hkv]; exact hk
    have hqv := thash_not_mem t hr h1
    refine ⟨kv, _, fun _ hrow => ev_pq hrow hkv, t.find_spec hlkF hlkH hown hr hk d, ?_, ?_⟩
    · constructor
      · intro h r hr' e
        rw [hkq] at e
        cases hfd : v.find? (fun a => t.keyN m a == some k) with
        | none =>
          have := List.find?_eq_none.mp hfd r hr'
          simp [e] at this
        | some r0 =>
          rw [hfd] at h
          rcases h with h | h
          · cases h
          · cases h; exact hqv (List.mem_of_find?_eq_some hfd)
      · intro hfit
        left
        rw [find_none (fun r hr' e => hfit r hr' (e.trans hkq.symm))]
        rfl
    · cases v.find? (fun a => t.keyN m a == some k) with
      | none => exact Or.inl rfl
      | some r0 => exact Or.inr ⟨r0, rfl⟩
  fitTriv := fun h => nomatch h

end thash

/-! ## `Thash` over any key (card `thash-g-ixspec`)

The same index stated through `ThashC.G`: any key (a scalar, a string), and
either uniqueness. A unique hash's key is given to `Find` as `keyArg str key`
(the field, or a string key's span); `hka` says that expression evaluates, on
a row whose key is `k`, to an argument standing for `k`. A `unique:N` hash
stops no row. -/

section thashG
open Amcc.Gen.ThashC
open Amcc.Gen.RbtreeC (encPtr)
open Amcc.Gen.Rbtree (SepOn)

variable (t : G)

theorem thashG_readable {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ r, (NameFp (· = o) t.parFields r ∨ NameFp (· ∈ rs) t.rowFields r) → (readMem m r).isSome := by
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, -, -⟩ := hr
  rintro r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · simp only [G.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> exact isSome_of_rdP h
    · exact isSome_of_rdP hbN
    · exact isSome_of_rdP hcnt
  · obtain ⟨i, hi, hxi⟩ := Th.mem_chain hperm hx
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, hchs⟩, -⟩
    · simp at hi
    obtain ⟨k, hk, hh, -⟩ := (hchs i hi).2 x hxi
    simp only [G.rowFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl | rfl | rfl
    · exact t.kr.readable hk f hf
    · exact (hchs i hi).1.readable x hxi
    · exact isSome_of_rdP hh
    · exact isSome_of_rdP (hfl x hx)

theorem thashG_opW {m : Mem} {o : Path} {S : Path → Prop} {w : Path} (h : t.opW m o S w) :
    NameFp (· = o) t.parFields w ∨ NameFp S t.wFields w ∨ t.blkW m o w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | h
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

theorem thashG_not_mem {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path}
    (hq : rdP m q t.inl = some (.bool false)) : q ∉ rs := fun h => by
  obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
  rw [hfl q h] at hq; cases hq

theorem thashG_key_frame {m m' : Mem} {q : Path} (h : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f) :
    t.kr.get m' q = t.kr.get m q :=
  t.kr.frame (fun f hf => h f (by simp [G.rowFields, hf]))

theorem thashG_ready_reads {m m' : Mem} {q : Path} (hq : t.Ready m q)
    (hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f) : t.Ready m' q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by rw [hR _ (by simp [G.rowFields])]; exact h1, by rw [hR _ (by simp [G.rowFields])]; exact h2,
    by rw [hR _ (by simp [G.rowFields])]; exact h3, by rw [thashG_key_frame t hR]; exact h4⟩

theorem thashG_ready_readable {m : Mem} {q : Path} (hq : t.Ready m q) :
    ∀ r, NameFp (· = q) t.rowFields r → (readMem m r).isSome := by
  rintro r ⟨x, f, rfl, hf, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h4
  simp only [G.rowFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | rfl | rfl | rfl
  · exact t.kr.readable hk f hf
  · exact h2
  · exact h3
  · exact isSome_of_rdP h1

theorem thashG_rep_reads {m m' : Mem} {o : Path} {v : List Path} (hr : t.Rep m o v)
    (hag : ∀ r, NameFp (· = o) t.parFields r ∨ NameFp (· ∈ v) t.rowFields r ∨ t.blkW m o r →
      readMem m' r = readMem m r) : t.Rep m' o v :=
  t.rep_frame hr (fun r hrfp => hag r (by
    rcases hrfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | h
    · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
    · exact Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩)
    · exact Or.inr (Or.inr h)))

theorem thashG_aux_reads {m m' : Mem} {o : Path} (hag : ∀ r, NameFp (· = o) t.parFields r → readMem m' r = readMem m r) :
    ∀ w, t.blkW m' o w ↔ t.blkW m o w := by
  intro w
  have h : rdP m' o t.bE = rdP m o t.bE := hag _ ⟨o, t.bE, rfl, by simp [G.parFields], rfl⟩
  exact ⟨fun ⟨b, hb, e⟩ => ⟨b, by rw [← h]; exact hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, by rw [h]; exact hb, e⟩⟩

theorem thashG_aux_ptr {m : Mem} {o : Path} {v : List Path} (hr : t.Rep m o v) :
    ∀ w, t.blkW m o w → ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem m w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV [] x := by
  intro w ⟨b, hb, e⟩
  subst e
  obtain ⟨vs, hvs, hp⟩ := t.rep_blk hr hb
  exact ⟨b, vs, rfl, hvs, fun x hx => (hp x hx).elemV _⟩

theorem thashG_remove (hv : t.Valid) {p : Program} (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    {m : Mem} {o : Path} {v : List Path} {q : Path} (d : Nat) (hown : OwnerAt t.c o) (hr : t.Rep m o v) (hq : q ∈ v) :
    ∃ m', callAt p (d + 0) m (t.c.fn "Remove") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧
      t.Rep m' o (v.erase q) ∧ t.Ready m' q ∧ rdP m' q (t.c.xfN "in") = some (.bool false) ∧
      PWrites (fun w => NameFp (· = o) t.parFields w ∨ NameFp (· ∈ v) t.wFields w ∨ t.blkW m o w) m m' ∧
      ∀ w, t.blkW m' o w → t.blkW m o w := by
  obtain ⟨m', hc, hr', hfl, hpw, hbE, hnx, hhv, hkey, -⟩ := t.remove_spec hv hlkD hown hr hq (d + 0)
  have hready : t.Ready m' q :=
    ⟨hfl, by rw [hnx]; rfl, by rw [hhv]; exact t.rep_hv hr q hq, by rw [t.kr.frame hkey]; exact t.rep_key hr q hq⟩
  exact ⟨m', hc, hr', hready, hfl, hpw.mono (fun w h => thashG_opW t h),
    fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hbE]; exact hb, e⟩⟩

theorem thashG_wnR : ∀ f ∈ t.wFields, f ∈ t.rowFields := by
  intro f h
  simp only [G.wFields, G.rowFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h <;> simp [h]

/-- **A unique hash over any key as an index.** The insert's and the find's
key-dependent code are the field's `InsertCode` and `FindCode`. -/
def thashGIx (p : Program) (hv : t.Valid) (hu : t.uniq = true)
    {harg : Expr} {dup : Stmt} {xs : List LocalDef}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeG t.c harg dup xs))
    (hcode : t.InsertCode p harg dup xs)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {kty : ValTy} {scan : List Stmt} {fxs : List LocalDef} {KA : Mem → Value → t.kr.K → Prop}
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findG t.c kty scan fxs)) (hfc : t.FindCode p scan fxs KA)
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (key : Ident) (str : Bool)
    (hka : ∀ {m : Mem} {q : Path} {k : t.kr.K}, t.kr.get m q = some k → ∃ kv,
      (∀ loc : Env, loc.get? "row" = some (.ptr q) → evalExpr (m.toStore loc) (keyArg str key) = .ok kv) ∧ KA m kv k) :
    IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := q :: v
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  aux := t.blkW
  Ready m _ _ q := t.Ready m q
  Fit m _ v q := ∀ r ∈ v, t.keyN m r ≠ t.keyN m q
  Ok o v q := SepOn o (q :: v) ∧ v.length + 3 < 2 ^ 29
  insOp := "InsertMaybe"
  insRet := some (.bool true)
  kIns := 2
  kRem := 0
  kFind := 1
  insert := by
    intro m o v q d hf hown hr hrdy hfit ⟨hsep, hcap⟩
    rcases t.insertMaybe_spec hv hlkI hcode hlkR hlkA hown hr hf (thashG_not_mem t hr hrdy.1) hrdy hsep hcap d with
      ⟨kt, -, hc, -, -⟩ | ⟨m', w, hc, hiff, htrue, -, hpw, hblk, -⟩
    · exact Or.inr ⟨kt, hc⟩
    · have hw : w = true := hiff.mpr hfit
      subst hw
      refine Or.inl ⟨m', hc, htrue rfl, List.mem_cons_self .., hpw.mono (fun w h => thashG_opW t h), fun w hw' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hw'
      rcases hblk b hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    exact thashG_remove t hv hlkD d hown hr hq
  repReads := by
    intro m m' o v hr hag
    exact thashG_rep_reads t hr hag
  readyReads := by
    intro m m' o v q _ h hag
    exact thashG_ready_reads t h (fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩))
  fitReads := by
    intro m m' o v q _ _ hfit hag r hr
    have hk : ∀ x, (x = q ∨ x ∈ v) → t.keyN m' x = t.keyN m x := fun x hx => by
      unfold G.keyN
      refine thashG_key_frame t (fun f hf => ?_)
      rcases hx with rfl | hx
      · exact hag _ (Or.inl ⟨x, f, rfl, hf, rfl⟩)
      · exact hag _ (Or.inr (Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩)))
    rw [hk r (Or.inr hr), hk q (Or.inl rfl)]; exact hfit r hr
  auxReads := by
    intro m m' o hag w
    exact thashG_aux_reads t hag w
  auxPtr := by
    intro m o v hr w hw
    exact thashG_aux_ptr t hr w hw
  repReadable := fun hr r h => thashG_readable t hr r h
  readyReadable := fun h r hr => thashG_ready_readable t h r hr
  memFlag := by
    intro m o v q hr hq
    obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
    exact hfl q hq
  readyFlag h := h.1
  memRows h := h
  insRows h := List.mem_cons.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [G.wFields, Thash.inF]
  wnR := thashG_wnR t
  uniqKey := some key
  uniqStr := str
  find := by
    rintro m o v q key' d hk hown hr ⟨h1, -, -, hdec⟩
    cases hk
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hdec
    obtain ⟨kv, hev, hka'⟩ := hka hk
    have hkq : t.keyN m q = some k := hk
    have hqv := thashG_not_mem t hr h1
    obtain ⟨x, hc, hx0, hx1⟩ := t.find_spec_nu hlkF hfc hown hr hka' d
    refine ⟨kv, encPtr x, hev, hc, ⟨?_, ?_⟩, ?_⟩
    · rintro (h | h)
      · cases x with
        | none => exact fun r hr' e => hx0.mp rfl r hr' (e.trans hkq)
        | some _ => cases h
      · cases x with
        | none => cases h
        | some r => cases h; exact absurd (hx1 _ rfl).1 hqv
    · intro hfit
      left
      rw [hx0.mpr (fun r hr' e => hfit r hr' (e.trans hkq.symm))]
      rfl
    · cases x with
      | none => exact Or.inl rfl
      | some r => exact Or.inr ⟨r, rfl⟩
  fitTriv := fun h => nomatch h

/-- **A `unique:N` hash over any key as an index**: it stops no row. -/
def thashNuIx (p : Program) (hv : t.Valid) (hnu : t.uniq = false) {harg : Expr}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuG t.c harg))
    (hcode : t.HashCode p harg)
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c)) : IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := q :: v
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := t.wFields
  rn := t.rowFields
  aux := t.blkW
  Ready m _ _ q := t.Ready m q
  Fit _ _ _ _ := True
  Ok o v q := SepOn o (q :: v) ∧ v.length + 3 < 2 ^ 29
  insOp := "InsertMaybe"
  insRet := some (.bool true)
  kIns := 2
  kRem := 0
  kFind := 0
  insert := by
    intro m o v q d hf hown hr hrdy _ ⟨hsep, hcap⟩
    rcases t.insertMaybeNu_spec hv hnu hlkI hcode hlkR hlkA hown hr hf (thashG_not_mem t hr hrdy.1) hrdy hsep hcap d
      with ⟨kt, -, hc, -, -⟩ | ⟨m', hc, hr', hpw, hblk, -⟩
    · exact Or.inr ⟨kt, hc⟩
    · refine Or.inl ⟨m', hc, hr', List.mem_cons_self .., hpw.mono (fun w h => thashG_opW t h), fun w hw' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hw'
      rcases hblk b hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    exact thashG_remove t hv hlkD d hown hr hq
  repReads := by
    intro m m' o v hr hag
    exact thashG_rep_reads t hr hag
  readyReads := by
    intro m m' o v q _ h hag
    exact thashG_ready_reads t h (fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩))
  fitReads := fun _ _ _ _ => trivial
  auxReads := by
    intro m m' o hag w
    exact thashG_aux_reads t hag w
  auxPtr := by
    intro m o v hr w hw
    exact thashG_aux_ptr t hr w hw
  repReadable := fun hr r h => thashG_readable t hr r h
  readyReadable := fun h r hr => thashG_ready_readable t h r hr
  memFlag := by
    intro m o v q hr hq
    obtain ⟨_, _, _, _, _, _, _, hfl, -⟩ := hr
    exact hfl q hq
  readyFlag h := h.1
  memRows h := h
  insRows h := List.mem_cons.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [G.wFields, Thash.inF]
  wnR := thashG_wnR t
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end thashG

/-! ## `Ptrary` (card `ptrary-rest`)

A `unique:Y` array of row pointers as an index: the view is the list of rows
in order; `XrefMaybe` calls `Insert` (as `amc`'s does for a `Ptrary`), which
appends; `Remove` takes the row out, the others keeping their order. Its
block (`aux`) is the one the owner points at. A ready row has its flag clear.
A `unique:N` array keeps no flag on the row, so it has no `IxSpec` (and no
corpus field puts one under an xref). -/

section ptrary
open Amcc.Gen.PtraryC
open Amcc.Gen.Rbtree (SepOn)

variable (t : Pa)

theorem ptrary_opW {m : Mem} {o : Path} {R : Path → Prop} {w : Path} (h : t.opW m o R w) :
    NameFp (· = o) t.parFields w ∨ NameFp R [t.inl] w ∨ t.blkW m o w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩ | h
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨x, t.inl, hx, List.mem_singleton_self _, rfl⟩)
  · exact Or.inr (Or.inr h)

theorem ptrary_aux_reads {m m' : Mem} {o : Path} (hag : ∀ r, NameFp (· = o) t.parFields r → readMem m' r = readMem m r) :
    ∀ w, t.blkW m' o w ↔ t.blkW m o w := by
  intro w
  have h : rdP m' o t.eE = rdP m o t.eE := hag _ ⟨o, t.eE, rfl, by simp [Pa.parFields], rfl⟩
  exact ⟨fun ⟨b, hb, e⟩ => ⟨b, by rw [← h]; exact hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, by rw [h]; exact hb, e⟩⟩

theorem ptrary_aux_ptr {m : Mem} {o : Path} {v : List Path} (hr : t.Rep m o v) :
    ∀ w, t.blkW m o w → ∃ b vs, w = ⟨.blk b, []⟩ ∧ readMem m w = some (.arr vs) ∧ ∀ x ∈ vs, ElemV [] x := by
  rintro w ⟨b, hb, rfl⟩
  obtain ⟨mx, -, -, hc, -⟩ := hr
  rcases hc with ⟨-, h⟩ | ⟨-, b', hb', ⟨vs, hvs, -, hvp, -⟩, -⟩
  · rw [h] at hb; cases hb
  · rw [hb'] at hb; cases hb
    exact ⟨b, vs, rfl, hvs, fun x hx => (hvp x hx).elemV _⟩

theorem ptrary_readable {m : Mem} {o : Path} {v : List Path} (hr : t.Rep m o v) (hu : t.uniq = true) :
    ∀ r, (NameFp (· = o) t.parFields r ∨ NameFp (· ∈ v) [t.inl] r) → (readMem m r).isSome := by
  rintro r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · obtain ⟨mx, hn, hm, hc, -⟩ := hr
    simp only [Pa.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hc with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> exact isSome_of_rdP h
    · exact isSome_of_rdP hn
    · exact isSome_of_rdP hm
  · simp only [List.mem_singleton] at hf
    subst hf
    exact isSome_of_rdP (t.rep_flag hr hu hx)

/-- **A `unique:Y` `Ptrary` as an index.** -/
def ptraryIx (p : Program) (hv : t.Valid) (hu : t.uniq = true)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ptrary.removeDef t.c t.uniq)) : IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := v ++ [q]
  del v q := v.erase q
  rows v x := x ∈ v
  on := t.parFields
  wn := [t.inl]
  rn := [t.inl]
  aux := t.blkW
  Ready m _ _ q := rdP m q t.inl = some (.bool false)
  Fit _ _ _ _ := True
  Ok o v q := SepOn o (q :: v) ∧ v.length + 1 ≤ 2 ^ 29
  insOp := "Insert"
  insRet := none
  kIns := 1
  kRem := 0
  kFind := 0
  insert := by
    intro m o v q d hf hown hr hrdy _ ⟨hsep, hcap⟩
    rcases t.insert_spec hv hlkI hlkR hown hr hf (fun _ => ⟨hrdy, hsep⟩) hcap d with
      ⟨k, hc, -⟩ | ⟨m', hc, hr', hpw, -, hblk, -⟩
    · exact Or.inr ⟨k, hc⟩
    · refine Or.inl ⟨m', hc, hr', by simp, hpw.mono (fun w h => ?_), fun w hw' => ?_⟩
      · rcases ptrary_opW t h with h | ⟨x, f, hx, hf, e⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨x, f, Or.inl hx, hf, e⟩)
        · exact Or.inr (Or.inr h)
      · obtain ⟨b, hb, rfl⟩ := hw'
        rcases hblk b hb with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hc, hr', hfl, hpw, -, hE, -⟩ := t.remove_erase hv hlkD hu hown hr hq (d + 0)
    refine ⟨m', hc, hr', hfl, hfl, hpw.mono (fun w h => ?_), fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hE]; exact hb, e⟩⟩
    rcases ptrary_opW t h with h | ⟨x, f, hx, hf, e⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, f, by rw [hx]; exact hq, hf, e⟩)
    · exact Or.inr (Or.inr h)
  repReads := by
    intro m m' o v hr hag
    exact t.rep_frame hr (fun r hrfp => hag r (by
      rcases hrfp with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩ | h
      · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
      · exact Or.inr (Or.inl ⟨x, t.inl, hx, List.mem_singleton_self _, rfl⟩)
      · exact Or.inr (Or.inr h)))
  readyReads := by
    intro m m' o v q _ h hag
    show rdP m' q t.inl = _
    unfold rdP at h ⊢
    rw [hag _ (Or.inl ⟨q, t.inl, rfl, List.mem_singleton_self _, rfl⟩)]; exact h
  fitReads := fun _ _ _ _ => trivial
  auxReads := by
    intro m m' o hag w
    exact ptrary_aux_reads t hag w
  auxPtr := by
    intro m o v hr w hw
    exact ptrary_aux_ptr t hr w hw
  repReadable := fun hr r h => ptrary_readable t hr hu r h
  readyReadable := by
    rintro m o v q h r ⟨x, f, rfl, hf, rfl⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact isSome_of_rdP h
  memFlag hr hq := t.rep_flag hr hu hq
  readyFlag h := h
  memRows h := h
  insRows h := by
    rcases List.mem_append.mp h with h | h
    · exact Or.inr h
    · simp at h; exact Or.inl h
  delRows h := List.mem_of_mem_erase h
  inW := List.mem_singleton_self _
  wnR _ h := h
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end ptrary

/-! ## A heap-like `Ptrary` (card `ptrary-rest`)

The view is the list of rows in array order; `Insert` appends, `Remove`
moves the last row into the hole (`hdel`). A ready row has its flag clear
and its `idx` readable. -/

section ptraryH
open Amcc.Gen.PtraryC
open Amcc.Gen.Rbtree (SepOn)

variable (t : Ph)

theorem ptraryH_opW {m : Mem} {o : Path} {R : Path → Prop} {w : Path} (h : t.opW m o R w) :
    NameFp (· = o) t.pa.parFields w ∨ NameFp R [t.pa.inl, t.ix] w ∨ t.pa.blkW m o w := by
  rcases h with h | ⟨x, hx, rfl⟩
  · rcases ptrary_opW t.pa h with h | ⟨x, f, hx, hf, e⟩ | h
    · exact Or.inl h
    · simp only [List.mem_singleton] at hf; subst hf
      exact Or.inr (Or.inl ⟨x, _, hx, by simp, e⟩)
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨x, t.ix, hx, by simp, rfl⟩)

/-- **A heap-like `Ptrary` as an index.** -/
def ptraryHIx (p : Program) (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (PtraryHeap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (PtraryHeap.removeDef t.c)) : IxSpec p t.c where
  V := List Path
  Rep := t.Rep
  mem v q := q ∈ v
  ins v q := v ++ [q]
  del v q := hdel v q
  rows v x := x ∈ v
  on := t.pa.parFields
  wn := [t.pa.inl, t.ix]
  rn := [t.pa.inl, t.ix]
  aux := t.pa.blkW
  Ready m _ _ q := rdP m q t.pa.inl = some (.bool false) ∧ (rdP m q t.ix).isSome
  Fit _ _ _ _ := True
  Ok o v q := SepOn o (q :: v) ∧ v.length + 1 ≤ 2 ^ 29
  insOp := "Insert"
  insRet := none
  kIns := 1
  kRem := 0
  kFind := 0
  insert := by
    intro m o v q d hf hown hr ⟨hrdy, hx⟩ _ ⟨hsep, hcap⟩
    rcases t.insert_spec hv hlkI hlkR hown hr hf hrdy hx hsep hcap d with
      ⟨k, hc, -⟩ | ⟨m', hc, hr', hpw, -, hblk, -⟩
    · exact Or.inr ⟨k, hc⟩
    · refine Or.inl ⟨m', hc, hr', by simp, hpw.mono (fun w h => ?_), fun w hw' => ?_⟩
      · rcases ptraryH_opW t h with h | ⟨x, f, hx, hf, e⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨x, f, Or.inl hx, hf, e⟩)
        · exact Or.inr (Or.inr h)
      · obtain ⟨b, hb, rfl⟩ := hw'
        rcases hblk b hb with h | h
        · exact Or.inl h
        · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hc, hr', hfl, hix, hpw, -, hE, -⟩ := t.remove_spec hv hlkD hown hr hq (d + 0)
    refine ⟨m', hc, hr', ⟨hfl, hix⟩, hfl, hpw.mono (fun w h => ?_), fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hE]; exact hb, e⟩⟩
    rcases ptraryH_opW t h with h | ⟨x, f, hx, hf, e⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, f, hx, hf, e⟩)
    · exact Or.inr (Or.inr h)
  repReads := by
    intro m m' o v hr hag
    exact t.rep_frame hr (fun r hrfp => hag r (by
      rcases hrfp with (⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩ | h) | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
      · exact Or.inr (Or.inl ⟨x, t.pa.inl, hx, by simp, rfl⟩)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl ⟨x, t.ix, hx, by simp, rfl⟩)))
  readyReads := by
    intro m m' o v q _ ⟨h1, h2⟩ hag
    have e1 : rdP m' q t.pa.inl = rdP m q t.pa.inl := hag _ (Or.inl ⟨q, t.pa.inl, rfl, by simp, rfl⟩)
    have e2 : rdP m' q t.ix = rdP m q t.ix := hag _ (Or.inl ⟨q, t.ix, rfl, by simp, rfl⟩)
    exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩
  fitReads := fun _ _ _ _ => trivial
  auxReads := by
    intro m m' o hag w
    exact ptrary_aux_reads t.pa hag w
  auxPtr := by
    intro m o v hr w hw
    exact ptrary_aux_ptr t.pa hr.1 w hw
  repReadable := by
    rintro m o v hr r (h | ⟨x, f, hx, hf, rfl⟩)
    · exact ptrary_readable t.pa hr.1 rfl r (Or.inl h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ptrary_readable t.pa hr.1 rfl _ (Or.inr ⟨x, _, hx, by simp, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact isSome_of_rdP (hr.2 i hi)
  readyReadable := by
    rintro m o v q ⟨h1, h2⟩ r ⟨x, f, rfl, hf, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact isSome_of_rdP h1
    · exact h2
  memFlag hr hq := t.pa.rep_flag hr.1 rfl hq
  readyFlag h := h.1
  memRows h := h
  insRows h := by
    rcases List.mem_append.mp h with h | h
    · exact Or.inr h
    · simp at h; exact Or.inl h
  delRows h := mem_hdel h
  inW := List.mem_cons_self ..
  wnR _ h := h
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end ptraryH

/-! ## `Ptr` (card `tier3-small`)

A `Ptr` under an xref as an index: the view is the list of at most one row
(`Ptr.Rep`); `XrefMaybe` calls `InsertMaybe`, whose answer is `true` when the
field is empty or holds the row. card `t5a`: that is `Fit`, which
`XrefMaybe` checks first with `Get()` (as a unique hash with `Find`), so a
full `Ptr` stops the call before any index is written; `Ok` asks only for the
row to be apart from the owner. A ready row has its flag clear. -/

section ptr
open Amcc.Gen.Ptr

variable (c : FieldCtx)

theorem ptr_one {m : Mem} {o : Path} {v : List Path} (hr : Ptr.Rep c m o v) {q : Path} (hq : q ∈ v) : v = [q] := by
  obtain ⟨-, hl, -⟩ := hr
  match v, hl, hq with
  | [x], _, hq => simp at hq; rw [hq]

theorem ptr_fld {m m' : Mem} {o : Path}
    (hag : ∀ r, NameFp (· = o) [c.fld] r → readMem m' r = readMem m r) : rdP m' o c.fld = rdP m o c.fld :=
  hag _ ⟨o, c.fld, rfl, List.mem_singleton_self _, rfl⟩

/-- **A `Ptr` under an xref as an index.** -/
def ptrIx (p : Program) (hv : Ptr.Valid c)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Ptr.insertMaybeDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Ptr.removeDef c))
    (hlkG : lookupFun p (c.fn "Get") = .ok (Ptr.getDef c)) : IxSpec p c where
  V := List Path
  Rep := Ptr.Rep c
  mem v q := q ∈ v
  ins v q := v ++ [q]
  del v q := v.erase q
  rows v x := x ∈ v
  on := [c.fld]
  wn := [Ptr.inF c]
  rn := [Ptr.inF c]
  aux _ _ _ := False
  Ready m _ _ q := rdP m q (Ptr.inF c) = some (.bool false)
  Fit _ _ v q := v = [] ∨ v = [q]
  Ok o _ q := Sep o q
  insOp := "InsertMaybe"
  insRet := some (.bool true)
  kIns := 0
  kRem := 0
  kFind := 0
  insert := by
    intro m o v q d _ hown hr hrdy hfit hsep
    have hv0 : v = [] := by
      rcases hfit with h | rfl
      · exact h
      · have h1 := (hr.2.2 q (List.mem_singleton_self _)).1
        have h2 : rdP m q (Ptr.inF c) = some (.bool false) := hrdy
        rw [h2] at h1; cases h1
    subst hv0
    have hq1 : (rdP (wrP m o c.fld (.ptr q)) q (Ptr.inF c)).isSome := by
      simp only [rdP]; rw [readMem_wrP_of (field_apart hv hsep)]; exact isSome_of_rdP hrdy
    refine Or.inl ⟨_, insertMaybe_ok hv hlkI hown hsep hr.1 (Or.inl rfl) hrdy (d + 0), ⟨?_, by simp, ?_⟩,
      by simp, ?_, fun _ h => h.elim⟩
    · simp only [rdP] at hr ⊢
      rw [readMem_wrP_of (flag_apart hv hsep)]
      exact rdP_wrP_self (by rw [hr.1]; rfl) _
    · intro x hx
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact ⟨rdP_wrP_self hq1 _, hsep⟩
    · exact ((PWrites.refl _ m).wrP (Or.inl ⟨o, c.fld, rfl, List.mem_singleton_self _, rfl⟩) _).wrP
        (Or.inr (Or.inl ⟨q, Ptr.inF c, Or.inl rfl, List.mem_singleton_self _, rfl⟩)) _
  remove := by
    intro m o v q d hown hr hq
    have h1 := ptr_one c hr hq
    subst h1
    obtain ⟨hfl, hsep⟩ := hr.2.2 q (List.mem_singleton_self _)
    have hw : rdP m o c.fld = some (.ptr q) := hr.1
    have hq1 : (rdP (wrP m o c.fld .null) q (Ptr.inF c)).isSome := by
      simp only [rdP]; rw [readMem_wrP_of (field_apart hv hsep)]; exact isSome_of_rdP hfl
    have hfl' := rdP_wrP_self hq1 (.bool false)
    refine ⟨_, remove_hit hv hlkR hown hsep hw hfl (d + 0), ⟨?_, by simp, ?_⟩, hfl', hfl', ?_, fun _ h => h⟩
    · simp only [List.erase_cons_head]
      show rdP _ o c.fld = some .null
      simp only [rdP]
      rw [readMem_wrP_of (flag_apart hv hsep)]
      exact rdP_wrP_self (by rw [hw]; rfl) _
    · intro x hx; simp at hx
    · exact ((PWrites.refl _ m).wrP (Or.inl ⟨o, c.fld, rfl, List.mem_singleton_self _, rfl⟩) _).wrP
        (Or.inr (Or.inl ⟨q, Ptr.inF c, List.mem_singleton_self _, List.mem_singleton_self _, rfl⟩)) _
  repReads := by
    intro m m' o v hr hag
    refine ⟨by rw [ptr_fld c (fun r h => hag r (Or.inl h))]; exact hr.1, hr.2.1, fun x hx => ⟨?_, (hr.2.2 x hx).2⟩⟩
    have := hag _ (Or.inr (Or.inl ⟨x, Ptr.inF c, hx, List.mem_singleton_self _, rfl⟩))
    simp only [rdP] at this ⊢; rw [this]; exact (hr.2.2 x hx).1
  readyReads := by
    intro m m' o v q _ h hag
    show rdP m' q (Ptr.inF c) = _
    unfold rdP at h ⊢
    rw [hag _ (Or.inl ⟨q, Ptr.inF c, rfl, List.mem_singleton_self _, rfl⟩)]; exact h
  fitReads := fun _ _ h _ => h
  auxReads := fun _ _ => Iff.rfl
  auxPtr := fun _ _ h => h.elim
  repReadable := by
    rintro m o v hr r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
    · simp only [List.mem_singleton] at hf; subst hf; exact isSome_of_rdP hr.1
    · simp only [List.mem_singleton] at hf; subst hf; exact isSome_of_rdP (hr.2.2 x hx).1
  readyReadable := by
    rintro m o v q h r ⟨x, f, rfl, hf, rfl⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact isSome_of_rdP h
  memFlag hr hq := (hr.2.2 _ hq).1
  readyFlag h := h
  memRows h := h
  insRows h := by
    rcases List.mem_append.mp h with h | h
    · exact Or.inr h
    · simp at h; exact Or.inl h
  delRows h := List.mem_of_mem_erase h
  inW := List.mem_singleton_self _
  wnR _ h := h
  uniqKey := none
  find := fun _ h => nomatch h
  getChk := true
  get := by
    intro m o v q d _ hown hr _
    refine ⟨encV v, get_spec hlkG hown hr.1 (d + 0), ?_, ?_⟩
    · match v, hr.2.1 with
      | [], _ => simp [encV]
      | [x], _ => simp [encV]
    · match v with
      | [] => exact Or.inl rfl
      | x :: _ => exact Or.inr ⟨x, rfl⟩
  fitTriv := fun _ h => nomatch h

end ptr

end Amcc.Gen.Xref
