import Amcc.Gen.XrefIx
import Amcc.Gen.BheapProof

/-!
# A binary heap as an xref index

`Bheap`'s `IxSpec` (`Amcc/Gen/XrefProof.lean`), from its call
specifications (`Amcc/Gen/BheapProof.lean` and the modules it imports): the
view is the set of rows (its order is the heap's, not the client's); its
block (`aux`) is the array its owner points at; a ready row has its flag
clear, its `idx` readable and its key decodable; no row stops another going
in (a heap is not unique). An insert may grow the array, so it may trap on a
refused allocation, as `Thash`'s does.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Xref

open CSubset Amcc.Logic Amcc.Gen Amcc.Gen.BheapC
open Amcc.Gen.Rbtree (SepOn)

section bheap

variable (t : Bh)

theorem bheap_readable {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) :
    ∀ r, (NameFp (· = o) t.parFields r ∨ NameFp (· ∈ rs) t.rowFields r) → (readMem m r).isSome := by
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, -, hperm, -, hfl, hkey, -⟩ := hr
  rintro r (⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩)
  · simp only [Bh.parFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> exact isSome_of_rdP h
    · exact isSome_of_rdP hnN
    · exact isSome_of_rdP hmX
  · have hxs : x ∈ hs := hperm.mem_iff.mpr hx
    simp only [Bh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · have := hkey x hxs; unfold Bh.keyN at this
      show (rdP m x t.key).isSome
      cases h : rdP m x t.key <;> simp_all [RbtreeC.decKey]
    · rcases hcase with ⟨h0, -⟩ | ⟨-, b, -, ⟨vs, -, -, -, -, hcs⟩, -⟩
      · have : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; cases hxs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxs
        exact isSome_of_rdP (hcs i hi (by omega)).2
    · exact isSome_of_rdP (hfl x hxs)

theorem bheap_opW {m : Mem} {o : Path} {S : Path → Prop} {w : Path} (h : t.opW m o S w) :
    NameFp (· = o) t.parFields w ∨ NameFp S t.wFields w ∨ t.blkW m o w := by
  rcases h with ⟨f, hf, rfl⟩ | ⟨a, f, ha, hf, rfl⟩ | h
  · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨a, f, ha, hf, rfl⟩)
  · exact Or.inr (Or.inr h)

/-- A heap's ready row is not in it. -/
theorem bheap_not_mem {m : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs) {q : Path}
    (hq : rdP m q t.inl = some (.bool false)) : q ∉ rs := fun h => by
  rw [t.rep_flag hr h] at hq; cases hq

/-- **A binary heap as an index.** -/
def bheapIx (p : Program) (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c)) : IxSpec p t.c where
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
  insOp := "Insert"
  insRet := none
  kIns := 1
  kRem := 1
  kFind := 0
  insert := by
    intro m o v q d hf hown hr hrdy _ ⟨hsep, hcap⟩
    rcases t.insert_spec hv hlkI hlkR hlkU hown hr hf (bheap_not_mem t hr hrdy.1) hrdy hsep hcap d with
      ⟨k, hc, -⟩ | ⟨m', hc, hr', hpw, -, hblk, -⟩
    · exact Or.inr ⟨k, hc⟩
    · refine Or.inl ⟨m', hc, hr', List.mem_cons_self .., hpw.mono (fun w h => ?_), fun w hw' => ?_⟩
      · rcases bheap_opW t h with h | ⟨x, f, hx, hf, e⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨x, f, List.mem_cons.mp hx, hf, e⟩)
        · exact Or.inr (Or.inr h)
      obtain ⟨b, hb, rfl⟩ := hw'
      rcases hblk b hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, h, rfl⟩
  remove := by
    intro m o v q d hown hr hq
    obtain ⟨m', hc, hr', hrdy, -, hpw, hE, -⟩ := t.remove_spec hv hlkM hlkU hlkD hown hr hq d
    exact ⟨m', hc, hr', hrdy, hrdy.1, hpw.mono (fun w h => bheap_opW t h), fun w ⟨b, hb, e⟩ => ⟨b, by rw [← hE]; exact hb, e⟩⟩
  repReads := by
    intro m m' o v hr hag
    exact t.rep_frame hr (fun r hrfp => hag r (by
      rcases hrfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | h
      · exact Or.inl ⟨o, f, rfl, hf, rfl⟩
      · exact Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩)
      · exact Or.inr (Or.inr h)))
  readyReads := by
    intro m m' o v q _ ⟨h1, h2, h3⟩ hag
    have hR : ∀ f ∈ t.rowFields, rdP m' q f = rdP m q f := fun f hf => hag _ (Or.inl ⟨q, f, rfl, hf, rfl⟩)
    refine ⟨by rw [hR _ (by simp [Bh.rowFields])]; exact h1, by rw [hR _ (by simp [Bh.rowFields])]; exact h2, ?_⟩
    unfold Bh.keyN; rw [hR _ (by simp [Bh.rowFields])]; exact h3
  fitReads := by intros; trivial
  auxReads := by
    intro m m' o hag w
    have h : rdP m' o t.eE = rdP m o t.eE := hag _ ⟨o, t.eE, rfl, by simp [Bh.parFields], rfl⟩
    exact ⟨fun ⟨b, hb, e⟩ => ⟨b, by rw [← h]; exact hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, by rw [h]; exact hb, e⟩⟩
  auxPtr := by
    intro m o v hr w ⟨b, hb, e⟩
    subst e
    obtain ⟨hs, mx, -, -, hcase, -⟩ := hr
    rcases hcase with ⟨-, h⟩ | ⟨-, b', h, ⟨vs, hvs, -, hvp, -⟩, -⟩
    · rw [h] at hb; cases hb
    · rw [h] at hb; cases hb
      exact ⟨b, vs, rfl, hvs, fun x hx => (hvp x hx).elemV _⟩
  repReadable := fun hr r h => bheap_readable t hr r h
  readyReadable := by
    rintro m o v q ⟨h1, h2, h3⟩ r ⟨x, f, rfl, hf, rfl⟩
    simp only [Bh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · unfold Bh.keyN at h3; show (rdP m x t.key).isSome
      cases h : rdP m x t.key <;> simp_all [RbtreeC.decKey]
    · exact h2
    · exact isSome_of_rdP h1
  memFlag := fun hr hq => t.rep_flag hr hq
  readyFlag h := h.1
  memRows h := h
  insRows h := List.mem_cons.mp h
  delRows h := List.mem_of_mem_erase h
  inW := by simp [Bh.wFields, Bh.inl, Bheap.inF]
  wnR f h := by
    simp only [Bh.wFields, Bh.rowFields, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h <;> simp [h]
  uniqKey := none
  find := fun _ h => nomatch h
  fitTriv := fun _ _ => trivial

end bheap

end Amcc.Gen.Xref
