import Valloc.Refine.Alloc

/-!
# Growing the heap

The region source is the oracle: it returns `NULL` and changes nothing, or
a fresh C region disjoint from every region so far. A fresh region extends
the map from addresses to C regions; everything already represented stays
represented. `tlsf_add_region` then lays out the first block and the
sentinel, as `addRegion` does.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-! ## Moving to a state with one more region -/

section transfer

variable {st st' : St} {loc loc' : Nat → Nat} {Q : Nat → Prop}

theorem pto_transfer (hpt : ∀ a, Q a → pt st' loc' a = pt st loc a) {a : Option Nat}
    (ha : ∀ x, a = some x → Q x) : pto st' loc' a = pto st loc a := by
  cases a with
  | none => rfl
  | some x => exact hpt x (ha x rfl)

theorem HOk.transfer (hw : ∀ a, st'.word a = st.word a) (hpt : ∀ a, Q a → pt st' loc' a = pt st loc a) :
    ∀ {prev : Option Block} {l : List Block}, HOk st loc prev l →
      (∀ p, prev = some p → Q p.addr) → (∀ b ∈ l, Q b.addr) → HOk st' loc' prev l
  | _, [], _, _, _ => trivial
  | prev, b :: bs, ⟨h1, h2, h3⟩, hp, hq => by
    refine ⟨?_, by rw [hw, h2], HOk.transfer hw hpt h3 (fun p e => ?_) (fun c hc => hq c (by simp [hc]))⟩
    · rw [hw, h1]
      exact (pto_transfer hpt (fun x e => by
        cases prev with
        | none => cases e
        | some p => simp at e; subst e; exact hp p rfl)).symm
    · cases e; exact hq b (by simp)

theorem SOk.transfer (hw : ∀ a, st'.word a = st.word a) (hpt : ∀ a, Q a → pt st' loc' a = pt st loc a)
    {last : Option Block} {T : Nat} (h : SOk st loc last T) (hl : ∀ p, last = some p → Q p.addr) :
    SOk st' loc' last T := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by rw [hw, h2]⟩
  rw [hw, h1]
  exact (pto_transfer hpt (fun x e => by
    cases last with
    | none => cases e
    | some p => simp at e; subst e; exact hl p rfl)).symm

theorem LOk.transfer (hw : ∀ a, st'.word a = st.word a) (hpt : ∀ a, Q a → pt st' loc' a = pt st loc a) :
    ∀ {prev nxt : Option Nat} {l : List Nat}, LOk st loc prev l nxt →
      (∀ p, prev = some p → Q p) → (∀ p, nxt = some p → Q p) → (∀ x ∈ l, Q x) → LOk st' loc' prev l nxt
  | _, _, [], _, _, _, _ => trivial
  | prev, nxt, x :: xs, ⟨h1, h2, h3⟩, hp, hn, hq => by
    refine ⟨?_, ?_, LOk.transfer hw hpt h3 (fun p e => by cases e; exact hq x (by simp)) hn
      (fun c hc => hq c (by simp [hc]))⟩
    · rw [hw, h1]; exact (pto_transfer hpt hp).symm
    · rw [hw, h2]
      refine (pto_transfer hpt (fun y e => ?_)).symm
      cases xs with
      | nil => exact hn y (by simpa using e)
      | cons z zs => simp at e; subst e; exact hq z (by simp)

theorem CtlOk.transfer {hid : Nat} {L : Nat → List Nat} (hobj : ∀ f i, st'.obj hid f i = st.obj hid f i)
    (hpt : ∀ a, Q a → pt st' loc' a = pt st loc a) (h : CtlOk st hid loc L)
    (hq : ∀ c < classes, ∀ x ∈ L c, Q x) : CtlOk st' hid loc' L :=
  ⟨fun c hc => by
    rw [hobj, h.heads c hc]
    exact (pto_transfer hpt (fun x e => hq c hc x (List.mem_of_mem_head? e))).symm,
   fun fl hfl => by obtain ⟨m, h1, h2⟩ := h.slbm fl hfl; exact ⟨m, by rw [hobj]; exact h1, h2⟩,
   by obtain ⟨m, h1, h2⟩ := h.flbm; exact ⟨m, by rw [hobj]; exact h1, h2⟩⟩

end transfer

/-- One more C region, disjoint from the others: the same model state is
represented, with addresses of the new region mapped to it. -/
theorem Rep.extend {st st' : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {r B L : Nat} (hnone : st.regions r = none)
    (hreg' : ∀ r', st'.regions r' = if r' = r then some ⟨B, L⟩ else st.regions r')
    (hword : ∀ a, st'.word a = st.word a) (hobj : ∀ f i, st'.obj hid f i = st.obj hid f i)
    (hdisj : ∀ r' R, st.regions r' = some R → B + L ≤ R.base ∨ R.base + R.len ≤ B) :
    Rep st' hid (fun a => if B ≤ a ∧ a < B + L then r else loc a) s := by
  let Q : Nat → Prop := fun a => ∃ R ∈ s.regions, R.base ≤ a ∧ a < R.base + R.len
  -- old addresses keep their region
  have hold : ∀ a, Q a → (if B ≤ a ∧ a < B + L then r else loc a) = loc a ∧ st'.regions (loc a) = st.regions (loc a) ∧
      st.regions (loc a) ≠ none := by
    intro a ⟨R, hR, h1, h2⟩
    obtain ⟨CR, hc1, hc2, hc3, hloc⟩ := hr.regs R hR
    have hla := hloc a h1 h2
    have hne : loc a ≠ r := by
      intro e; rw [← hla, e, hnone] at hc1; cases hc1
    have hout : ¬(B ≤ a ∧ a < B + L) := by
      have := hdisj _ _ hc1; omega
    refine ⟨by simp only [hout, if_false], by rw [hreg', if_neg hne], by rw [hla, hc1]; simp⟩
  have hpt : ∀ a, Q a → pt st' (fun a => if B ≤ a ∧ a < B + L then r else loc a) a = pt st loc a := by
    intro a ha
    obtain ⟨h1, h2, _⟩ := hold a ha
    simp only [pt, St.baseOf]
    rw [h1, h2]
  have hQb : ∀ R ∈ s.regions, ∀ b ∈ R.blocks, Q b.addr := by
    intro R hR b hb
    have hw := (hs.ok R hR).within hb
    have := pad_spec R.base
    simp only [Block.stop, Model.hdr, Model.Region.start] at hw
    exact ⟨R, hR, by omega, by omega⟩
  have hQl : ∀ c, ∀ x ∈ s.getList c, Q x := by
    intro c x hx
    obtain ⟨z, hz, hza, _⟩ := hs.listed c x hx
    obtain ⟨R, hR, hzR⟩ := List.mem_flatMap.1 hz
    exact hza ▸ hQb R hR z hzR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ R₁ R₂ h1 h2 hne
    rw [hreg'] at h1 h2
    by_cases e1 : r₁ = r
    · rw [if_pos e1] at h1; cases h1
      rw [if_neg (fun e => hne (e1.trans e.symm))] at h2
      have := hdisj _ _ h2; simp only at this ⊢; omega
    · rw [if_neg e1] at h1
      by_cases e2 : r₂ = r
      · rw [if_pos e2] at h2; cases h2
        have := hdisj _ _ h1; simp only at this ⊢; omega
      · rw [if_neg e2] at h2; exact hr.disj r₁ r₂ R₁ R₂ h1 h2 hne
  · intro R hR
    obtain ⟨CR, hc1, hc2, hc3, hloc⟩ := hr.regs R hR
    have hlen := (hs.ok R hR).len_pos
    obtain ⟨hb1, hb2, _⟩ := hold R.base ⟨R, hR, Nat.le_refl _, by omega⟩
    refine ⟨CR, by rw [hb1, hb2]; exact hc1, hc2, hc3, fun a h1 h2 => ?_⟩
    obtain ⟨ha1, _, _⟩ := hold a ⟨R, hR, h1, h2⟩
    rw [ha1, hb1]; exact hloc a h1 h2
  · intro R hR hbig
    obtain ⟨hH, hS⟩ := hr.hdr R hR hbig
    refine ⟨HOk.transfer hword hpt hH (fun p e => by cases e) (hQb R hR), SOk.transfer hword hpt hS ?_⟩
    intro p e
    exact hQb R hR p (List.mem_of_getLast? e)
  · intro c hc
    exact LOk.transfer hword hpt (hr.lst c hc) (fun p e => by cases e) (fun p e => by cases e) (hQl c)
  · exact CtlOk.transfer hobj hpt hr.ctl (fun c _ => hQl c)

theorem find_add_region : P.find "tlsf_add_region" = some fAddRegion := by rfl

set_option maxHeartbeats 4000000 in
/-- `tlsf_add_region` on fresh memory computes `addRegion`. -/
theorem add_region_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) {r B L bytes : Nat} (hCR : st.regions r = some ⟨B, L⟩)
    (hloc : ∀ a, B ≤ a → a < B + L → loc a = r) (hbL : bytes ≤ L) (hb0 : 0 < bytes)
    (hbmax : bytes ≤ 2 ^ 30) (hfresh : ∀ R ∈ s.regions, B + bytes ≤ R.base ∨ R.base + R.len ≤ B) :
    ∃ st', callStmt P X (n + 4) "tlsf_add_region" [.obj hid, pt st loc B, .int .w64 bytes] st =
      .ok (.int .w32 1, st') ∧ st'.regions = st.regions ∧ Rep st' hid loc (addRegion s ⟨B, bytes⟩) ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  have hbase : st.baseOf r = B := baseOf_eq hCR
  have hin : ∀ a, B ≤ a → a + 8 ≤ B + bytes → a % 8 = 0 →
      PtOk st loc a ∧ loc a = r ∧ st.baseOf (loc a) ≤ a := by
    intro a h1 h2 h3
    have hla := hloc a h1 (by omega)
    exact ⟨⟨⟨B, L⟩, by rw [hla]; exact hCR, h1, by simp only; omega, h3⟩, hla, by rw [hla, hbase]; exact h1⟩
  have hlB : loc B = r := hloc B (Nat.le_refl _) (by omega)
  have hCRB : st.regions (loc B) = some ⟨B, L⟩ := by rw [hlB]; exact hCR
  have hpad := pad_spec B
  by_cases hbig : pad B + 48 ≤ bytes
  · have hbig' : (8 - B % 8) % 8 + (16 + 16 + 16) ≤ bytes := by simp only [pad] at hbig; omega
    have hpe : (8 - B % 8) % 8 = pad B := rfl
    have hu1 : (bytes - pad B) / 8 * 8 ≤ bytes - pad B := Nat.div_mul_le_self _ _
    have hu2 : 48 ≤ (bytes - pad B) / 8 * 8 := by omega
    -- the words of the first block and the sentinel
    have hb := hin (B + pad B) (by omega) (by omega) hpad.1
    have hb8 := hin (B + pad B + 8) (by omega) (by omega) (by omega)
    have hb16 := hin (B + pad B + 16) (by omega) (by omega) (by omega)
    have hb24 := hin (B + pad B + 24) (by omega) (by omega) (by omega)
    have he := hin (B + pad B + (16 + ((bytes - pad B) / 8 * 8 - (16 + 16)))) (by omega) (by omega) (by omega)
    have he8 := hin (B + pad B + (16 + ((bytes - pad B) / 8 * 8 - (16 + 16))) + 8) (by omega) (by omega)
      (by omega)
    rw [← hpe] at hb hb8 hb16 hb24 he he8
    obtain ⟨hq0, hbl, hbb⟩ := hb
    obtain ⟨hq80, hb8l, hb8b⟩ := hb8
    obtain ⟨hq160, hb16l, hb16b⟩ := hb16
    obtain ⟨hq240, hb24l, hb24b⟩ := hb24
    obtain ⟨he0, hel, heb⟩ := he
    obtain ⟨he80, he8l, he8b⟩ := he8
    have hBb : st.baseOf (loc B) ≤ B := by rw [hlB, hbase]; exact Nat.le_refl _
    have hbl' : loc (B + (8 - B % 8) % 8) = loc B := by rw [hbl, hlB]
    have hel' : loc (B + (8 - B % 8) % 8 + (16 + ((bytes - (8 - B % 8) % 8) / 8 * 8 - (16 + 16)))) =
        loc (B + (8 - B % 8) % 8) := by rw [hel, hbl]
    have he8l' : loc (B + (8 - B % 8) % 8 + (16 + ((bytes - (8 - B % 8) % 8) / 8 * 8 - (16 + 16))) + 8) =
        loc (B + (8 - B % 8) % 8 + (16 + ((bytes - (8 - B % 8) % 8) / 8 * 8 - (16 + 16)))) := by rw [he8l, hel]
    have hb8l' : loc (B + (8 - B % 8) % 8 + 8) = loc (B + (8 - B % 8) % 8) := by rw [hb8l, hbl]
    -- names for the first block and the sentinel
    generalize hbd : B + (8 - B % 8) % 8 = b at *
    generalize hSd : (bytes - (8 - B % 8) % 8) / 8 * 8 - (16 + 16) = S at *
    have hS8 : S % 8 = 0 := by omega
    have hSb : b + 16 + S + 16 ≤ B + bytes := by omega
    have hSge : 16 ≤ S := by omega
    have hblkC : ∀ R ∈ s.regions, ∀ y ∈ R.blocks, y.stop + 16 ≤ B ∨ B + bytes ≤ y.addr := by
      intro R hR y hy
      have hw := (hs.ok R hR).rshape.within hy
      obtain ⟨CR, hc1, hc2, hc3, _⟩ := hr.regs R hR
      have := hfresh R hR
      have := pad_spec R.base
      simp only [Block.stop, Model.hdr, Model.Region.start] at hw ⊢
      omega
    have hTC : ∀ R ∈ s.regions, R.big = true → R.sentinel + 16 ≤ B ∨ B + bytes ≤ R.base := by
      intro R hR hbg
      have := (hs.ok R hR).rshape.sent_bounds hbg
      have := hfresh R hR
      omega
    have hzC : ∀ c, ∀ z ∈ s.getList c, z + 32 ≤ B ∨ B + bytes ≤ z := by
      intro c z hz
      obtain ⟨y, hy, hya, _⟩ := (hs.lists c z).1 hz
      subst hya
      obtain ⟨R, hR, hyR⟩ := List.mem_flatMap.1 hy
      have h1 := hblkC R hR y hyR
      have h2 := (hs.facts hy).min
      simp only [Block.stop, Model.hdr] at h1
      omega
    generalize hstt : (((st.write (b + 0) Val.null).write (b + 8) (Val.int W.w64 (S + 1))).write
        (b + (16 + S) + 0) (pt st loc b)).write (b + (16 + S) + 8) (Val.int W.w64 2) = stt
    have hregt : stt.regions = st.regions := by rw [← hstt]; rfl
    have hobjt : ∀ f i, stt.obj hid f i = st.obj hid f i := by intro f i; rw [← hstt]; rfl
    have hwt : ∀ a, (a + 8 ≤ B ∨ B + bytes ≤ a) → stt.word a = st.word a := by
      intro a ha; rw [← hstt]; wsimp
    let blk : Block := ⟨b, S, true⟩
    let s' : State := { s with regions := ⟨B, bytes, [blk]⟩ :: s.regions }
    have hc : insertClass S < classes := insertClass_lt_classes (by omega)
    have hwb : WordsOk st loc b :=
      ⟨hbb, hq0, hq80, hq160, hq240, hb8l', hb16l.trans hbl.symm, hb24l.trans hbl.symm⟩
    -- before the insert, the new region is represented
    have hr' : Rep stt hid loc s' := by
      refine ⟨St.Disjoint.congr hr.disj hregt, ?_, ?_, ?_, hr.ctl.congr hregt hobjt⟩
      · intro R hR
        rcases List.mem_cons.1 hR with rfl | hR
        · refine ⟨⟨B, L⟩, by rw [hregt]; exact hCRB, Nat.le_refl _, by simp only; omega,
            fun a h1 h2 => by rw [hloc a h1 (by simp only at h2; omega), hlB]⟩
        · obtain ⟨CR, h1, h2⟩ := hr.regs R hR
          exact ⟨CR, by rw [hregt]; exact h1, h2⟩
      · intro R hR hbg
        rcases List.mem_cons.1 hR with rfl | hR
        · have hsent : (⟨B, bytes, [blk]⟩ : Model.Region).sentinel = b + (16 + S) := by
            simp only [Model.Region.sentinel, Model.Region.start, Model.Region.usable, Model.hdr, pad]
            omega
          refine ⟨⟨?_, ?_, trivial⟩, ?_, ?_⟩
          · show stt.word b = _; rw [← hstt]; wsimp; rfl
          · show stt.word (b + 8) = _; rw [← hstt]; wsimp; rfl
          · show stt.word _ = _; rw [hsent, ← hstt]; wsimp
            simp [pto]; rfl
          · show stt.word _ = _; rw [hsent, ← hstt]; wsimp; rfl
        · obtain ⟨hH, hS⟩ := hr.hdr R hR hbg
          have hT := hTC R hR hbg
          refine ⟨HOk.frame hregt hH (fun y hy => ?_), ?_⟩
          · have h1 := hblkC R hR y hy
            simp only [Block.stop, Model.hdr] at h1
            have h2 := (hs.facts (List.mem_flatMap.2 ⟨R, hR, hy⟩)).min
            exact ⟨hwt _ (by omega), hwt _ (by omega)⟩
          · obtain ⟨h1, h2⟩ := hS
            have h3 := (hs.ok R hR).rshape.sent_bounds hbg
            exact ⟨by rw [hwt _ (by omega), h1, pto_congr hregt], by rw [hwt _ (by omega), h2]⟩
      · intro c hc
        refine LOk.frame hregt (hr.lst c hc) (fun z hz => ?_)
        have := hzC c z hz
        exact ⟨hwt _ (by omega), hwt _ (by omega)⟩
    -- the model's result
    have hfr : s.fresh ⟨B, bytes⟩ = true := by
      simp only [State.fresh, Blk.stop, maxRegion, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      exact ⟨⟨hb0, hbmax⟩, fun R hR => hfresh R hR⟩
    have hm : addRegion s ⟨B, bytes⟩ = s'.push blk := by
      simp only [addRegion, hfr, if_true, firstBlock, hbig, if_true, s', blk]
      rw [← hbd, ← hSd]; rfl
    have hI := addRegion_inv hs ⟨B, bytes⟩
    rw [hm] at hI
    have hball : blk ∈ s'.allBlocks := List.mem_flatMap.2 ⟨_, List.mem_cons_self .., by simp⟩
    have hs' : Shape s' := by
      refine ⟨hs.size, fun R hR => (hI.ok R hR).rshape, hI.disjoint, hI.spans, ?_, hs.nodup⟩
      intro c a ha
      obtain ⟨y, hy, h⟩ := (hs.lists c a).1 ha
      exact ⟨y, List.mem_flatMap.2 (by
        obtain ⟨R, hR, hyR⟩ := List.mem_flatMap.1 hy
        exact ⟨R, List.mem_cons_of_mem _ hR, hyR⟩), h⟩
    have hbn : ∀ c, b ∉ s.getList c := fun c h => by have := hzC c b h; omega
    obtain ⟨st₄, hins, hreg₄, hw₄, ho₄, hlok₄, hctl₄⟩ :=
      insert_spec (X := X) (n := n) (st := stt) (hid := hid) (loc := loc) (L := s.getList)
        (b := b) (s := S) (f := 1) (by rw [← hstt]; wsimp) (by omega) (by omega) (by omega)
        (hbn _) (hs.nodup _)
        (fun z hz => by have := hzC _ z hz; omega)
        (fun a ha b hb hab => hs.shape.list_spaced ha hb hab) (St.Disjoint.congr hr.disj hregt)
        (hr.ctl.congr hregt hobjt)
        (LOk.frame hregt (hr.lst _ hc) (fun z hz => by
          have := hzC _ z hz
          exact ⟨hwt _ (by omega), hwt _ (by omega)⟩))
        (fun z hz => (hr.list_words hs.shape z hz).congr hregt) (hwb.congr hregt)
    rw [pt_congr hregt, ← hstt, ← hbd, ← hSd] at hins
    have hr₄ := hr'.after_link hs' hball (fun c h => hbn c h) hc hreg₄ hw₄ hlok₄ hctl₄
    refine ⟨st₄, ?_, hreg₄.trans hregt, by rw [hm]; exact hr₄, ?_, ?_⟩
    rotate_left
    · intro a ⟨u, hu, huf, h1, h2⟩
      obtain ⟨R₀, hR₀, huR⟩ := List.mem_flatMap.1 hu
      have h3 := hblkC R₀ hR₀ u huR
      simp only [Block.stop, Model.hdr] at h2 h3
      rw [hw₄ a (by omega) (by omega) (fun z hz =>
        (hs.shape.used_notLink ⟨u, hu, huf, h1, by simp only [Block.stop, Model.hdr]; omega⟩
          (List.mem_of_mem_head? hz)).2)]
      exact hwt a (by omega)
    · intro id f i h
      rw [ho₄ id f i h, show stt.obj = st.obj by rw [← hstt]; rfl]
    apply callStmt_ok_res find_add_region rfl _ rfl
    all_goals (try simp only [fAddRegion])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · -- too small for a block: nothing to lay out
    have hbig' : ¬((8 - B % 8) % 8 + (16 + 16 + 16) ≤ bytes) := by simp only [pad] at hbig; omega
    have hfr : s.fresh ⟨B, bytes⟩ = true := by
      simp only [State.fresh, Blk.stop, maxRegion, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      exact ⟨⟨hb0, hbmax⟩, fun R hR => hfresh R hR⟩
    have hm : addRegion s ⟨B, bytes⟩ = { s with regions := ⟨B, bytes, []⟩ :: s.regions } := by
      simp only [addRegion, hfr, if_true, firstBlock, show ¬(pad B + 48 ≤ bytes) from hbig, if_false]
    refine ⟨st, ?_, rfl, ?_, fun _ _ => rfl, ObjFrame.refl⟩
    · apply callStmt_ok_res find_add_region rfl _ rfl
      all_goals (try simp only [fAddRegion])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    · rw [hm]
      refine ⟨hr.disj, ?_, ?_, hr.lst, hr.ctl⟩
      · intro R hR
        rcases List.mem_cons.1 hR with rfl | hR
        · exact ⟨⟨B, L⟩, hCRB, Nat.le_refl _, by simp only; omega,
            fun a h1 h2 => by rw [hloc a h1 (by simp only at h2; omega), hlB]⟩
        · exact hr.regs R hR
      · intro R hR hb
        rcases List.mem_cons.1 hR with rfl | hR
        · simp [Model.Region.big] at hb; omega
        · exact hr.hdr R hR hb


/-! ## The region source -/

/-- What one call of the region source may do: return `NULL` and change
nothing, or return a new C region of at least `bytes` bytes, disjoint from
every region so far, leaving memory and objects alone. -/
def SourceStep (st : St) (bytes : Nat) (v : Val) (st' : St) : Prop :=
  (v = .null ∧ st' = st) ∨
  ∃ r B L, v = .ptr r 0 ∧ st.regions r = none ∧
    (∀ r', st'.regions r' = if r' = r then some ⟨B, L⟩ else st.regions r') ∧
    (∀ a, st'.word a = st.word a) ∧ (∀ id f i, st'.obj id f i = st.obj id f i) ∧ bytes ≤ L ∧
    (∀ r' R, st.regions r' = some R → B + L ≤ R.base ∨ R.base + R.len ≤ B)

/-- The oracle (`Val.ext 0`): it always answers, with a `SourceStep`. This is
the one assumption of the refinement. -/
def SourceOk (X : Ext) : Prop :=
  ∀ st ctx bytes, ∃ v st', X 0 st [ctx, .int .w64 bytes] = some (v, st') ∧ SourceStep st bytes v st'

/-- The address map after the source hands over the region at `B`. -/
def locAdd (loc : Nat → Nat) (r B L : Nat) : Nat → Nat := fun a => if B ≤ a ∧ a < B + L then r else loc a

theorem find_grow : P.find "tlsf_grow" = some fGrow := by rfl

/-- The size `tlsf_grow` asks for. -/
def growBytes (g t : Nat) : Nat := min (2 ^ 30) (max g (t + t / 32 + 64))

set_option maxHeartbeats 4000000 in
/-- `tlsf_grow`: ask the source once; on success add the region. -/
theorem grow_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) (hX : SourceOk X) {ctx : Val} {g t : Nat}
    (hsrc : st.obj hid .src 0 = .ext 0) (hctx : st.obj hid .src_ctx 0 = ctx) (hctxu : ctx ≠ .undef)
    (hgrow : st.obj hid .grow_bytes 0 = .int .w64 g) (hg : g < 2 ^ 63) (ht : t < 2 ^ 32) :
    ∃ (res : Val) (st' : St) (o : Option Blk), callStmt P X (n + 5) "tlsf_grow" [.obj hid, .int .w64 t] st = .ok (res, st') ∧
      (o = none → res = .int .w32 0 ∧ st' = st) ∧
      (∀ blk, o = some blk → blk.size = growBytes g t ∧ res = .int .w32 1 ∧
        ∃ loc', Rep st' hid loc' (addRegion s blk) ∧ PtSame s st st' loc loc') ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  obtain ⟨v, st₀, hXa, hstep⟩ := hX st ctx (growBytes g t)
  have hshr : t >>> 5 = t / 32 := Nat.shiftRight_eq_div_pow t 5
  have hgb : growBytes g t ≤ 2 ^ 30 ∧ 64 ≤ growBytes g t := by unfold growBytes; omega
  -- the size the C computes, case by case
  obtain ⟨T, hT, hcase⟩ : ∃ T, growBytes g t = T ∧
      ((t + t >>> 5 + 64 < g ∧ g > 1073741824 ∧ T = 1073741824) ∨
       (t + t >>> 5 + 64 < g ∧ ¬ g > 1073741824 ∧ T = g) ∨
       (¬ t + t >>> 5 + 64 < g ∧ t + t >>> 5 + 64 > 1073741824 ∧ T = 1073741824) ∨
       (¬ t + t >>> 5 + 64 < g ∧ ¬ t + t >>> 5 + 64 > 1073741824 ∧ T = t + t >>> 5 + 64)) := by
    refine ⟨_, rfl, ?_⟩
    unfold growBytes
    by_cases h1 : t + t >>> 5 + 64 < g <;> by_cases h2 : g > 1073741824 <;>
      by_cases h3 : t + t >>> 5 + 64 > 1073741824 <;> simp only [h1, h2, h3, true_and, false_and,
        not_true_eq_false, not_false_eq_true, or_true, false_or, or_false] <;> omega
  rw [hT] at hXa
  clear hshr
  have hshape := hs.shape
  rcases hstep with ⟨hv, hst⟩ | ⟨r, B, L, rfl, hnone, hreg', hword, hobj, hbL, hdisj⟩
  · rw [hv, hst] at hXa
    refine ⟨.int .w32 0, st, none, ?_, fun _ => ⟨rfl, rfl⟩, (fun _ h => by cases h), fun _ _ => rfl,
      ObjFrame.refl⟩
    rcases hcase with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    · apply callStmt_ok_res find_grow rfl _ rfl
      all_goals (try simp only [fGrow])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
  · have hr0 := hr.extend hshape hnone hreg' hword (fun f i => hobj hid f i) hdisj
    have hCR : st₀.regions r = some ⟨B, L⟩ := by rw [hreg']; simp
    have hL : 0 < L := by omega
    have hloc' : ∀ a, B ≤ a → a < B + L → (fun a => if B ≤ a ∧ a < B + L then r else loc a) a = r :=
      fun a h1 h2 => by simp [h1, h2]
    have hfresh : ∀ R ∈ s.regions, B + growBytes g t ≤ R.base ∨ R.base + R.len ≤ B := by
      intro R hR
      obtain ⟨CR, hc1, hc2, hc3, _⟩ := hr.regs R hR
      have := hdisj _ _ hc1
      have := (hs.ok R hR).len_pos
      omega
    obtain ⟨st'', hadd, hreg'', hr'', hfr'', hof''⟩ := add_region_spec (X := X) (n := n) (bytes := growBytes g t)
      hr0 hs hCR hloc' (by omega) (by omega) (by omega) hfresh
    have hpt : pt st₀ (fun a => if B ≤ a ∧ a < B + L then r else loc a) B = .ptr r 0 := by
      simp [pt, locAdd, St.baseOf, hCR, hL]
    rw [hpt, hT] at hadd
    refine ⟨.int .w32 1, st'', some ⟨B, growBytes g t⟩, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left
    · intro h; cases h
    · intro blk h; cases h
      refine ⟨rfl, rfl, _, hr'', fun a ⟨R, hR, h1, h2⟩ => ?_⟩
      obtain ⟨CR, hc1, hc2, hc3, hloc⟩ := hr.regs R hR
      have hla := hloc a h1 h2
      have hne : loc a ≠ r := by
        intro e; rw [← hla, e, hnone] at hc1; cases hc1
      have hout : ¬(B ≤ a ∧ a < B + L) := by have := hdisj _ _ hc1; omega
      simp only [pt, St.baseOf]
      rw [if_neg hout, hreg'', hreg', if_neg hne]
    · intro a ha; rw [hfr'' a ha, hword]
    · exact ObjFrame.trans (fun id f i _ => hobj id f i) hof''
    · rcases hcase with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
      · apply callStmt_ok_res find_grow rfl _ rfl
        all_goals (try simp only [fGrow])
        all_goals cunfold
        all_goals (try simp only [seqs, when])
        crun
        all_goals try cside

theorem find_alloc : P.find "tlsf_alloc" = some fAlloc := by rfl

/-- The checks `tlsf_alloc` makes are the model's. -/
theorem alloc_checks {nn al : Nat} :
    (nn ≠ 0 ∧ al ≠ 0 ∧ al &&& (al - 1) = 0 ∧ nn ≤ 2 ^ 30 ∧ al ≤ 2 ^ 30 - nn) ↔
      ¬(nn = 0 ∨ !pow2 al ∨ 2 ^ 30 < nn + al) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hp := (and_pred_eq_zero_iff h2).1 h3
    have := pow2_of_isPow2 hp (by omega)
    simp [h1, this]; omega
  · intro h
    simp only [not_or, Bool.not_eq_true', Bool.not_eq_false, Nat.not_lt] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h0 := pow2_pos h2
    obtain ⟨k, _, e⟩ := pow2_spec h2
    refine ⟨h1, by omega, (and_pred_eq_zero_iff (by omega)).2 ⟨k, e⟩, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- `tlsf_alloc` refines `allocGrow` with the region source as oracle: the
source's answer (the base of the region it gave, if any) is the model's
`src`. The C returns the model's address or `NULL`, and its state represents
the model's in every case. -/
theorem alloc_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) (hX : SourceOk X) {ctx : Val} {g nn al : Nat}
    (hsrc : st.obj hid .src 0 = .ext 0 ∨ st.obj hid .src 0 = .null) (hctx : st.obj hid .src_ctx 0 = ctx)
    (hctxu : ctx ≠ .undef) (hgrow : st.obj hid .grow_bytes 0 = .int .w64 g) (hg : g < 2 ^ 63)
    (hn : nn < 2 ^ 64) (hal : al < 2 ^ 64) :
    ∃ (v : Val) (st' : St) (o : Option Nat) (loc' : Nat → Nat),
      callStmt P X (n + 6) "tlsf_alloc" [.obj hid, .int .w64 nn, .int .w64 al] st = .ok (v, st') ∧
      v = (match (allocGrow s nn al g fun _ => o).1 with
        | some p => pt st' loc' p
        | none => .null) ∧
      Rep st' hid loc' (allocGrow s nn al g fun _ => o).2 ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' ∧
      PtSame s st st' loc loc' := by
  by_cases hok : nn ≠ 0 ∧ al ≠ 0 ∧ al &&& (al - 1) = 0 ∧ nn ≤ 2 ^ 30 ∧ al ≤ 2 ^ 30 - nn
  · have hrej := alloc_checks.1 hok
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok
    have hpw : pow2 al = true := by
      have := hrej; simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at this; exact this.2.1
    have hle : nn + al ≤ 2 ^ 30 := by omega
    have hadj := adjust_ge nn
    have hadj' := hadj.2.2 (by omega)
    -- the size the C searches for
    obtain ⟨tC, htC, ht8⟩ : ∃ tC, need nn al = tC ∧
        ((al ≤ 8 ∧ tC = adjust nn) ∨ (¬ al ≤ 8 ∧ tC = adjust nn + al + 24)) := by
      refine ⟨_, rfl, ?_⟩
      by_cases h8 : al ≤ 8 <;> simp [need, h8]
    have htlt : tC < 2 ^ 32 := by rcases ht8 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    obtain ⟨v₁, st₁, hfit, hfs, hfn, hff, hfo⟩ := fit_spec (X := X) (n := n) hr hs h1 hpw hle
    rw [htC] at hfit
    cases hA : allocate s nn al with
    | some ps =>
      obtain ⟨p, s1⟩ := ps
      obtain ⟨hv₁, hreg₁, hr₁⟩ := hfs p s1 hA
      have hAG : ∀ o, allocGrow s nn al g (fun _ => o) = (some p, s1) := by
        intro o; simp only [allocGrow, hA]
      subst hv₁
      refine ⟨pt st loc p, st₁, none, loc, ?_, ?_, ?_, hff, hfo, PtSame.of_regions hreg₁⟩
      rotate_left
      · rw [hAG]; simp only; rw [pt_congr hreg₁]
      · rw [hAG]; exact hr₁
      rcases ht8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩ <;>
      · apply callStmt_ok_res find_alloc rfl _ rfl
        all_goals (try simp only [fAlloc])
        all_goals cunfold
        all_goals (try simp only [seqs, when])
        crun
        all_goals try cside
    | none =>
      obtain ⟨hv₁, hst₁⟩ := hfn hA
      clear hfs hfn hff hfo
      subst hv₁ hst₁
      rcases hsrc with hsrc | hsrc
      · -- ask the source
        obtain ⟨res, st₂, o, hgr, hgo, hgs, hgf, hgo'⟩ := grow_spec (X := X) (n := n) (t := tC) hr hs hX hsrc hctx
          hctxu hgrow hg htlt
        cases o with
        | none =>
          obtain ⟨hres, hst2⟩ := hgo rfl
          rw [hres, hst2] at hgr
          have hAG : allocGrow s nn al g (fun _ => none) = (none, s) := by
            simp only [allocGrow, hA, if_neg hrej]
          refine ⟨.null, st₁, none, loc, ?_, ?_, ?_, fun _ _ => rfl, ObjFrame.refl, PtSame.of_regions rfl⟩
          rotate_left
          · rw [hAG]
          · rw [hAG]; exact hr
          rcases ht8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩ <;>
          · apply callStmt_ok_res find_alloc rfl _ rfl
            all_goals (try simp only [fAlloc])
            all_goals cunfold
            all_goals (try simp only [seqs, when])
            crun
            all_goals try cside
        | some blk =>
          obtain ⟨hbs, hres, loc', hr₂, hps₂⟩ := hgs blk rfl
          rw [hres] at hgr
          have hs₂ := addRegion_inv hs blk
          obtain ⟨v₃, st₃, hfit₂, hfs₂, hfn₂, hff₂, hfo₂⟩ := fit_spec (X := X) (n := n) hr₂ hs₂ h1 hpw hle
          rw [htC] at hfit₂
          have hblk : blk = ⟨blk.addr, request nn al g⟩ := by
            cases blk with
            | mk B sz =>
              simp only at hbs ⊢
              rw [hbs, ← htC]; rfl
          cases hA2 : allocate (addRegion s blk) nn al with
          | some ps =>
            obtain ⟨p, s2⟩ := ps
            obtain ⟨hv₃, hreg₃, hr₃⟩ := hfs₂ p s2 hA2
            rw [hv₃] at hfit₂
            clear hfs₂ hfn₂
            have hAG : allocGrow s nn al g (fun _ => some blk.addr) = (some p, s2) := by
              simp only [allocGrow, hA, if_neg hrej]; rw [← hblk, hA2]
            refine ⟨pt st₂ loc' p, st₃, some blk.addr, loc', ?_, ?_, ?_,
              fun a ha => (hff₂ a ha.addRegion).trans (hgf a ha), ObjFrame.trans hgo' hfo₂,
              hps₂.trans (PtSame.of_regions hreg₃)⟩
            rotate_left
            · rw [hAG]; simp only; rw [pt_congr hreg₃]
            · rw [hAG]; exact hr₃
            rcases ht8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩ <;>
            · apply callStmt_ok_res find_alloc rfl _ rfl
              all_goals (try simp only [fAlloc])
              all_goals cunfold
              all_goals (try simp only [seqs, when])
              crun
              all_goals try cside
          | none =>
            obtain ⟨hv₃, hst₃⟩ := hfn₂ hA2
            rw [hv₃, hst₃] at hfit₂
            clear hfs₂ hfn₂
            have hAG : allocGrow s nn al g (fun _ => some blk.addr) = (none, addRegion s blk) := by
              simp only [allocGrow, hA, if_neg hrej]; rw [← hblk, hA2]
            refine ⟨.null, st₂, some blk.addr, loc', ?_, ?_, ?_, hgf, hgo', hps₂⟩
            rotate_left
            · rw [hAG]
            · rw [hAG]; exact hr₂
            rcases ht8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩ <;>
            · apply callStmt_ok_res find_alloc rfl _ rfl
              all_goals (try simp only [fAlloc])
              all_goals cunfold
              all_goals (try simp only [seqs, when])
              crun
              all_goals try cside
      · -- no source: no growth
        have hAG : allocGrow s nn al g (fun _ => none) = (none, s) := by
          simp only [allocGrow, hA, if_neg hrej]
        refine ⟨.null, st₁, none, loc, ?_, ?_, ?_, fun _ _ => rfl, ObjFrame.refl, PtSame.of_regions rfl⟩
        rotate_left
        · rw [hAG]
        · rw [hAG]; exact hr
        rcases ht8 with ⟨h8, rfl⟩ | ⟨h8, rfl⟩ <;>
        · apply callStmt_ok_res find_alloc rfl _ rfl
          all_goals (try simp only [fAlloc])
          all_goals cunfold
          all_goals (try simp only [seqs, when])
          crun
          all_goals try cside
  · -- rejected
    have hrej := (not_congr alloc_checks).1 hok
    simp only [Decidable.not_not] at hrej
    have hnone : ∀ src, allocGrow s nn al g src = (none, s) := by
      intro src
      have : allocate s nn al = none := by unfold allocate; rw [if_pos hrej]
      simp only [allocGrow, this, if_pos hrej]
    refine ⟨.null, st, none, loc, ?_, ?_, ?_, fun _ _ => rfl, ObjFrame.refl, PtSame.of_regions rfl⟩
    rotate_left
    · rw [hnone]
    · rw [hnone]; exact hr
    have h1 : nn = 0 ∨ (nn ≠ 0 ∧ al = 0) ∨ (nn ≠ 0 ∧ al ≠ 0 ∧ al &&& (al - 1) ≠ 0) ∨
        (nn ≠ 0 ∧ al ≠ 0 ∧ al &&& (al - 1) = 0 ∧ ¬ nn ≤ 2 ^ 30) ∨
        (nn ≠ 0 ∧ al ≠ 0 ∧ al &&& (al - 1) = 0 ∧ nn ≤ 2 ^ 30 ∧ ¬ al ≤ 2 ^ 30 - nn) := by
      by_cases c1 : nn = 0
      · exact Or.inl c1
      by_cases c2 : al = 0
      · exact Or.inr (Or.inl ⟨c1, c2⟩)
      by_cases c3 : al &&& (al - 1) = 0
      · by_cases c4 : nn ≤ 2 ^ 30
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, c2, c3, c4, fun c5 => hok ⟨c1, c2, c3, c4, c5⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, c3, c4⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨c1, c2, c3⟩))
    rcases h1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;>
    · apply callStmt_ok_res find_alloc rfl _ rfl
      all_goals (try simp only [fAlloc])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside

end Valloc.Refine
