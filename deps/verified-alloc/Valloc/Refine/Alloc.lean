import Valloc.Refine.Free
import Valloc.Refine.Search
import Valloc.Refine.Split

/-!
# `tlsf_alloc` refines `allocGrow`

Through `tlsf_search` (`State.search`), `tlsf_unlink` (popping the list
head), `tlsf_trim_leading` (`carveLead`), `tlsf_trim_trailing` and
`tlsf_mark_used` (`carveTrail`), and `tlsf_grow` (the region source).
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_trim_trailing : P.find "tlsf_trim_trailing" = some fTrimTrailing := by rfl
theorem find_trim_leading : P.find "tlsf_trim_leading" = some fTrimLeading := by rfl
theorem find_mark_used : P.find "tlsf_mark_used" = some fMarkUsed := by rfl

theorem CtlOk.congr {st st' : St} {hid : Nat} {loc : Nat → Nat} {L : Nat → List Nat}
    (h : CtlOk st hid loc L) (hreg : st'.regions = st.regions)
    (ho : ∀ f i, st'.obj hid f i = st.obj hid f i) : CtlOk st' hid loc L :=
  ⟨fun c hc => by rw [ho, h.heads c hc, pto_congr hreg],
   fun fl hfl => by obtain ⟨m, h1, h2⟩ := h.slbm fl hfl; exact ⟨m, by rw [ho]; exact h1, h2⟩,
   by obtain ⟨m, h1, h2⟩ := h.flbm; exact ⟨m, by rw [ho]; exact h1, h2⟩⟩

theorem St.Disjoint.congr {st st' : St} (h : st.Disjoint) (hreg : st'.regions = st.regions) :
    st'.Disjoint := by
  intro r r' R R' h1 h2; rw [hreg] at h1 h2; exact h r r' R R' h1 h2

/-- Listed blocks keep clear of an unlisted block's bytes. -/
theorem Shape.listed_clear {s : State} (hs : Shape s) {x : Block} (hx : x ∈ s.allBlocks)
    (hxl : ∀ c, x.addr ∉ s.getList c) {c z : Nat} (hz : z ∈ s.getList c) :
    z + 32 ≤ x.addr ∨ x.stop ≤ z := by
  obtain ⟨w, hw, hwa, _, _⟩ := hs.listed c z hz
  subst hwa
  have hne : w.addr ≠ x.addr := fun e => hxl c (e ▸ hz)
  have hd := SpansDisjoint.disj hs.spans hw hx hne
  rw [span_disjoint_iff] at hd
  have := (hs.facts hw).min
  simp only [Block.stop, Model.hdr] at hd ⊢
  omega

set_option maxHeartbeats 2000000 in
/-- `tlsf_trim_trailing` then `tlsf_mark_used` when the rest can hold a
block: the first `sz` bytes become the used block, the rest a free block on
its list. -/
theorem trail_split {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hxl : ∀ c, x.addr ∉ s.getList c) {sz : Nat} (hsz : 16 ≤ sz)
    (hsz8 : sz % 8 = 0) (hsp : sz + 16 + 16 ≤ x.size) :
    ∃ st₁ st₂, callStmt P X (n + 4) "tlsf_trim_trailing" [.obj hid, pt st loc x.addr, .int .w64 sz] st =
      .ok (.unit, st₁) ∧ callStmt P X (n + 4) "tlsf_mark_used" [pt st loc x.addr] st₁ = .ok (.unit, st₂) ∧
      st₂.regions = st.regions ∧
      Rep st₂ hid loc (({ s with regions := rp ++ { R with blocks := bp ++ (⟨x.addr, sz, false⟩ : Block) ::
        (⟨x.addr + 16 + sz, x.size - sz - 16, true⟩ : Block) :: bq } :: rq } : State).push
          ⟨x.addr + 16 + sz, x.size - sz - 16, true⟩) ∧
      (∀ a, UsedPayload s a → st₂.word a = st.word a) ∧ ObjFrame hid st st₂ := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hxmem : x ∈ R.blocks := by simp [hblk]
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
  have hxF := hs.facts hxall
  have hwx := hr.words' hs hRmem hxmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hx8, _⟩ := hH
  simp only [lastOr, Option.or_none] at hx8
  have hx4 : x.size % 4 = 0 := by have := hxF.size8; omega
  have hxlt : x.size < 2 ^ 20 * 2 ^ 10 := by have := hxF.small; omega
  have hfx := flags_lt x (prevFreeOf bp.getLast?)
  have := hwx.w8; have := hwx.l8; have := hwx.base
  have hxs8 : x.size % 8 = 0 := hxF.size8
  have hxa8 : x.addr % 8 = 0 := hxF.addr8
  -- the words of the new block
  have hin : ∀ k, k % 8 = 0 → k ≤ x.size - sz + 8 →
      PtOk st loc (x.addr + (16 + sz) + k) ∧ loc (x.addr + (16 + sz) + k) = loc x.addr ∧
      st.baseOf (loc x.addr) ≤ x.addr + (16 + sz) + k := fun k hk1 hk2 =>
    hr.inner_ok hs hRmem hxmem (by omega) (by simp [Block.stop, Model.hdr]; omega) (by omega)
  obtain ⟨hT0, hTl, hTb⟩ := hin 0 rfl (by omega)
  obtain ⟨hT8, hT8l, _⟩ := hin 8 rfl (by omega)
  obtain ⟨hT16, hT16l, _⟩ := hin 16 rfl (by omega)
  obtain ⟨hT24, hT24l, _⟩ := hin 24 rfl (by omega)
  simp only [Nat.add_zero] at hT0 hTl hTb
  have hT8l' : loc (x.addr + (16 + sz) + 8) = loc (x.addr + (16 + sz)) := hT8l.trans hTl.symm
  have hTb' : st.baseOf (loc (x.addr + (16 + sz))) ≤ x.addr + (16 + sz) := by rw [hTl]; exact hTb
  have hTw : WordsOk st loc (x.addr + (16 + sz)) :=
    ⟨hTb', hT0, hT8, hT16, hT24, hT8l', hT16l.trans hTl.symm, hT24l.trans hTl.symm⟩
  have hTh : HdrOk st loc (x.addr + (16 + sz)) := hTw.hdr
  obtain ⟨hs0, hs8, hls, hls8, hbs⟩ := hr.stop_ok hs hRmem hxmem
  simp only [Block.stop, Model.hdr] at hs0 hs8 hls hls8 hbs
  have hlsT : loc (x.addr + 16 + x.size) = loc (x.addr + (16 + sz)) := hls.trans hTl.symm
  have hbsT : st.baseOf (loc (x.addr + (16 + sz))) ≤ x.addr + 16 + x.size := by rw [hTl]; exact hbs
  -- the state before the insert
  generalize hstt : ((((st.write (x.addr + (16 + sz) + 8) (Val.int W.w64 (x.size - (sz + 16) + 1))).write
      (x.addr + (16 + sz) + 0) (pt st loc x.addr)).write (x.addr + 8)
      (Val.int W.w64 (sz + flags x (prevFreeOf bp.getLast?)))).write
      (x.addr + (16 + sz) + (16 + (x.size - (sz + 16))) + 0) (pt st loc (x.addr + (16 + sz)))) = stt
  have hregt : stt.regions = st.regions := by rw [← hstt]; rfl
  have hobjt : ∀ f i, stt.obj hid f i = st.obj hid f i := by intro f i; rw [← hstt]; rfl
  have hwt : ∀ a, a ≠ x.addr + 8 → a ≠ x.addr + (16 + sz) → a ≠ x.addr + (16 + sz) + 8 →
      a ≠ x.addr + 16 + x.size → stt.word a = st.word a := by
    intro a h1 h2 h3 h4; rw [← hstt]; simp only [St.write_word]
    rw [if_neg (by omega), if_neg h1, if_neg (by omega), if_neg h3]
  have hc : insertClass (x.size - (sz + 16)) < classes := insertClass_lt_classes (by omega)
  have hclear := fun {c z : Nat} (hz : z ∈ s.getList c) => hs.listed_clear hxall hxl hz
  simp only [Block.stop, Model.hdr] at hclear
  obtain ⟨st₄, hins, hreg₄, hw₄, ho₄, hlok₄, hctl₄⟩ :=
    insert_spec (X := X) (n := n) (st := stt) (hid := hid) (loc := loc) (L := s.getList)
      (b := x.addr + (16 + sz)) (s := x.size - (sz + 16)) (f := 1)
      (by rw [← hstt]; simp only [St.write_word]; rw [if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]; simp)
      (by omega) (by omega) (by omega)
      (fun h => by have := hclear h; omega) (hs.nodup _)
      (fun z hz => by have := hclear hz; omega)
      (fun a ha b hb hab => hs.list_spaced ha hb hab) (St.Disjoint.congr hr.disj hregt)
      (hr.ctl.congr hregt hobjt)
      (LOk.frame hregt (hr.lst _ hc) (fun z hz => by
        have := hclear hz
        exact ⟨hwt _ (by omega) (by omega) (by omega) (by omega),
          hwt _ (by omega) (by omega) (by omega) (by omega)⟩))
      (fun z hz => (hr.list_words hs z hz).congr hregt) (hTw.congr hregt)
  rw [pt_congr hregt] at hins
  -- the header words after the insert
  have hfar : ∀ a, x.addr ≤ a → (a ≤ x.addr + 16 + x.size + 8) → a ≠ x.addr + (16 + sz) + 16 →
      a ≠ x.addr + (16 + sz) + 24 → st₄.word a = stt.word a := by
    intro a ha0 ha h1 h2
    apply hw₄ _ h1 h2
    intro z hz
    have hzm : z ∈ s.getList (insertClass (x.size - (sz + 16))) := List.mem_of_mem_head? hz
    have := hclear hzm
    omega
  have hx8₄ : st₄.word (x.addr + 8) = .int .w64 (sz + flags x (prevFreeOf bp.getLast?)) := by
    rw [hfar _ (by omega) (by omega) (by omega) (by omega), ← hstt]; simp only [St.write_word]
    rw [if_neg (by omega)]; simp
  have hT8₄ : st₄.word (x.addr + (16 + sz) + 8) = .int .w64 (x.size - (sz + 16) + 1) := by
    rw [hfar _ (by omega) (by omega) (by omega) (by omega), ← hstt]; simp only [St.write_word]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have hTh₄ := HdrOk_move hTh (hreg₄.trans hregt) rfl
  have hx8h := HdrOk_move hwx.hdr (hreg₄.trans hregt) rfl
  have hfx2 : flags x (prevFreeOf bp.getLast?) % 4 = flags x (prevFreeOf bp.getLast?) := Nat.mod_eq_of_lt hfx
  have hreg4 : st₄.regions = st.regions := hreg₄.trans hregt
  rw [← hstt] at hins
  apply Exists.intro st₄
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply callStmt_ok_void find_trim_trailing rfl _ rfl
    all_goals (try simp only [fTrimTrailing])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · apply callStmt_ok_void find_mark_used rfl _ rfl
    all_goals (try simp only [fMarkUsed])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · simp [hreg4]
  · -- the words without the insert: a split with the first piece used
    have hfl : flags x (prevFreeOf bp.getLast?) &&& 3 - 1 =
        flags ⟨x.addr, sz, false⟩ (prevFreeOf bp.getLast?) := by
      unfold flags; rw [hxf]; cases prevFreeOf bp.getLast? <;> simp
    have hv5 : x.size - (sz + 16) + (1 &&& 3 - 2) =
        x.size - sz - 16 + flags ⟨x.addr + 16 + sz, x.size - sz - 16, true⟩ false := by
      simp only [flags]; simp; omega
    have hT : x.addr + (16 + sz) = x.addr + 16 + sz := by omega
    rw [hfl, hv5, hT]
    rw [hT] at hTw hins hT8₄ hfar
    rw [show x.size - (sz + 16) = x.size - sz - 16 by omega] at hlok₄ hctl₄ hw₄
    rw [hT] at hlok₄ hctl₄ hw₄
    generalize hsts : (stt.write (x.addr + 16 + sz + 8) (Val.int W.w64 (x.size - sz - 16 +
        flags ⟨x.addr + 16 + sz, x.size - sz - 16, true⟩ false))).write (x.addr + 8)
        (Val.int W.w64 (sz + flags ⟨x.addr, sz, false⟩ (prevFreeOf bp.getLast?))) = sts
    have hregs : sts.regions = st.regions := by rw [← hsts]; simp [hregt]
    have hrs := hr.split (st' := sts) hs hreg hblk hbig hxf hxl hsz hsp false hregs
      (by intro f i; rw [← hsts]; exact hobjt f i)
      (by
        intro a h1 h2 h3 h4
        simp only [Block.stop, Model.hdr] at h4
        rw [← hsts, ← hstt]; wsimp)
      (by rw [← hsts]; wsimp)
      (by rw [← hsts, ← hstt]; wsimp; first | done | rw [hT])
      (by rw [← hsts]; wsimp)
      (by rw [← hsts, ← hstt]; wsimp; first | done | rw [hT])
    have hss := hs.split hreg hblk hxl hsz hsz8 hsp false
    have hc' : insertClass (x.size - sz - 16) < classes := by
      rw [show x.size - sz - 16 = x.size - (sz + 16) by omega]; exact hc
    refine hrs.after_link hss (b := ⟨x.addr + 16 + sz, x.size - sz - 16, true⟩)
      (List.mem_flatMap.2 ⟨{ R with blocks := bp ++ (⟨x.addr, sz, false⟩ : Block) ::
        (⟨x.addr + 16 + sz, x.size - sz - 16, true⟩ : Block) :: bq }, by simp, by simp⟩)
      (fun c h => by have := hclear h; simp only at this; omega) hc' (by simp [hreg4, hregs]) ?_ ?_ ?_
    · intro a h1 h2 h3
      rw [← hsts]; simp only [St.write_word]
      by_cases e1 : a = x.addr + 8
      · rw [if_pos e1, if_pos e1]
      by_cases e2 : a = x.addr + 16 + sz + 8
      · rw [if_neg e1, if_neg e1, if_pos e2, if_pos e2]
      rw [if_neg e1, if_neg e1, if_neg e2, if_neg e2]
      exact hw₄ a h1 h2 h3
    · refine LOk.frame (by simp) hlok₄ (fun z hz => ?_)
      rcases List.mem_cons.1 hz with rfl | hz
      · constructor <;> wsimp
      · have := hclear hz
        constructor <;> wsimp
    · exact hctl₄.congr (by simp) (fun f i => rfl)
  · intro a ha
    have hc := hs.used_clear ha hxall hxf
    have hn := fun {c z} (hz : z ∈ s.getList c) => hs.used_notLink ha hz
    simp only [Block.stop, Model.hdr] at hc
    simp only [St.write_word]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [hw₄ a (by omega) (by omega) (fun z hz => (hn (List.mem_of_mem_head? hz)).2), ← hstt]
    wsimp
  · intro id f i h
    show (st₄.obj id f i) = _
    rw [ho₄ id f i h, show stt.obj = st.obj by rw [← hstt]; rfl]

theorem flags_and_prev (y : Block) : flags y true &&& (3 - 2) = flags y false := by
  unfold flags; cases y.free <;> rfl

theorem flags_and_used {b : Block} (hb : b.free = true) (pf : Bool) :
    flags b pf &&& (3 - 1) = flags { b with free := false } pf := by
  unfold flags; rw [hb]; cases pf <;> simp

/-- `tlsf_mark_used` on a free block: the words `Rep.flip` describes. -/
theorem mark_used_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {b : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ b :: bq) (hbig : R.big = true)
    (hbf : b.free = true) :
    callStmt P X (n + 4) "tlsf_mark_used" [pt st loc b.addr] st = .ok (.unit,
      (st.write (b.stop + 8) (.int .w64 (nextWord bq false))).write (b.addr + 8)
        (.int .w64 (b.size + flags { b with free := false } (prevFreeOf bp.getLast?)))) := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hbmem : b ∈ R.blocks := by simp [hblk]
  have hball : b ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hbmem⟩
  have hbF := hs.facts hball
  have hwb := hr.words' hs hRmem hbmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hb8, hrest⟩ := hH
  simp only [lastOr, Option.or_none] at hb8
  have hb4 : b.size % 4 = 0 := by have := hbF.size8; omega
  have hblt : b.size < 2 ^ 20 * 2 ^ 10 := by have := hbF.small; omega
  have hfb := flags_lt b (prevFreeOf bp.getLast?)
  have := hwb.w8; have := hwb.l8; have := hwb.base
  obtain ⟨hs0, hs8, hls, hls8, hbs⟩ := hr.stop_ok hs hRmem hbmem
  simp only [Block.stop, Model.hdr] at hs0 hs8 hls hls8 hbs
  have hTh : HdrOk st loc (b.addr + 16 + b.size) :=
    ⟨by rw [hls]; exact hbs, hs8, hls8.trans hls.symm⟩
  obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
  rw [hblk, chain_append] at hch
  obtain ⟨_, _, hch2⟩ := hch
  have hstop := hch2.2
  simp only [Block.stop, Model.hdr] at hstop
  obtain ⟨S, F, hN, hS4, hF4, hSlt, hNW⟩ : ∃ S F, st.word (b.addr + 16 + b.size + 8) = .int .w64 (S + F) ∧
      S % 4 = 0 ∧ F < 4 ∧ S < 2 ^ 64 ∧ S + (F &&& (3 - 2)) = nextWord bq false := by
    cases bq with
    | nil =>
      simp only [Chain] at hstop
      rw [hblk] at hS
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, SOk, Option.map_some,
        prevFreeOf_some, hbf] at hS
      refine ⟨0, 2, ?_, rfl, by omega, by omega, rfl⟩
      rw [hstop, hS.2]; rfl
    | cons y qs =>
      simp only [Chain] at hstop
      obtain ⟨hya, _⟩ := hstop
      obtain ⟨_, hy8, _⟩ := hrest
      simp only [prevFreeOf_some, hbf] at hy8
      have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, by simp [hblk]⟩
      have hyF := hs.facts hyall
      refine ⟨y.size, flags y true, by rw [← hya]; exact hy8, by have := hyF.size8; omega,
        flags_lt _ _, by have := hyF.small; omega, by simp only [nextWord]; rw [flags_and_prev]⟩
  have hl88 : loc (b.addr + 16 + b.size + 8) = loc (b.addr + 16 + b.size) := hls8.trans hls.symm
  rw [show b.stop + 8 = b.addr + (16 + b.size) + 8 by simp [Block.stop, Model.hdr]; omega, ← hNW,
    ← flags_and_used hbf]
  apply callStmt_ok_void find_mark_used rfl _ rfl
  all_goals (try simp only [fMarkUsed])
  all_goals cunfold
  all_goals (try simp only [seqs, when])
  crun
  all_goals try cside

/-- `tlsf_trim_trailing` then `tlsf_mark_used` compute `carveTrail`. -/
theorem trail_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hxl : ∀ c, x.addr ∉ s.getList c) {sz : Nat} (hsz : 16 ≤ sz)
    (hsz8 : sz % 8 = 0) (hsle : sz ≤ x.size) :
    ∃ st₁ st₂, callStmt P X (n + 4) "tlsf_trim_trailing" [.obj hid, pt st loc x.addr, .int .w64 sz] st =
      .ok (.unit, st₁) ∧ callStmt P X (n + 4) "tlsf_mark_used" [pt st loc x.addr] st₁ = .ok (.unit, st₂) ∧
      st₂.regions = st.regions ∧
      Rep st₂ hid loc { (carveTrail s x sz).1 with regions :=
        rp ++ { R with blocks := bp ++ (carveTrail s x sz).2.1 ++ bq } :: rq } ∧
      (carveTrail s x sz).2.2.addr = x.addr ∧
      (∀ a, UsedPayload s a → st₂.word a = st.word a) ∧ ObjFrame hid st st₂ := by
  by_cases hsp : sz + 16 + 16 ≤ x.size
  · obtain ⟨st₁, st₂, h1, h2, h3, h4, h5, h6⟩ := trail_split (X := X) (n := n) hr hs hreg hblk hbig hxf hxl
      hsz hsz8 hsp
    refine ⟨st₁, st₂, h1, h2, h3, ?_, ?_, h5, h6⟩
    · simp only [carveTrail, Model.hdr, blockMin, show sz + 16 + 16 ≤ x.size from hsp, if_true]
      refine h4.state_congr ?_ ?_
      · simp [State.push, State.setList]
      · simp [State.push, State.setList, State.getList]
    · simp only [carveTrail, Model.hdr, blockMin, show sz + 16 + 16 ≤ x.size from hsp, if_true]
  · -- too small to split: the trim does nothing
    have hRmem : R ∈ s.regions := by simp [hreg]
    have hxmem : x ∈ R.blocks := by simp [hblk]
    have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
    have hxF := hs.facts hxall
    have hwx := hr.words' hs hRmem hxmem
    obtain ⟨hH, _⟩ := hr.hdr R hRmem hbig
    rw [hblk, HOk_append] at hH
    obtain ⟨_, _, hx8, _⟩ := hH
    simp only [lastOr, Option.or_none] at hx8
    have hx4 : x.size % 4 = 0 := by have := hxF.size8; omega
    have hxlt : x.size < 2 ^ 20 * 2 ^ 10 := by have := hxF.small; omega
    have hfx := flags_lt x (prevFreeOf bp.getLast?)
    have hxh := hwx.hdr
    have hmu := mark_used_spec (X := X) (n := n) hr hs hreg hblk hbig hxf
    have hxall' := hxall
    refine ⟨st, _, ?_, hmu, by simp, ?_, ?_, ?_, ObjFrame.of_eq rfl⟩
    rotate_left 3
    · intro a ha
      have hc := hs.used_clear ha hxall' hxf
      simp only [Block.stop, Model.hdr] at hc
      wsimp
    · apply callStmt_ok_void find_trim_trailing rfl _ rfl
      all_goals (try simp only [fTrimTrailing])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    · simp only [carveTrail, Model.hdr, blockMin, show ¬(sz + 16 + 16 ≤ x.size) from hsp, if_false]
      have := hr.flip hs hreg hblk hbig hxl false
      simpa using this
    · simp only [carveTrail, Model.hdr, blockMin, show ¬(sz + 16 + 16 ≤ x.size) from hsp, if_false]

set_option maxHeartbeats 2000000 in
/-- `tlsf_trim_leading`: the first `g - 16` bytes stay a free block, pushed
on its list; the rest is returned. -/
theorem lead_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hxl : ∀ c, x.addr ∉ s.getList c) {g : Nat} (hg32 : 32 ≤ g)
    (hg8 : g % 8 = 0) (hgs : g + 16 ≤ x.size) :
    ∃ st', callStmt P X (n + 4) "tlsf_trim_leading" [.obj hid, pt st loc x.addr, .int .w64 g] st =
      .ok (pt st loc (x.addr + g), st') ∧ st'.regions = st.regions ∧
      Rep st' hid loc (({ s with regions := rp ++ { R with blocks := bp ++
        (⟨x.addr, g - 16, true⟩ : Block) :: (⟨x.addr + g, x.size - g, true⟩ : Block) :: bq } :: rq } :
          State).push ⟨x.addr, g - 16, true⟩) ∧
      Shape (({ s with regions := rp ++ { R with blocks := bp ++
        (⟨x.addr, g - 16, true⟩ : Block) :: (⟨x.addr + g, x.size - g, true⟩ : Block) :: bq } :: rq } :
          State).push ⟨x.addr, g - 16, true⟩) ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hxmem : x ∈ R.blocks := by simp [hblk]
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
  have hxF := hs.facts hxall
  have hwx := hr.words' hs hRmem hxmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hx8, _⟩ := hH
  simp only [lastOr, Option.or_none] at hx8
  have hx4 : x.size % 4 = 0 := by have := hxF.size8; omega
  have hxlt : x.size < 2 ^ 20 * 2 ^ 10 := by have := hxF.small; omega
  have hfx := flags_lt x (prevFreeOf bp.getLast?)
  have := hwx.w8; have := hwx.l8; have := hwx.base
  have hxh := hwx.hdr
  have hxs8 : x.size % 8 = 0 := hxF.size8
  have hxa8 : x.addr % 8 = 0 := hxF.addr8
  have hin : ∀ k, k % 8 = 0 → k ≤ x.size + 8 →
      PtOk st loc (x.addr + k) ∧ loc (x.addr + k) = loc x.addr ∧ st.baseOf (loc x.addr) ≤ x.addr + k :=
    fun k hk1 hk2 =>
      hr.inner_ok hs hRmem hxmem (by omega) (by simp [Block.stop, Model.hdr]; omega) (by omega)
  obtain ⟨hT0, hTl, hTb⟩ := hin g hg8 (by omega)
  obtain ⟨hT8, hT8l, _⟩ := hin (g + 8) (by omega) (by omega)
  obtain ⟨hT16, hT16l, _⟩ := hin (g + 16) (by omega) (by omega)
  obtain ⟨hT24, hT24l, _⟩ := hin (g + 24) (by omega) (by omega)
  rw [← Nat.add_assoc] at hT8 hT8l hT16 hT16l hT24 hT24l
  have hT8l' : loc (x.addr + g + 8) = loc (x.addr + g) := hT8l.trans hTl.symm
  have hTb' : st.baseOf (loc (x.addr + g)) ≤ x.addr + g := by rw [hTl]; exact hTb
  have hTw : WordsOk st loc (x.addr + g) :=
    ⟨hTb', hT0, hT8, hT16, hT24, hT8l', hT16l.trans hTl.symm, hT24l.trans hTl.symm⟩
  have hTh : HdrOk st loc (x.addr + g) := hTw.hdr
  obtain ⟨hs0, hs8, hls, hls8, hbs⟩ := hr.stop_ok hs hRmem hxmem
  simp only [Block.stop, Model.hdr] at hs0 hs8 hls hls8 hbs
  have hlsT : loc (x.addr + 16 + x.size) = loc (x.addr + g) := hls.trans hTl.symm
  have hbsT : st.baseOf (loc (x.addr + g)) ≤ x.addr + 16 + x.size := by rw [hTl]; exact hbs
  -- the state before the insert
  generalize hstt : ((((st.write (x.addr + g + 8) (Val.int W.w64 (x.size - g + (1 ||| 2)))).write
      (x.addr + g + 0) (pt st loc x.addr)).write (x.addr + 8)
      (Val.int W.w64 (g - 16 + flags x (prevFreeOf bp.getLast?)))).write
      (x.addr + g + (16 + (x.size - g)) + 0) (pt st loc (x.addr + g))) = stt
  have hregt : stt.regions = st.regions := by rw [← hstt]; rfl
  have hobjt : ∀ f i, stt.obj hid f i = st.obj hid f i := by intro f i; rw [← hstt]; rfl
  have hclear := fun {c z : Nat} (hz : z ∈ s.getList c) => hs.listed_clear hxall hxl hz
  simp only [Block.stop, Model.hdr] at hclear
  have e1 : x.addr + 16 + (g - 16) = x.addr + g := by omega
  have e2 : x.size - (g - 16) - 16 = x.size - g := by omega
  have hfl : flags ⟨x.addr, g - 16, true⟩ (prevFreeOf bp.getLast?) = flags x (prevFreeOf bp.getLast?) := by
    simp [flags, hxf]
  have hrs := hr.split (st' := stt) hs hreg hblk hbig hxf hxl (s1 := g - 16) (by omega) (by omega) true
    hregt hobjt
    (by
      intro a h1 h2 h3 h4
      simp only [Block.stop, Model.hdr] at h4
      rw [← hstt]; wsimp)
    (by rw [← hstt, hfl]; wsimp)
    (by rw [← hstt]; wsimp)
    (by rw [← hstt]; wsimp; simp [flags]; omega)
    (by rw [← hstt]; wsimp; rw [e1])
  have hss := hs.split hreg hblk hxl (s1 := g - 16) (by omega) (by omega) (by omega) true
  rw [e1, e2] at hrs hss
  have hc : insertClass (g - 16) < classes := insertClass_lt_classes (by omega)
  obtain ⟨st₄, hins, hreg₄, hw₄, ho₄, hlok₄, hctl₄⟩ :=
    insert_spec (X := X) (n := n) (st := stt) (hid := hid) (loc := loc) (L := s.getList)
      (b := x.addr) (s := g - 16) (f := flags x (prevFreeOf bp.getLast?))
      (by rw [← hstt]; wsimp) (by omega) hfx (by omega)
      (hxl _) (hs.nodup _)
      (fun z hz => by have := hclear hz; omega)
      (fun a ha b hb hab => hs.list_spaced ha hb hab) (St.Disjoint.congr hr.disj hregt)
      (hr.ctl.congr hregt hobjt)
      (LOk.frame hregt (hr.lst _ hc) (fun z hz => by
        have := hclear hz
        constructor <;> (rw [← hstt]; wsimp)))
      (fun z hz => (hr.list_words hs z hz).congr hregt) (hwx.congr hregt)
  rw [pt_congr hregt, ← hstt] at hins
  have hr₄ := hrs.after_link hss (b := ⟨x.addr, g - 16, true⟩)
    (List.mem_flatMap.2 ⟨{ R with blocks := bp ++ (⟨x.addr, g - 16, true⟩ : Block) ::
      (⟨x.addr + g, x.size - g, true⟩ : Block) :: bq }, by simp, by simp⟩)
    (fun c h => hxl c h) hc hreg₄ hw₄ hlok₄ hctl₄
  refine ⟨st₄, ?_, hreg₄.trans hregt, hr₄, hss.push (List.mem_flatMap.2 ⟨{ R with blocks :=
      bp ++ (⟨x.addr, g - 16, true⟩ : Block) :: (⟨x.addr + g, x.size - g, true⟩ : Block) :: bq },
      by simp, by simp⟩) rfl (fun c h => hxl c h) hc, ?_, ?_⟩
  rotate_left
  · intro a ha
    have hcl := hs.used_clear ha hxall hxf
    have hn := fun {c z} (hz : z ∈ s.getList c) => hs.used_notLink ha hz
    simp only [Block.stop, Model.hdr] at hcl
    rw [hw₄ a (by omega) (by omega) (fun z hz => (hn (List.mem_of_mem_head? hz)).2), ← hstt]
    wsimp
  · intro id f i h
    rw [ho₄ id f i h, show stt.obj = st.obj by rw [← hstt]; rfl]
  apply callStmt_ok_res find_trim_leading rfl _ rfl
  all_goals (try simp only [fTrimLeading])
  all_goals cunfold
  all_goals (try simp only [seqs, when])
  crun
  all_goals try cside

theorem carveTrail_snd (s s' : State) (r : Block) (sz : Nat) :
    (carveTrail s r sz).2 = (carveTrail s' r sz).2 := by
  unfold carveTrail; split <;> rfl

theorem carveTrail_lists {s s' : State} (h : s.lists = s'.lists) (r : Block) (sz : Nat) :
    (carveTrail s r sz).1.lists = (carveTrail s' r sz).1.lists := by
  unfold carveTrail; split
  · exact push_lists h _
  · exact h

theorem carveLead_snd (s s' : State) (b : Block) (al : Nat) :
    (carveLead s b al).2 = (carveLead s' b al).2 := by
  unfold carveLead; split <;> rfl

theorem carveLead_lists {s s' : State} (h : s.lists = s'.lists) (b : Block) (al : Nat) :
    (carveLead s b al).1.lists = (carveLead s' b al).1.lists := by
  unfold carveLead; split
  · exact h
  · exact push_lists h _

/-- Unlinking the head of its list is popping the list. -/
theorem unlink_head {s : State} {w : Block} {c : Nat} {rest : List Nat} (hsize : c < s.lists.size)
    (hc : insertClass w.size = c) (hl : s.getList c = w.addr :: rest) :
    (s.unlink w).lists = (s.setList c rest).lists := by
  simp only [State.unlink, hc, hl, List.erase_cons_head]

/-- The gap as the C computes it, with masks. -/
theorem gap_c {addr al : Nat} (hal : pow2 al = true) :
    mask W.w64 (32 + ((al + 18446744073709551616 - (mask W.w64 ((addr + 16 &&& al - 1) + 32) &&& al - 1)) %
      18446744073709551616 &&& al - 1)) = gap addr al := by
  obtain ⟨k, hk, e⟩ := pow2_spec hal
  subst e
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk30 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [mask, W.bits, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : (addr + 16) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [Nat.mod_eq_of_lt (show (addr + 16) % 2 ^ k + 32 < 2 ^ 64 by omega)]
  have h2 : ((addr + 16) % 2 ^ k + 32) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [show (2 ^ k + 18446744073709551616 - ((addr + 16) % 2 ^ k + 32) % 2 ^ k) % 18446744073709551616 =
    2 ^ k - ((addr + 16) % 2 ^ k + 32) % 2 ^ k by omega]
  have h3 : (2 ^ k - ((addr + 16) % 2 ^ k + 32) % 2 ^ k) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [Nat.mod_eq_of_lt (show 32 + (2 ^ k - ((addr + 16) % 2 ^ k + 32) % 2 ^ k) % 2 ^ k < 2 ^ 64 by omega)]
  simp only [gap, hdr]
  rw [Nat.mod_add_mod]

theorem find_fit : P.find "tlsf_fit" = some fFit := by rfl

theorem need_lt {nn al : Nat} (hn : nn ≠ 0) (hle : nn + al ≤ 2 ^ 30) : need nn al < 2 ^ 31 := by
  have := (adjust_ge nn).2.2 (by omega)
  unfold need; split <;> omega

set_option maxHeartbeats 4000000 in
/-- One attempt over the current regions: `tlsf_fit` computes `allocate`
(for a request the C has already checked). -/
theorem fit_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) {nn al : Nat} (hn0 : nn ≠ 0) (hal : pow2 al = true)
    (hle : nn + al ≤ 2 ^ 30) :
    ∃ v st', callStmt P X (n + 5) "tlsf_fit"
        [.obj hid, .int .w64 (adjust nn), .int .w64 (need nn al), .int .w64 al] st = .ok (v, st') ∧
      (∀ p s', allocate s nn al = some (p, s') →
        v = pt st loc p ∧ st'.regions = st.regions ∧ Rep st' hid loc s') ∧
      (allocate s nn al = none → v = .null ∧ st' = st) ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  have hneed := need_lt hn0 hle
  have hadj := adjust_ge nn
  have hrej : ¬(nn = 0 ∨ !pow2 al ∨ 2 ^ 30 < nn + al) := by simp [hn0, hal]; omega
  by_cases hci : searchClass (need nn al) < 768
  · have hsearch := search_spec (X := X) (n := n + 1) hr.ctl (ci := searchClass (need nn al))
      (by simp only [classes]; exact hci)
    have hfc : findClass s.getList (searchClass (need nn al)) = s.search (searchClass (need nn al)) := rfl
    rw [hfc] at hsearch
    cases hsr : s.search (searchClass (need nn al)) with
    | none =>
      rw [hsr, Option.getD_none] at hsearch
      have hnone : allocate s nn al = none := by
        unfold allocate; rw [if_neg hrej]; simp only [classes]; rw [if_neg (by omega)]
        simp only [hsr]
      refine ⟨.null, st, ?_, ?_, ?_, fun _ _ => rfl, ObjFrame.refl⟩
      rotate_left
      · intro p s' h; rw [hnone] at h; cases h
      · intro _; exact ⟨rfl, rfl⟩
      apply callStmt_ok_res find_fit rfl _ rfl
      all_goals (try simp only [fFit])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    | some c =>
      rw [hsr, Option.getD_some] at hsearch
      have hsearch' : callStmt P X (n + 4) "tlsf_search" [.obj hid, .int .w32 (searchClass (need nn al))] st =
          .ok (.int .w32 c, st) := hsearch
      clear hsearch
      obtain ⟨hcge, hclt, hcne⟩ := search_some hsr
      have hc768 : c < 768 := hclt
      cases hl : s.getList c with
      | nil => exact absurd hl hcne
      | cons a rest =>
      have ha : a ∈ s.getList c := by rw [hl]; simp
      obtain ⟨w, hw, hwa, hwf, hwc⟩ := (hs.lists c a).1 ha
      subst hwa
      obtain ⟨R, hRmem, hwR⟩ := List.mem_flatMap.1 hw
      obtain ⟨rp, rq, hreg⟩ := List.append_of_mem hRmem
      obtain ⟨bp, bq, hblk⟩ := List.append_of_mem hwR
      have hbig : R.big = true := by
        cases h : R.big
        · have := (hs.ok R hRmem).small h; rw [this] at hwR; simp at hwR
        · rfl
      have hshape := hs.shape
      have hwF := hshape.facts hw
      have hneedw : need nn al ≤ w.size := by
        have h1 := le_classLow_searchClass (need_mod4 (n := nn) hal)
        have h2 := classLow_le_of_le_insertClass
          (show searchClass (need nn al) ≤ insertClass w.size by omega)
        omega
      have hsize : c < s.lists.size := by rw [hs.size]; exact hclt
      have hnd := hs.nodup c
      have hc' : insertClass w.size < classes := hwc ▸ hclt
      -- pop the head
      have hL : s.getList (insertClass w.size) = [] ++ w.addr :: rest := by rw [hwc, hl]; rfl
      obtain ⟨st₁, hunl, hreg₁, hw₁, ho₁, hlok₁, hctl₁⟩ :=
        unlink_spec (X := X) (n := n + 2) (L := s.getList) (c := c) (b := w.addr) (pre := [])
          (post := rest) hclt hl hnd (fun a ha b hb hab => hshape.list_spaced ha hb hab) hr.disj hr.ctl
          (hr.lst _ hclt) (hr.list_words hshape)
      rw [← hwc] at hctl₁
      have hr₁ := hr.after_unlink hshape hc' hL hreg₁ hw₁ hlok₁ hctl₁
      have hs₁ := hshape.unlink w hc'
      have hsz1 : insertClass w.size < s.lists.size := by rw [hs.size]; exact hc'
      have hwl₁ : ∀ c', w.addr ∉ (s.unlink w).getList c' := by
        intro c' hc
        rw [State.getList_unlink _ _ _ hsz1] at hc
        split at hc
        · rename_i e; subst e
          rw [hwc] at hc
          exact ((List.Nodup.mem_erase_iff hnd).1 hc).1 rfl
        · rename_i e; exact e ((hshape.addr_one_list (by rw [hwc]; exact ha) hc))
      have hhead : st.obj hid .heads c = pt st loc w.addr := by rw [hr.ctl.heads c hclt, hl]; rfl
      have hwx := hr.words' hshape hRmem hwR
      have := hwx.w16; have := hwx.l16; have := hwx.base
      have hpow := pow2_pos hal
      have hc768' : c ≠ 768 := by omega
      -- the model's step, as a function of the carve
      have hmod : allocate s nn al = some ((carve (s.setList c rest) w (adjust nn) al).2.2.addr + hdr,
          { (carve (s.setList c rest) w (adjust nn) al).1 with
            regions := rp ++ { R with blocks := bp ++ (carve (s.setList c rest) w (adjust nn) al).2.1 ++ bq } :: rq,
            live := (carve (s.setList c rest) w (adjust nn) al).2.2.payload :: s.live }) := by
        unfold allocate
        rw [if_neg hrej]
        simp only [classes]
        rw [if_neg (by omega)]
        simp only [hsr, hl]
        rw [modifyAt_eq (s := s.setList c rest) (by simpa [State.allBlocks, State.setList] using hs.spans)
          (by simpa [State.setList] using hreg) hblk]
        simp [hwf]
      have hl1 : (s.unlink w).lists = (s.setList c rest).lists := unlink_head hsize hwc hl
      by_cases h8 : al ≤ 8
      · have hsz : adjust nn ≤ w.size := by simpa [need, h8] using hneedw
        obtain ⟨st₂, st₃, htt, hmu, hreg₃, hr₃, hua, hfr₃, hof₃⟩ := trail_spec (X := X) (n := n) hr₁ hs₁ hreg hblk
          hbig hwf hwl₁ (sz := adjust nn) hadj.1 (adjust_mod nn) hsz
        rw [pt_congr hreg₁] at htt hmu
        have hreg3 : st₃.regions = st.regions := hreg₃.trans hreg₁
        refine ⟨pt st loc (w.addr + 16), st₃, ?_, ?_, ?_, ?_, ?_⟩
        · apply callStmt_ok_res find_fit rfl _ rfl
          all_goals (try simp only [fFit])
          all_goals cunfold
          all_goals (try simp only [seqs, when])
          crun
          all_goals try cside
        · intro p s' h
          rw [hmod] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have hcv : carve (s.setList c rest) w (adjust nn) al =
              ((carveTrail (s.setList c rest) w (adjust nn)).1, (carveTrail (s.setList c rest) w (adjust nn)).2.1,
                (carveTrail (s.setList c rest) w (adjust nn)).2.2) := by
            simp [carve, carveLead, h8]
          rw [hcv]
          have hsnd := carveTrail_snd (s.unlink w) (s.setList c rest) w (adjust nn)
          refine ⟨?_, hreg₃.trans hreg₁, ?_⟩
          · rw [← hsnd, hua]; rfl
          · refine hr₃.state_congr ?_ ?_
            · rw [← hsnd]
            · exact (carveTrail_lists hl1 w (adjust nn)).symm
        · intro h; rw [hmod] at h; cases h
        · intro a ha
          rw [hfr₃ a (UsedPayload.lists rfl ha)]
          exact hw₁ a (fun x hx => by simp at hx) (fun x hx =>
            (hshape.used_notLink ha (show x ∈ s.getList c by rw [hl]; simp [List.mem_of_mem_head? hx])).2)
        · exact ObjFrame.trans ho₁ hof₃
      · obtain ⟨hg1, hg2, hg3⟩ := gap_bounds hal (by omega) hwF.addr8
        have hsz : adjust nn + al + 24 ≤ w.size := by simpa [need, h8] using hneedw
        obtain ⟨st₂, hlead, hreg₂, hr₂, hs₂, hfr₂, hof₂⟩ := lead_spec (X := X) (n := n) hr₁ hs₁ hreg hblk hbig hwf hwl₁
          (g := gap w.addr al) hg1 hg3 (by omega)
        rw [pt_congr hreg₁, pt_congr hreg₁] at hlead
        have hlead' : callStmt P X (n + 4) "tlsf_trim_leading" [.obj hid, pt st loc w.addr,
            .int .w64 (mask W.w64 (32 + ((al + 18446744073709551616 - (mask W.w64 ((w.addr + 16 &&& al - 1) + 32)
              &&& al - 1)) % 18446744073709551616 &&& al - 1)))] st₁ =
            .ok (pt st loc (w.addr + gap w.addr al), st₂) := by rw [gap_c hal]; exact hlead
        clear hlead
        -- the rest after the leading piece
        let l : Block := ⟨w.addr, gap w.addr al - 16, true⟩
        let rb : Block := ⟨w.addr + gap w.addr al, w.size - gap w.addr al, true⟩
        have hcl : insertClass l.size < ({ s.unlink w with regions := rp ++ { R with blocks :=
            bp ++ l :: rb :: bq } :: rq } : State).lists.size := by
          show insertClass l.size < (s.unlink w).lists.size
          rw [hs₁.size]
          exact insertClass_lt_classes (by show gap w.addr al - 16 < 2 ^ 30; have := hwF.small; omega)
        have hrl : ∀ c', rb.addr ∉ (({ s.unlink w with regions := rp ++ { R with blocks := bp ++ l :: rb :: bq } :: rq } :
            State).push l).getList c' := by
          intro c' hc
          rw [State.getList_push _ _ _ hcl] at hc
          have hclear := fun {c z : Nat} (hz : z ∈ (s.unlink w).getList c) => hs₁.listed_clear
            (List.mem_flatMap.2 ⟨R, hRmem, hwR⟩) hwl₁ hz
          simp only [Block.stop, Model.hdr] at hclear
          split at hc
          · rcases List.mem_cons.1 hc with h | h
            · simp only [l, rb] at h; omega
            · have := hclear h; simp only [rb] at this; omega
          · have := hclear hc; simp only [rb] at this; omega
        obtain ⟨st₃, st₄, htt, hmu, hreg₄, hr₄, hua, hfr₄, hof₄⟩ := trail_spec (X := X) (n := n) hr₂ hs₂
          (rp := rp) (rq := rq) (R := { R with blocks := bp ++ l :: rb :: bq }) (bp := bp ++ [l]) (bq := bq)
          (x := rb) rfl (by rw [List.append_assoc]; rfl)
          (by simpa using hbig) rfl hrl
          (sz := adjust nn) hadj.1 (adjust_mod nn) (by show adjust nn ≤ w.size - gap w.addr al; omega)
        rw [pt_congr (hreg₂.trans hreg₁)] at htt hmu
        have hreg4 : st₄.regions = st.regions := hreg₄.trans (hreg₂.trans hreg₁)
        have hreg2 : st₂.regions = st.regions := hreg₂.trans hreg₁
        obtain ⟨hR16, hR16l, hR16b⟩ := hr.inner_ok hshape hRmem hwR (a := w.addr + gap w.addr al + 16)
          (by omega) (by simp [Block.stop, Model.hdr]; omega) (by have := hwF.addr8; omega)
        have hR16l' : loc (w.addr + gap w.addr al + 16) = loc (w.addr + gap w.addr al) := by
          obtain ⟨_, h2, _⟩ := hr.inner_ok hshape hRmem hwR (a := w.addr + gap w.addr al)
            (by omega) (by simp [Block.stop, Model.hdr]; omega) (by have := hwF.addr8; omega)
          rw [hR16l, h2]
        have hR16b' : st.baseOf (loc (w.addr + gap w.addr al)) ≤ w.addr + gap w.addr al := by
          obtain ⟨_, h2, h3⟩ := hr.inner_ok hshape hRmem hwR (a := w.addr + gap w.addr al)
            (by omega) (by simp [Block.stop, Model.hdr]; omega) (by have := hwF.addr8; omega)
          rw [h2]; exact h3
        obtain ⟨CR16, hCR16, hCR16b, _⟩ := hwx.w16
        have hCR16' : st₁.regions (loc (w.addr + 16)) = some CR16 := by rw [hreg₁]; exact hCR16
        refine ⟨pt st loc (w.addr + gap w.addr al + 16), st₄, ?_, ?_, ?_, ?_, ?_⟩
        · apply callStmt_ok_res find_fit rfl _ rfl
          all_goals (try simp only [fFit])
          all_goals cunfold
          all_goals (try simp only [seqs, when])
          crun
          all_goals try cside
        · intro p s' h
          rw [hmod] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have hcv : carve (s.setList c rest) w (adjust nn) al =
              ((carveTrail ((s.setList c rest).push l) rb (adjust nn)).1,
                [l] ++ (carveTrail ((s.setList c rest).push l) rb (adjust nn)).2.1,
                (carveTrail ((s.setList c rest).push l) rb (adjust nn)).2.2) := by
            simp only [carve, carveLead, h8, if_false]; rfl
          rw [hcv]
          dsimp only
          have hsnd := carveTrail_snd (({ s.unlink w with regions := rp ++ { R with blocks :=
            bp ++ l :: rb :: bq } :: rq } : State).push l) ((s.setList c rest).push l) rb (adjust nn)
          rw [← hsnd]
          refine ⟨?_, hreg4, ?_⟩
          · rw [hua]; simp [rb, hdr]
          · refine hr₄.state_congr ?_ ?_
            · simp only [List.append_assoc, List.singleton_append]; rfl
            · exact carveTrail_lists
                (s' := ({ s.unlink w with regions := rp ++ { R with blocks := bp ++ l :: rb :: bq } :: rq } :
                  State).push l)
                (push_lists (s' := { s.unlink w with regions := rp ++ { R with blocks :=
                  bp ++ l :: rb :: bq } :: rq }) hl1.symm l) rb (adjust nn)
        · intro h; rw [hmod] at h; cases h
        · intro a ha
          have ha1 : UsedPayload (s.unlink w) a := UsedPayload.lists rfl ha
          let rr : Replaces (s.unlink w) { s.unlink w with regions := rp ++ { R with blocks :=
              bp ++ l :: rb :: bq } :: rq } [w] [l, rb] :=
            ⟨rp, rq, R, bp, bq, hreg, by rw [hblk]; simp, by simp⟩
          have ha2 := UsedPayload.lists (s' := ({ s.unlink w with regions := rp ++ { R with blocks :=
              bp ++ l :: rb :: bq } :: rq } : State).push l) (by simp [State.push, State.setList])
            (UsedPayload.replace rr (by simp [hwf]) ha1)
          rw [hfr₄ a ha2, hfr₂ a ha1]
          exact hw₁ a (fun x hx => by simp at hx) (fun x hx =>
            (hshape.used_notLink ha (show x ∈ s.getList c by rw [hl]; simp [List.mem_of_mem_head? hx])).2)
        · exact (ObjFrame.trans ho₁ hof₂).trans hof₄
  · -- no class is large enough
    have hnone : allocate s nn al = none := by
      unfold allocate; rw [if_neg hrej]; simp only [classes]; rw [if_pos (by omega)]
    refine ⟨.null, st, ?_, ?_, ?_, fun _ _ => rfl, ObjFrame.refl⟩
    rotate_left
    · intro p s' h; rw [hnone] at h; cases h
    · intro _; exact ⟨rfl, rfl⟩
    apply callStmt_ok_res find_fit rfl _ rfl
    all_goals (try simp only [fFit])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside

end Valloc.Refine
