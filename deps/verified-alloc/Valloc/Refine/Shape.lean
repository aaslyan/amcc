import Valloc.Refine.Facts

/-!
# The shape of a heap mid-operation

Inside `tlsf_free` and `tlsf_alloc` the heap passes through states where a
free block is not on its list yet, or sits next to another free block.
`Shape` is the part of the invariant that holds throughout: regions tiled
by blocks, spans disjoint, lists holding free blocks of their class, each
once.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- `Region.Ok` without the no-adjacent-free condition. -/
structure RShape (R : Model.Region) : Prop where
  len_pos : 0 < R.len
  len_le  : R.len ≤ maxRegion
  shape   : R.big = true → R.blocks ≠ [] ∧ Chain R.start R.blocks R.sentinel
  small   : R.big = false → R.blocks = []
  sizes   : ∀ b ∈ R.blocks, blockMin ≤ b.size ∧ b.size % 8 = 0

theorem _root_.Valloc.Model.Region.Ok.rshape {R : Model.Region} (h : R.Ok) : RShape R :=
  ⟨h.len_pos, h.len_le, h.shape, h.small, h.sizes⟩

structure Shape (s : State) : Prop where
  size     : s.lists.size = classes
  ok       : ∀ R ∈ s.regions, RShape R
  disjoint : (s.regions.map Model.Region.toBlk).Pairwise Blk.Disjoint
  spans    : SpansDisjoint s.allBlocks
  listed   : ∀ c a, a ∈ s.getList c → FreeIn s.allBlocks c a
  nodup    : ∀ c, (s.getList c).Nodup

theorem _root_.Valloc.Model.Inv.shape {s : State} (hs : Inv s) : Shape s :=
  ⟨hs.size, fun R hR => (hs.ok R hR).rshape, hs.disjoint, hs.spans,
    fun c a h => (hs.lists c a).1 h, hs.nodup⟩

theorem RShape.within {R : Model.Region} (h : RShape R) {b : Block} (hb : b ∈ R.blocks) :
    R.start ≤ b.addr ∧ b.stop + Model.hdr ≤ R.base + R.len ∧ b.stop + Model.hdr ≤ R.start + R.usable := by
  by_cases hbig : R.big = true
  · obtain ⟨_, hch⟩ := h.shape hbig
    have := chain_bounds hch b hb
    have hp := pad_spec R.base
    simp only [Model.Region.big, decide_eq_true_eq] at hbig
    simp only [Model.Region.sentinel, Model.Region.start, Model.Region.usable, Model.hdr] at this ⊢
    have : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
    omega
  · have := h.small (by simpa using hbig)
    simp [this] at hb

theorem RShape.sent_bounds {R : Model.Region} (h : RShape R) (hbig : R.big = true) :
    R.base ≤ R.sentinel ∧ R.sentinel + 16 ≤ R.base + R.len := by
  have hp := pad_spec R.base
  simp only [Model.Region.big, decide_eq_true_eq] at hbig
  have hu1 : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
  have hu2 : 48 ≤ (R.len - pad R.base) / 8 * 8 := by omega
  simp only [Model.Region.sentinel, Model.Region.start, Model.Region.usable, Model.hdr]
  omega

theorem Shape.facts {s : State} (hs : Shape s) {b : Block} (hb : b ∈ s.allBlocks) : BlockFacts b := by
  obtain ⟨R, hR, hbR⟩ := List.mem_flatMap.1 hb
  have hok := hs.ok R hR
  have hw := hok.within hbR
  have hsz := hok.sizes b hbR
  have hle := hok.len_le
  by_cases hbig : R.big = true
  · obtain ⟨_, hch⟩ := hok.shape hbig
    have hp := pad_spec R.base
    have := chain_mod8 hch (by simp only [Model.Region.start]; exact hp.1) (fun x hx => (hok.sizes x hx).2) b hbR
    simp only [Block.stop, Model.hdr, maxRegion, blockMin, Model.Region.start] at hw hsz hle
    exact ⟨this, hsz.2, hsz.1, by omega⟩
  · simp [hok.small (by simpa using hbig)] at hbR

theorem Shape.spaced {s : State} (hs : Shape s) {x y : Block} (hx : x ∈ s.allBlocks)
    (hy : y ∈ s.allBlocks) (hne : x.addr ≠ y.addr) : x.addr + 32 ≤ y.addr ∨ y.addr + 32 ≤ x.addr := by
  have hd := SpansDisjoint.disj hs.spans hx hy hne
  rw [span_disjoint_iff] at hd
  have := (hs.facts hx).min
  have := (hs.facts hy).min
  simp only [Block.stop, Model.hdr] at hd
  omega

theorem Rep.words' {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {R : Model.Region} (hR : R ∈ s.regions) {y : Block} (hy : y ∈ R.blocks) :
    WordsOk st loc y.addr := by
  obtain ⟨CR, h1, h2, h3, hloc⟩ := hr.regs R hR
  have hall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hy⟩
  have hf := hs.facts hall
  have hw := (hs.ok R hR).within hy
  have hmin := hf.min
  have h8 := hf.addr8
  have hp := pad_spec R.base
  simp only [Model.hdr, Block.stop, Model.Region.start] at hw
  have hl : ∀ k, k ≤ 24 → loc (y.addr + k) = loc R.base := fun k hk => hloc _ (by omega) (by omega)
  have hb : st.baseOf (loc R.base) = CR.base := baseOf_eq h1
  have hpk : ∀ k, k ≤ 24 → k % 8 = 0 → PtOk st loc (y.addr + k) := by
    intro k hk hk8
    refine ⟨CR, by rw [hl k hk]; exact h1, by omega, by omega, by omega⟩
  have hl0 : loc y.addr = loc R.base := by simpa using hl 0 (by omega)
  refine ⟨?_, by simpa using hpk 0 (by omega) rfl, hpk 8 (by omega) rfl, hpk 16 (by omega) rfl,
    hpk 24 (by omega) rfl, by rw [hl 8 (by omega), hl0], by rw [hl 16 (by omega), hl0],
    by rw [hl 24 (by omega), hl0]⟩
  rw [hl0, hb]; omega

/-- A block's next header (the next block's, or the sentinel) is two words in the same C region. -/
theorem Rep.stop_ok {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {R : Model.Region} (hR : R ∈ s.regions) {y : Block} (hy : y ∈ R.blocks) :
    PtOk st loc y.stop ∧ PtOk st loc (y.stop + 8) ∧ loc y.stop = loc y.addr ∧
      loc (y.stop + 8) = loc y.addr ∧ st.baseOf (loc y.addr) ≤ y.stop := by
  obtain ⟨CR, h1, h2, h3, hloc⟩ := hr.regs R hR
  have hall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hy⟩
  have hf := hs.facts hall
  have hw := (hs.ok R hR).within hy
  have hmin := hf.min
  have h8 := hf.addr8
  have hs8 := hf.size8
  have hp := pad_spec R.base
  simp only [Model.hdr, Block.stop, Model.Region.start] at hw ⊢
  have hb : st.baseOf (loc R.base) = CR.base := baseOf_eq h1
  have hl0 : loc y.addr = loc R.base := hloc _ (by omega) (by omega)
  have hl1 : loc (y.addr + 16 + y.size) = loc R.base := hloc _ (by omega) (by omega)
  have hl2 : loc (y.addr + 16 + y.size + 8) = loc R.base := hloc _ (by omega) (by omega)
  refine ⟨⟨CR, by rw [hl1]; exact h1, by omega, by omega, by omega⟩,
    ⟨CR, by rw [hl2]; exact h1, by omega, by omega, by omega⟩,
    by rw [hl1, hl0], by rw [hl2, hl0], by rw [hl0, hb]; omega⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Replacing one region's record (same base and length): the C state
represents the new model state if the new region's headers are right,
other regions' header words and all list words are unchanged, and the
control object is unchanged. -/
theorem Rep.update_region {st st' : St} {hid : Nat} {loc : Nat → Nat} {s s' : State}
    (hr : Rep st hid loc s) (hreg : st'.regions = st.regions)
    {rp rq : List Model.Region} {R R' : Model.Region}
    (hs : s.regions = rp ++ R :: rq) (hs' : s'.regions = rp ++ R' :: rq)
    (hbase : R'.base = R.base) (hlen : R'.len = R.len)
    (hlists : ∀ c, s'.getList c = s.getList c)
    (hR' : R'.big = true → HOk st' loc none R'.blocks ∧ SOk st' loc R'.blocks.getLast? R'.sentinel)
    (hother : ∀ R₀ ∈ rp ++ rq, R₀.big = true → HOk st' loc none R₀.blocks ∧
      SOk st' loc R₀.blocks.getLast? R₀.sentinel)
    (hlok : ∀ c < classes, LOk st' loc none (s.getList c) none)
    (hobj : ∀ f i, st'.obj hid f i = st.obj hid f i) :
    Rep st' hid loc s' := by
  have hRmem : R ∈ s.regions := by simp [hs]
  have hbig : R'.big = R.big := by simp [Model.Region.big, hbase, hlen]
  have hsent : R'.sentinel = R.sentinel := by
    simp [Model.Region.sentinel, Model.Region.start, Model.Region.usable, hbase, hlen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r r' X X' h1 h2 hne; rw [hreg] at h1 h2; exact hr.disj r r' X X' h1 h2 hne
  · intro R₀ hR₀
    rw [hs'] at hR₀
    simp only [List.mem_append, List.mem_cons] at hR₀
    rcases hR₀ with h | rfl | h
    · obtain ⟨CR, h1, h2⟩ := hr.regs R₀ (by simp [hs, h]); exact ⟨CR, by rw [hreg]; exact h1, h2⟩
    · obtain ⟨CR, h1, h2, h3, h4⟩ := hr.regs R hRmem
      refine ⟨CR, by rw [hreg, hbase]; exact h1, by rw [hbase]; exact h2, by rw [hbase, hlen]; exact h3, ?_⟩
      intro a ha1 ha2; rw [hbase] at ha1 ha2 ⊢; rw [hlen] at ha2; exact h4 a ha1 ha2
    · obtain ⟨CR, h1, h2⟩ := hr.regs R₀ (by simp [hs, h]); exact ⟨CR, by rw [hreg]; exact h1, h2⟩
  · intro R₀ hR₀ hb
    rw [hs'] at hR₀
    simp only [List.mem_append, List.mem_cons] at hR₀
    rcases hR₀ with h | rfl | h
    · exact hother R₀ (by simp [h]) hb
    · exact hR' hb
    · exact hother R₀ (by simp [h]) hb
  · intro c hc; rw [hlists]; exact hlok c hc
  · have hctl := hr.ctl
    refine ⟨fun c hc => ?_, fun fl hfl => ?_, ?_⟩
    · rw [hobj, hctl.heads c hc, hlists, pto_congr hreg]
    · obtain ⟨m, h1, h2, h3⟩ := hctl.slbm fl hfl
      exact ⟨m, by rw [hobj]; exact h1, h2, fun i hi => by rw [hlists]; exact h3 i hi⟩
    · obtain ⟨m, h1, h2, h3⟩ := hctl.flbm
      exact ⟨m, by rw [hobj]; exact h1, h2, fun i hi => by simp only [hlists]; exact h3 i hi⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem pairwise_mem_ne {α : Type} {r : α → α → Prop} (hs : ∀ {a b}, r a b → r b a) :
    ∀ {l : List α}, l.Pairwise r → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → r a b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: cs, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact absurd (ea.trans eb.symm) hne
    · subst ea; exact h.1 b hb'
    · subst eb; exact hs (h.1 a ha')
    · exact pairwise_mem_ne hs h.2 ha' hb' hne

theorem Blk.disjoint_comm' {a b : Blk} : a.Disjoint b → b.Disjoint a := Blk.Disjoint.symm

/-- Two different regions of the heap are disjoint. -/
theorem Shape.region_disj {s : State} (hs : Shape s) {R₁ R₂ : Model.Region} (h1 : R₁ ∈ s.regions)
    (h2 : R₂ ∈ s.regions) (hne : R₁.base ≠ R₂.base) :
    R₁.base + R₁.len ≤ R₂.base ∨ R₂.base + R₂.len ≤ R₁.base := by
  have := pairwise_mem_ne (r := Blk.Disjoint) Blk.Disjoint.symm hs.disjoint
    (List.mem_map.2 ⟨R₁, h1, rfl⟩) (List.mem_map.2 ⟨R₂, h2, rfl⟩)
    (by simp [Model.Region.toBlk]; omega)
  simpa [Blk.Disjoint, Model.Region.toBlk, Blk.stop] using this

/-- A block lies in a region's bytes: in the region, it is before the
sentinel; elsewhere, it is outside the region. -/
theorem Shape.block_vs_region {s : State} (hs : Shape s) {y : Block} (hy : y ∈ s.allBlocks)
    {R : Model.Region} (hR : R ∈ s.regions) :
    (y ∈ R.blocks ∧ R.start ≤ y.addr ∧ y.stop ≤ R.sentinel) ∨
    y.stop + Model.hdr ≤ R.base ∨ R.base + R.len ≤ y.addr := by
  obtain ⟨R₁, hR₁, hyR₁⟩ := List.mem_flatMap.1 hy
  by_cases hb : R₁.base = R.base
  · -- same base: the same region
    have hRR : R₁ = R := by
      apply Classical.byContradiction
      intro hne
      have hpos₁ := (hs.ok R₁ hR₁).len_pos
      have hpos := (hs.ok R hR).len_pos
      -- two positions of the list, so disjoint, but they share their base
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR
      have hij : i ≠ j := fun e => hne (by subst e; rfl)
      have hd := hs.disjoint
      rw [List.pairwise_iff_getElem] at hd
      have hmi : i < (s.regions.map Model.Region.toBlk).length := by simpa using hi
      have hmj : j < (s.regions.map Model.Region.toBlk).length := by simpa using hj
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := hd i j hmi hmj h
        simp [Blk.Disjoint, Model.Region.toBlk, Blk.stop] at this; omega
      · have := hd j i hmj hmi h
        simp [Blk.Disjoint, Model.Region.toBlk, Blk.stop] at this; omega
    subst hRR
    left
    have hok := hs.ok R₁ hR
    by_cases hbig : R₁.big = true
    · obtain ⟨_, hch⟩ := hok.shape hbig
      have := chain_bounds hch y hyR₁
      exact ⟨hyR₁, this.1, this.2⟩
    · have := hok.small (by simpa using hbig); simp [this] at hyR₁
  · right
    have := hs.region_disj hR₁ hR hb
    have hw := (hs.ok R₁ hR₁).within hyR₁
    simp only [Block.stop, Model.hdr, Model.Region.start] at hw ⊢
    have := pad_spec R₁.base
    omega

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The size word of the header after a block: the next block's, or the
sentinel's, with prev-free flag `pf`. -/
def nextWord (bq : List Block) (pf : Bool) : Nat :=
  match bq with
  | n :: _ => n.size + flags n pf
  | [] => if pf then 2 else 0

theorem Shape.others_disj {s : State} (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    (hreg : s.regions = rp ++ R :: rq) {R₀ : Model.Region} (h : R₀ ∈ rp ++ rq) :
    R₀.base + R₀.len ≤ R.base ∨ R.base + R.len ≤ R₀.base := by
  have hd := hs.disjoint
  rw [hreg, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hd
  rcases List.mem_append.1 h with h | h
  · have := hd.2.2 R₀.toBlk (List.mem_map.2 ⟨R₀, h, rfl⟩) R.toBlk (by simp)
    simpa [Blk.Disjoint, Model.Region.toBlk, Blk.stop] using this
  · have := hd.2.1.1 R₀.toBlk (List.mem_map.2 ⟨R₀, h, rfl⟩)
    simp [Blk.Disjoint, Model.Region.toBlk, Blk.stop] at this; omega

/-- Flipping a block's free flag: its size word and the next header's
prev-free bit change, and the C state represents the flipped model state. -/
theorem Rep.flip {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region} {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hnl : ∀ c, x.addr ∉ s.getList c) (fr : Bool) :
    Rep ((st.write (x.stop + 8) (.int .w64 (nextWord bq fr))).write (x.addr + 8)
        (.int .w64 (x.size + flags { x with free := fr } (prevFreeOf bp.getLast?)))) hid loc
      { s with regions := rp ++ { R with blocks := bp ++ { x with free := fr } :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hxmem : x ∈ R.blocks := by simp [hblk]
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
  have hxf := hs.facts hxall
  have hxmin := hxf.min
  obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
  rw [hblk, chain_append] at hch
  obtain ⟨m, hch1, hch2⟩ := hch
  have hxa : x.addr = m := hch2.1
  subst hxa
  have hchq := hch2.2
  have hbp : ∀ y ∈ bp, y.stop ≤ x.addr := fun y hy => (chain_bounds hch1 y hy).2
  have hbq : ∀ y ∈ bq, x.stop ≤ y.addr ∧ y.stop ≤ R.sentinel := fun y hy => chain_bounds hchq y hy
  have hxT : x.stop ≤ R.sentinel := chain_le hchq
  have hwR := (hs.ok R hRmem).within hxmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk] at hH hS
  have hsz : ∀ y ∈ R.blocks, 16 ≤ y.size := fun y hy => ((hs.ok R hRmem).sizes y hy).1
  simp only [Block.stop, Model.hdr] at hbp hbq hxT hwR
  -- the state after the two writes
  generalize hst' : ((st.write (x.stop + 8) (.int .w64 (nextWord bq fr))).write (x.addr + 8)
      (.int .w64 (x.size + flags { x with free := fr } (prevFreeOf bp.getLast?)))) = st'
  have hst : ∀ a, a ≠ x.stop + 8 → a ≠ x.addr + 8 → st'.word a = st.word a := by
    intro a h1 h2; rw [← hst']; simp [h1, h2]
  have hw1 : st'.word (x.stop + 8) = .int .w64 (nextWord bq fr) := by
    rw [← hst']; simp only [St.write_word]; rw [if_neg (by simp [Block.stop, Model.hdr]; omega)]; simp
  have hw2 : st'.word (x.addr + 8) =
      .int .w64 (x.size + flags { x with free := fr } (prevFreeOf bp.getLast?)) := by
    rw [← hst']; simp
  have hreg' : st'.regions = st.regions := by rw [← hst']; rfl
  have hobj : ∀ f i, st'.obj hid f i = st.obj hid f i := by intro f i; rw [← hst']; rfl
  -- the region's headers
  have hHnew : HOk st' loc none (bp ++ { x with free := fr } :: bq) := by
    rw [HOk_append] at hH ⊢
    obtain ⟨hHp, hHx⟩ := hH
    obtain ⟨h1, _, hHq⟩ := hHx
    refine ⟨HOk.frame hreg' hHp (fun y hy => ?_), ?_, ?_, ?_⟩
    · have := hbp y hy
      have := hsz y (by simp [hblk, hy])
      exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
        hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
    · show st'.word x.addr = _
      rw [hst _ (by simp [Block.stop, Model.hdr]; omega) (by omega), h1, pto_congr hreg']
    · show st'.word (x.addr + 8) = _
      rw [hw2]; simp [lastOr]
    · cases bq with
      | nil => trivial
      | cons n bq' =>
        obtain ⟨hn1, hn2, hn3⟩ := hHq
        have hnx : n.addr = x.stop := hchq.1
        have hn := hbq n (by simp)
        have hnsz := hsz n (by simp [hblk])
        refine ⟨?_, ?_, ?_⟩
        · rw [hst _ (by rw [hnx]; omega) (by rw [hnx]; simp [Block.stop, Model.hdr]; omega), hn1,
            pto_congr hreg']; rfl
        · rw [hnx, hw1]; simp [nextWord, prevFreeOf]
        · refine HOk.frame hreg' hn3 (fun y hy => ?_)
          have := hbq y (by simp [hy])
          have hy1 : n.stop ≤ y.addr := (chain_bounds hchq.2 y hy).1
          simp only [Block.stop, Model.hdr] at hy1 hnx
          exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
            hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
  have hSnew : SOk st' loc (bp ++ { x with free := fr } :: bq).getLast? R.sentinel := by
    obtain ⟨hS1, hS2⟩ := hS
    cases bq with
    | nil =>
      have hTe : R.sentinel = x.stop := chain_end_unique hchq (show Chain x.stop [] x.stop from rfl)
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hS1 hS2 ⊢
      refine ⟨?_, ?_⟩
      · rw [hst _ (by rw [hTe]; omega) (by rw [hTe]; simp [Block.stop, Model.hdr]; omega), hS1,
          pto_congr hreg']; rfl
      · rw [hTe, hw1]; simp [nextWord, prevFreeOf]
    | cons n bq' =>
      have hlast : (bp ++ { x with free := fr } :: n :: bq').getLast? =
          (bp ++ x :: n :: bq').getLast? := by
        simp [List.getLast?_append, List.getLast?_cons]
      rw [hlast]
      have hn := hbq n (by simp)
      have hnx : n.addr = x.stop := hchq.1
      have hnsz := hsz n (by simp [hblk])
      simp only [Block.stop, Model.hdr] at hn hnx
      exact ⟨by rw [hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega), hS1, pto_congr hreg'],
        by rw [hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega), hS2]⟩
  have hxR : R.base ≤ x.addr := by
    have h1 := (hs.ok R hRmem).within hxmem; have h2 := pad_spec R.base
    simp only [Model.Region.start] at h1; omega
  refine hr.update_region hreg' hreg rfl rfl rfl (fun _ => rfl) (fun _ => ⟨hHnew, hSnew⟩) ?_ ?_ hobj
  · -- other regions: their headers lie outside R
    intro R₀ hR₀ hb₀
    have hR₀m : R₀ ∈ s.regions := by
      rw [hreg]; rcases List.mem_append.1 hR₀ with h | h <;> simp [h]
    have hdj := hs.others_disj hreg hR₀
    obtain ⟨hH₀, hS₀⟩ := hr.hdr R₀ hR₀m hb₀
    have hT₀ := (hs.ok R₀ hR₀m).sent_bounds hb₀
    refine ⟨HOk.frame hreg' hH₀ (fun y hy => ?_), ?_⟩
    · have hw := (hs.ok R₀ hR₀m).within hy
      have := pad_spec R₀.base
      simp only [Block.stop, Model.hdr, Model.Region.start] at hw
      exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
        hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
    · obtain ⟨h1, h2⟩ := hS₀
      exact ⟨by rw [hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega), h1, pto_congr hreg'],
        by rw [hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega), h2]⟩
  · -- list words: free blocks' link words are not header words
    intro c hc
    refine LOk.frame hreg' (hr.lst c hc) (fun y hy => ?_)
    obtain ⟨z, hz, hza, _, _⟩ := hs.listed c y hy
    subst hza
    have hzx : z.addr ≠ x.addr := fun e => hnl c (e ▸ hy)
    have hsp := hs.spaced hz hxall hzx
    have hzsz := (hs.facts hz).min
    rcases hs.block_vs_region hz hRmem with ⟨hzR, h1, h2⟩ | h | h
    · rw [hblk] at hzR
      rcases List.mem_append.1 hzR with hzp | hzq
      · have := hbp z hzp
        exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
          hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
      · rcases List.mem_cons.1 hzq with e | hzq
        · exact absurd (by rw [e]) hzx
        · have := hbq z hzq
          exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
            hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
    · simp only [Block.stop, Model.hdr] at h
      exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
        hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩
    · exact ⟨hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega),
        hst _ (by simp only [Block.stop, Model.hdr]; omega) (by omega)⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Lists change, headers and regions do not: the representation follows
if the new lists are in memory, the control object says so, and header
words are unchanged. -/
theorem Rep.lists_change {st st' : St} {hid : Nat} {loc : Nat → Nat} {s s' : State}
    (hr : Rep st hid loc s) (hreg : st'.regions = st.regions) (hrs : s'.regions = s.regions)
    (hhdr : ∀ R ∈ s.regions, R.big = true → (∀ y ∈ R.blocks, st'.word y.addr = st.word y.addr ∧
      st'.word (y.addr + 8) = st.word (y.addr + 8)) ∧
      st'.word R.sentinel = st.word R.sentinel ∧ st'.word (R.sentinel + 8) = st.word (R.sentinel + 8))
    (hlok : ∀ c < classes, LOk st' loc none (s'.getList c) none)
    (hctl : CtlOk st' hid loc s'.getList) :
    Rep st' hid loc s' := by
  refine ⟨?_, ?_, ?_, hlok, hctl⟩
  · intro r r' X X' h1 h2 hne; rw [hreg] at h1 h2; exact hr.disj r r' X X' h1 h2 hne
  · intro R hR; rw [hrs] at hR
    obtain ⟨CR, h1, h2⟩ := hr.regs R hR; exact ⟨CR, by rw [hreg]; exact h1, h2⟩
  · intro R hR hb; rw [hrs] at hR
    obtain ⟨hH, hS⟩ := hr.hdr R hR hb
    obtain ⟨hw, hT, hT8⟩ := hhdr R hR hb
    exact ⟨HOk.frame hreg hH hw, by rw [SOk, hT, hT8, pto_congr hreg]; exact hS⟩

/-- Link words of a free block are not header words of any block or
sentinel. -/
theorem Shape.link_ne_hdr {s : State} (hs : Shape s) {z : Block} (hz : z ∈ s.allBlocks)
    {R : Model.Region} (hR : R ∈ s.regions) (hbig : R.big = true) :
    (∀ y ∈ R.blocks, ∀ k ∈ [16, 24], ∀ j ∈ [0, 8], z.addr + k ≠ y.addr + j) ∧
    (∀ k ∈ [16, 24], ∀ j ∈ [0, 8], z.addr + k ≠ R.sentinel + j) := by
  have hzsz := (hs.facts hz).min
  have hT := (hs.ok R hR).sent_bounds hbig
  constructor
  · intro y hy k hk j hj
    have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hy⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hj
    by_cases e : z.addr = y.addr
    · omega
    · have := hs.spaced hz hyall e; omega
  · intro k hk j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hj
    rcases hs.block_vs_region hz hR with ⟨_, _, h2⟩ | h | h
    · simp only [Block.stop, Model.hdr] at h2; omega
    · simp only [Block.stop, Model.hdr] at h; omega
    · omega

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem Shape.addr_one_list {s : State} (hs : Shape s) {c c' a : Nat} (h : a ∈ s.getList c)
    (h' : a ∈ s.getList c') : c = c' := by
  obtain ⟨z, hz, hza, _, hzc⟩ := hs.listed c a h
  obtain ⟨z', hz', hza', _, hzc'⟩ := hs.listed c' a h'
  have : z = z' := SpansDisjoint.unique hs.spans hz hz' (hza.trans hza'.symm)
  subst this; rw [← hzc, ← hzc']

theorem Shape.list_spaced {s : State} (hs : Shape s) {c c' a a' : Nat} (h : a ∈ s.getList c)
    (h' : a' ∈ s.getList c') (hne : a ≠ a') : a + 32 ≤ a' ∨ a' + 32 ≤ a := by
  obtain ⟨z, hz, hza, _⟩ := hs.listed c a h
  obtain ⟨z', hz', hza', _⟩ := hs.listed c' a' h'
  subst hza; subst hza'
  exact hs.spaced hz hz' hne

/-- After unlinking `q` (from list `c = class q`), the C state represents
the model with `q` unlinked. -/
theorem Rep.after_unlink {st st' : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {q : Block} {pre post : List Nat}
    (hq : insertClass q.size < classes)
    (hL : s.getList (insertClass q.size) = pre ++ q.addr :: post)
    (hreg : st'.regions = st.regions)
    (hw : ∀ a, (∀ x, pre.getLast? = some x → a ≠ x + 16) → (∀ x, post.head? = some x → a ≠ x + 24) →
      st'.word a = st.word a)
    (hlok : LOk st' loc none (pre ++ post) none)
    (hctl : CtlOk st' hid loc (upd s.getList (insertClass q.size) (pre ++ post))) :
    Rep st' hid loc (s.unlink q) := by
  have hsize : insertClass q.size < s.lists.size := by rw [hs.size]; exact hq
  have hnd := hs.nodup (insertClass q.size)
  rw [hL] at hnd
  have herase : (pre ++ q.addr :: post).erase q.addr = pre ++ post := by
    rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (by simp) rfl)]
    simp
  have hget : ∀ c, (s.unlink q).getList c = upd s.getList (insertClass q.size) (pre ++ post) c := by
    intro c
    rw [State.getList_unlink _ _ _ hsize]
    by_cases e : insertClass q.size = c
    · subst e; rw [if_pos rfl, hL, herase, upd_same]
    · rw [if_neg e, upd_other (Ne.symm e)]
  -- the two written words are link words of list members
  have hmem_pre : ∀ x, pre.getLast? = some x → x ∈ s.getList (insertClass q.size) := by
    intro x hx; rw [hL]; exact List.mem_append_left _ (List.mem_of_getLast? hx)
  have hmem_post : ∀ x, post.head? = some x → x ∈ s.getList (insertClass q.size) := by
    intro x hx; rw [hL]; simp [List.mem_of_mem_head? hx]
  refine hr.lists_change hreg rfl ?_ ?_ ?_
  · intro R hR hb
    have hsep : ∀ x ∈ s.getList (insertClass q.size), ∀ k ∈ [16, 24], (∀ y ∈ R.blocks, ∀ j ∈ [0, 8],
        x + k ≠ y.addr + j) ∧ (∀ j ∈ [0, 8], x + k ≠ R.sentinel + j) := by
      intro x hx k hk
      obtain ⟨z, hz, hza, _⟩ := hs.listed _ x hx
      subst hza
      have := hs.link_ne_hdr hz hR hb
      exact ⟨fun y hy j hj => this.1 y hy k hk j hj, fun j hj => this.2 k hk j hj⟩
    have hok : ∀ a, (∀ x ∈ s.getList (insertClass q.size), ∀ k ∈ [16, 24], x + k ≠ a) →
        st'.word a = st.word a := by
      intro a ha
      exact hw a (fun x hx e => ha x (hmem_pre x hx) 16 (by simp) e.symm)
        (fun x hx e => ha x (hmem_post x hx) 24 (by simp) e.symm)
    refine ⟨fun y hy => ⟨hok _ (fun x hx k hk => (hsep x hx k hk).1 y hy 0 (by simp)),
      hok _ (fun x hx k hk => (hsep x hx k hk).1 y hy 8 (by simp))⟩, ?_, ?_⟩
    · exact hok _ (fun x hx k hk => by simpa using (hsep x hx k hk).2 0 (by simp))
    · exact hok _ (fun x hx k hk => (hsep x hx k hk).2 8 (by simp))
  · intro c hc
    rw [hget c]
    by_cases e : c = insertClass q.size
    · subst e; rw [upd_same]; exact hlok
    · rw [upd_other e]
      refine LOk.frame hreg (hr.lst c hc) (fun y hy => ?_)
      have hny : ∀ x ∈ s.getList (insertClass q.size), x ≠ y := by
        intro x hx exy; subst exy; exact e (hs.addr_one_list hy hx)
      have hfar : ∀ x ∈ s.getList (insertClass q.size), x + 32 ≤ y ∨ y + 32 ≤ x :=
        fun x hx => hs.list_spaced hx hy (hny x hx)
      constructor
      · exact hw _ (fun x hx => by have := hfar x (hmem_pre x hx); omega)
          (fun x hx => by have := hfar x (hmem_post x hx); omega)
      · exact hw _ (fun x hx => by have := hfar x (hmem_pre x hx); omega)
          (fun x hx => by have := hfar x (hmem_post x hx); omega)
  · have : (s.unlink q).getList = upd s.getList (insertClass q.size) (pre ++ post) := funext hget
    rw [this]; exact hctl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- After pushing block `b` on its list, the C state represents the model
with `b` pushed. -/
theorem Rep.after_link {st st' : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {b : Block} (hb : b ∈ s.allBlocks)
    (hbn : ∀ c, b.addr ∉ s.getList c)
    (hq : insertClass b.size < classes)
    (hreg : st'.regions = st.regions)
    (hw : ∀ a, a ≠ b.addr + 16 → a ≠ b.addr + 24 →
      (∀ x, (s.getList (insertClass b.size)).head? = some x → a ≠ x + 24) → st'.word a = st.word a)
    (hlok : LOk st' loc none (b.addr :: s.getList (insertClass b.size)) none)
    (hctl : CtlOk st' hid loc (upd s.getList (insertClass b.size) (b.addr :: s.getList (insertClass b.size)))) :
    Rep st' hid loc (s.push b) := by
  have hsize : insertClass b.size < s.lists.size := by rw [hs.size]; exact hq
  have hget : ∀ c, (s.push b).getList c =
      upd s.getList (insertClass b.size) (b.addr :: s.getList (insertClass b.size)) c := by
    intro c
    rw [State.getList_push _ _ _ hsize]
    by_cases e : insertClass b.size = c
    · subst e; rw [if_pos rfl, upd_same]
    · rw [if_neg e, upd_other (Ne.symm e)]
  have hmem_head : ∀ x, (s.getList (insertClass b.size)).head? = some x →
      x ∈ s.getList (insertClass b.size) := fun x hx => List.mem_of_mem_head? hx
  refine hr.lists_change hreg rfl ?_ ?_ ?_
  · intro R hR hbig
    have hb' := hs.link_ne_hdr hb hR hbig
    have hsepx : ∀ x, (s.getList (insertClass b.size)).head? = some x →
        (∀ y ∈ R.blocks, ∀ j ∈ [0, 8], x + 24 ≠ y.addr + j) ∧ (∀ j ∈ [0, 8], x + 24 ≠ R.sentinel + j) := by
      intro x hx
      obtain ⟨z, hz, hza, _⟩ := hs.listed _ x (hmem_head x hx)
      subst hza
      have := hs.link_ne_hdr hz hR hbig
      exact ⟨fun y hy j hj => this.1 y hy 24 (by simp) j hj, fun j hj => this.2 24 (by simp) j hj⟩
    refine ⟨fun y hy => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact hw _ (fun e => hb'.1 y hy 16 (by simp) 0 (by simp) (by simpa using e.symm))
        (fun e => hb'.1 y hy 24 (by simp) 0 (by simp) (by simpa using e.symm))
        (fun x hx e => (hsepx x hx).1 y hy 0 (by simp) (by simpa using e.symm))
    · exact hw _ (fun e => hb'.1 y hy 16 (by simp) 8 (by simp) e.symm)
        (fun e => hb'.1 y hy 24 (by simp) 8 (by simp) e.symm)
        (fun x hx e => (hsepx x hx).1 y hy 8 (by simp) e.symm)
    · exact hw _ (fun e => hb'.2 16 (by simp) 0 (by simp) (by simpa using e.symm))
        (fun e => hb'.2 24 (by simp) 0 (by simp) (by simpa using e.symm))
        (fun x hx e => (hsepx x hx).2 0 (by simp) (by simpa using e.symm))
    · exact hw _ (fun e => hb'.2 16 (by simp) 8 (by simp) e.symm)
        (fun e => hb'.2 24 (by simp) 8 (by simp) e.symm)
        (fun x hx e => (hsepx x hx).2 8 (by simp) e.symm)
  · intro c hc
    rw [hget c]
    by_cases e : c = insertClass b.size
    · subst e; rw [upd_same]; exact hlok
    · rw [upd_other e]
      refine LOk.frame hreg (hr.lst c hc) (fun y hy => ?_)
      obtain ⟨z, hz, hza, _⟩ := hs.listed c y hy
      have hyb : y ≠ b.addr := fun ee => hbn c (ee ▸ hy)
      have hfb := hs.spaced hz hb (by rw [hza]; exact hyb)
      rw [hza] at hfb
      have hfar : ∀ x, (s.getList (insertClass b.size)).head? = some x → x + 32 ≤ y ∨ y + 32 ≤ x := by
        intro x hx
        have hxm := hmem_head x hx
        exact hs.list_spaced hxm hy (fun ee => by subst ee; exact e (hs.addr_one_list hy hxm))
      constructor
      · exact hw _ (by omega) (by omega) (fun x hx => by have := hfar x hx; omega)
      · exact hw _ (by omega) (by omega) (fun x hx => by have := hfar x hx; omega)
  · have : (s.push b).getList = upd s.getList (insertClass b.size) (b.addr :: s.getList (insertClass b.size)) :=
      funext hget
    rw [this]; exact hctl

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Absorbing free block `q` into the free block `p` before it: `p`'s size
word grows and the header after `q` points back to `p`. -/
theorem Rep.absorb {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region} {bp bq : List Block} {p q : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ p :: q :: bq) (hbig : R.big = true)
    (hpf : p.free = true) (hqf : q.free = true)
    (hpl : ∀ c, p.addr ∉ s.getList c) (hql : ∀ c, q.addr ∉ s.getList c) :
    Rep ((st.write (p.addr + 8) (.int .w64 (p.size + 16 + q.size + flags p (prevFreeOf bp.getLast?)))).write
        q.stop (pt st loc p.addr)) hid loc
      { s with regions := rp ++ { R with blocks :=
          bp ++ ⟨p.addr, p.size + 16 + q.size, true⟩ :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hpmem : p ∈ R.blocks := by simp [hblk]
  have hqmem : q ∈ R.blocks := by simp [hblk]
  have hpall : p ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hpmem⟩
  have hqall : q ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hqmem⟩
  have hsz : ∀ y ∈ R.blocks, 16 ≤ y.size := fun y hy => ((hs.ok R hRmem).sizes y hy).1
  have hpsz := hsz p hpmem
  have hqsz := hsz q hqmem
  obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
  rw [hblk, chain_append] at hch
  obtain ⟨mm, hch1, hch2⟩ := hch
  have hpa : p.addr = mm := hch2.1
  subst hpa
  have hqa : q.addr = p.stop := hch2.2.1
  have hchq := hch2.2.2
  have hbp : ∀ y ∈ bp, y.stop ≤ p.addr := fun y hy => (chain_bounds hch1 y hy).2
  have hbq : ∀ y ∈ bq, q.stop ≤ y.addr ∧ y.stop ≤ R.sentinel := fun y hy => chain_bounds hchq y hy
  have hqT : q.stop ≤ R.sentinel := chain_le hchq
  have hwR := (hs.ok R hRmem).within hpmem
  have hpR : R.base ≤ p.addr := by
    have h2 := pad_spec R.base; simp only [Model.Region.start] at hwR; omega
  have hqR := (hs.ok R hRmem).within hqmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk] at hH hS
  simp only [Block.stop, Model.hdr] at hbp hbq hqT hqa hqR hwR
  generalize hst' : ((st.write (p.addr + 8)
      (.int .w64 (p.size + 16 + q.size + flags p (prevFreeOf bp.getLast?)))).write
        q.stop (pt st loc p.addr)) = st'
  have hst : ∀ a, a ≠ p.addr + 8 → a ≠ q.stop → st'.word a = st.word a := by
    intro a h1 h2; rw [← hst']; simp [h1, h2]
  have hw1 : st'.word q.stop = pt st loc p.addr := by rw [← hst']; simp
  have hw2 : st'.word (p.addr + 8) = .int .w64 (p.size + 16 + q.size + flags p (prevFreeOf bp.getLast?)) := by
    rw [← hst']; simp only [St.write_word]; rw [if_neg (by simp [Block.stop, Model.hdr]; omega)]; simp
  have hreg' : st'.regions = st.regions := by rw [← hst']; rfl
  have hobj : ∀ f i, st'.obj hid f i = st.obj hid f i := by intro f i; rw [← hst']; rfl
  have hqs : q.stop = q.addr + 16 + q.size := rfl
  let m : Block := ⟨p.addr, p.size + 16 + q.size, true⟩
  have hHnew : HOk st' loc none (bp ++ m :: bq) := by
    rw [HOk_append] at hH ⊢
    obtain ⟨hHp, hHx⟩ := hH
    obtain ⟨h1, _, _, _, hHq⟩ := hHx
    refine ⟨HOk.frame hreg' hHp (fun y hy => ?_), ?_, ?_, ?_⟩
    · have := hbp y hy
      have := hsz y (by simp [hblk, hy])
      exact ⟨hst _ (by omega) (by rw [hqs]; omega), hst _ (by omega) (by rw [hqs]; omega)⟩
    · show st'.word p.addr = _
      rw [hst _ (by omega) (by rw [hqs]; omega), h1, pto_congr hreg']
    · show st'.word (p.addr + 8) = _
      rw [hw2]; simp [lastOr, m, flags, hpf]
    · cases bq with
      | nil => trivial
      | cons n bq' =>
        obtain ⟨hn1, hn2, hn3⟩ := hHq
        have hnx : n.addr = q.stop := hchq.1
        have hn := hbq n (by simp)
        have hnsz := hsz n (by simp [hblk])
        refine ⟨?_, ?_, ?_⟩
        · show st'.word n.addr = _
          rw [hnx, hw1, pto_congr hreg']; rfl
        · show st'.word (n.addr + 8) = _
          rw [hst _ (by rw [hnx, hqs]; omega) (by rw [hnx]; omega), hn2]
          simp [prevFreeOf, hqf, m]
        · refine HOk.frame hreg' hn3 (fun y hy => ?_)
          have := hbq y (by simp [hy])
          have hy1 : n.stop ≤ y.addr := (chain_bounds hchq.2 y hy).1
          simp only [Block.stop, Model.hdr] at hy1 hnx
          exact ⟨hst _ (by omega) (by rw [hqs]; omega), hst _ (by omega) (by rw [hqs]; omega)⟩
  have hSnew : SOk st' loc (bp ++ m :: bq).getLast? R.sentinel := by
    obtain ⟨hS1, hS2⟩ := hS
    cases bq with
    | nil =>
      have hTe : R.sentinel = q.stop := chain_end_unique hchq (show Chain q.stop [] q.stop from rfl)
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or] at hS1 hS2 ⊢
      refine ⟨?_, ?_⟩
      · rw [hTe, hw1, pto_congr hreg']; rfl
      · rw [hst _ (by rw [hTe, hqs]; omega) (by rw [hTe]; omega), hS2]
        simp [prevFreeOf, hqf, m]
    | cons n bq' =>
      have hlast : (bp ++ m :: n :: bq').getLast? = (bp ++ p :: q :: n :: bq').getLast? := by
        simp [List.getLast?_append, List.getLast?_cons]
      rw [hlast]
      have hn := hbq n (by simp)
      have hnx : n.addr = q.stop := hchq.1
      have hnsz := hsz n (by simp [hblk])
      simp only [Block.stop, Model.hdr] at hn hnx
      exact ⟨by rw [hst _ (by omega) (by rw [hqs]; omega), hS1, pto_congr hreg'],
        by rw [hst _ (by omega) (by rw [hqs]; omega), hS2]⟩
  refine hr.update_region hreg' hreg rfl rfl rfl (fun _ => rfl) (fun _ => ⟨hHnew, hSnew⟩) ?_ ?_ hobj
  · intro R₀ hR₀ hb₀
    have hR₀m : R₀ ∈ s.regions := by
      rw [hreg]; rcases List.mem_append.1 hR₀ with h | h <;> simp [h]
    have hdj := hs.others_disj hreg hR₀
    obtain ⟨hH₀, hS₀⟩ := hr.hdr R₀ hR₀m hb₀
    have hT₀ := (hs.ok R₀ hR₀m).sent_bounds hb₀
    refine ⟨HOk.frame hreg' hH₀ (fun y hy => ?_), ?_⟩
    · have hw := (hs.ok R₀ hR₀m).within hy
      have := pad_spec R₀.base
      simp only [Block.stop, Model.hdr, Model.Region.start] at hw
      exact ⟨hst _ (by omega) (by rw [hqs]; omega), hst _ (by omega) (by rw [hqs]; omega)⟩
    · obtain ⟨h1, h2⟩ := hS₀
      exact ⟨by rw [hst _ (by omega) (by rw [hqs]; omega), h1, pto_congr hreg'],
        by rw [hst _ (by omega) (by rw [hqs]; omega), h2]⟩
  · intro c hc
    refine LOk.frame hreg' (hr.lst c hc) (fun y hy => ?_)
    obtain ⟨z, hz, hza, _, _⟩ := hs.listed c y hy
    subst hza
    have hzp : z.addr ≠ p.addr := fun e => hpl c (e ▸ hy)
    have hzq : z.addr ≠ q.addr := fun e => hql c (e ▸ hy)
    have hsp := hs.spaced hz hpall hzp
    have hsq := SpansDisjoint.disj hs.spans hz hqall hzq
    rw [span_disjoint_iff] at hsq
    simp only [Block.stop, Model.hdr] at hsq
    have hzsz := (hs.facts hz).min
    exact ⟨hst _ (by omega) (by rw [hqs]; omega), hst _ (by omega) (by rw [hqs]; omega)⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Replacing a run of blocks by one that tiles the same bytes keeps the
shape (the counterpart of `Inv.replace` without the free-list and
adjacency conditions). -/
theorem Shape.replace {s s' : State} {old new : List Block} (hs : Shape s)
    (r : Replaces s s' old new) (hold : old ≠ [])
    (htile : ∃ x y, Chain x old y ∧ Chain x new y)
    (hsz : ∀ b ∈ new, blockMin ≤ b.size ∧ b.size % 8 = 0)
    (hsize : s'.lists.size = classes)
    (hlists : ∀ c a, a ∈ s'.getList c → (a ∈ s.getList c ∧ ¬ FreeIn old c a) ∨ FreeIn new c a)
    (hnodup : ∀ c, (s'.getList c).Nodup) :
    Shape s' := by
  obtain ⟨x, y, hxo, hxn⟩ := htile
  have hxy : x < y := chain_lt hxo hold
  have hnew : new ≠ [] := chain_ne_nil hxn hxy
  have hRok := hs.ok r.R r.mem_R
  have hspans := hs.spans
  rw [r.allBlocks] at hspans
  refine ⟨hsize, ?_, ?_, ?_, ?_, hnodup⟩
  · intro R' hR'
    rw [r.hreg'] at hR'
    simp only [List.mem_append, List.mem_cons] at hR'
    rcases hR' with hR' | rfl | hR'
    · exact hs.ok R' (by simp [r.hreg, hR'])
    · refine ⟨hRok.len_pos, hRok.len_le, ?_, ?_, ?_⟩
      · intro hbig
        obtain ⟨_, hch⟩ := hRok.shape hbig
        rw [r.hblk, List.append_assoc, chain_append] at hch
        obtain ⟨m₁, h₁, h₂⟩ := hch
        rw [chain_append] at h₂
        obtain ⟨m₂, h₃, h₄⟩ := h₂
        have hx : m₁ = x := by
          cases old with
          | nil => exact absurd rfl hold
          | cons b l => rw [← chain_start h₃, chain_start hxo]
        subst hx
        have hy : m₂ = y := chain_end_unique h₃ hxo
        subst hy
        refine ⟨by simp [hnew], ?_⟩
        show Chain _ (r.bp ++ new ++ r.bq) _
        rw [List.append_assoc, chain_append]
        exact ⟨m₁, h₁, chain_append.2 ⟨m₂, hxn, h₄⟩⟩
      · intro hsmall
        have := hRok.small hsmall
        rw [r.hblk] at this
        simp at this
        exact absurd this.2.1 hold
      · intro b hb
        simp only [List.mem_append] at hb
        rcases hb with (hb | hb) | hb
        · exact hRok.sizes b (by rw [r.hblk]; simp [hb])
        · exact hsz b hb
        · exact hRok.sizes b (by rw [r.hblk]; simp [hb])
    · exact hs.ok R' (by simp [r.hreg, hR'])
  · rw [r.regions_toBlk]; exact hs.disjoint
  · rw [r.allBlocks']
    have hout : ∀ z ∈ r.pre ++ r.post, ∀ b ∈ new, z.span.Disjoint b.span := by
      intro z hz b hb
      have hzold : ∀ w ∈ old, z.span.Disjoint w.span := by
        intro w hw
        rw [SpansDisjoint, List.append_assoc, List.pairwise_append, List.pairwise_append] at hspans
        rcases List.mem_append.1 hz with hz | hz
        · exact hspans.2.2 z hz w (List.mem_append_left _ hw)
        · exact (hspans.2.1.2.2 w hw z hz).symm
      have := disjoint_of_chain hxo (span_size_pos z) hzold
      have hb' := chain_bounds hxn b hb
      simp only [Blk.Disjoint, Block.span, Blk.stop, Block.stop, Model.hdr] at this hb' ⊢
      omega
    have hn := chain_spans hxn
    rw [SpansDisjoint, List.append_assoc, List.pairwise_append, List.pairwise_append] at hspans ⊢
    refine ⟨hspans.1, ⟨hn, hspans.2.1.2.1, ?_⟩, ?_⟩
    · intro b hb z hz
      exact (hout z (List.mem_append_right _ hz) b hb).symm
    · intro z hz w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hout z (List.mem_append_left _ hz) w hw
      · exact hspans.2.2 z hz w (List.mem_append_right _ hw)
  · intro c a ha
    rw [r.allBlocks', freeIn_append, freeIn_append]
    rcases hlists c a ha with ⟨h1, h2⟩ | h
    · have := hs.listed c a h1
      rw [r.allBlocks, freeIn_append, freeIn_append] at this
      rcases this with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact absurd h h2
      · exact Or.inr h
    · exact Or.inl (Or.inr h)

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The representation depends only on regions, words and the control object. -/
theorem Rep.ext {st st' : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hreg : st'.regions = st.regions) (hw : ∀ a, st'.word a = st.word a)
    (ho : ∀ f i, st'.obj hid f i = st.obj hid f i) : Rep st' hid loc s :=
  hr.lists_change hreg rfl (fun R _ _ => ⟨fun y _ => ⟨hw _, hw _⟩, hw _, hw _⟩)
    (fun c hc => LOk.frame hreg (hr.lst c hc) (fun _ _ => ⟨hw _, hw _⟩))
    ⟨fun c hc => by rw [ho, hr.ctl.heads c hc, pto_congr hreg],
     fun fl hfl => by obtain ⟨m, h1, h2⟩ := hr.ctl.slbm fl hfl; exact ⟨m, by rw [ho]; exact h1, h2⟩,
     by obtain ⟨m, h1, h2⟩ := hr.ctl.flbm; exact ⟨m, by rw [ho]; exact h1, h2⟩⟩

/-- Model states with the same regions and lists are represented alike. -/
theorem Rep.state_congr {st : St} {hid : Nat} {loc : Nat → Nat} {s s' : State} (hr : Rep st hid loc s)
    (hreg : s'.regions = s.regions) (hl : s'.lists = s.lists) : Rep st hid loc s' := by
  have hg : s'.getList = s.getList := by funext c; simp [State.getList, hl]
  exact ⟨hr.disj, by rw [hreg]; exact hr.regs, by rw [hreg]; exact hr.hdr, by rw [hg]; exact hr.lst,
    by rw [hg]; exact hr.ctl⟩

theorem Shape.unlink {s : State} (hs : Shape s) (q : Block) (hq : insertClass q.size < classes) :
    Shape (s.unlink q) := by
  have hsize : insertClass q.size < s.lists.size := by rw [hs.size]; exact hq
  refine ⟨by simp [hs.size], hs.ok, hs.disjoint, hs.spans, ?_, ?_⟩
  · intro c a ha
    rw [State.getList_unlink _ _ _ hsize] at ha
    split at ha
    · exact hs.listed c a (List.mem_of_mem_erase ha)
    · exact hs.listed c a ha
  · intro c
    rw [State.getList_unlink _ _ _ hsize]
    split
    · exact (hs.nodup c).erase _
    · exact hs.nodup c

theorem Shape.push {s : State} (hs : Shape s) {b : Block} (hb : b ∈ s.allBlocks) (hbf : b.free = true)
    (hbn : ∀ c, b.addr ∉ s.getList c) (hq : insertClass b.size < classes) :
    Shape (s.push b) := by
  have hsize : insertClass b.size < s.lists.size := by rw [hs.size]; exact hq
  refine ⟨by simp [hs.size], hs.ok, hs.disjoint, hs.spans, ?_, ?_⟩
  · intro c a ha
    rw [State.getList_push _ _ _ hsize] at ha
    split at ha
    · next e =>
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨b, hb, rfl, hbf, e⟩
      · exact hs.listed c a ha
    · exact hs.listed c a ha
  · exact push_nodup hsize hs.nodup (hbn _)

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.Model

theorem Shape.flip {s : State} (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block} (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq)
    (hnl : ∀ c, x.addr ∉ s.getList c) (fr : Bool) :
    Shape { s with regions := rp ++ { R with blocks := bp ++ { x with free := fr } :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  let r : Replaces s { s with regions := rp ++ { R with blocks := bp ++ { x with free := fr } :: bq } :: rq }
      [x] [{ x with free := fr }] :=
    ⟨rp, rq, R, bp, bq, hreg, by rw [hblk]; simp, by simp⟩
  refine hs.replace r (by simp) ⟨x.addr, x.stop, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ?_ hs.size ?_ hs.nodup
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact (hs.ok R hRmem).sizes x (by simp [hblk])
  · intro c a ha
    refine Or.inl ⟨ha, ?_⟩
    rintro ⟨y, hy, hya, _⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact hnl c (hya ▸ ha)

theorem Shape.absorb {s : State} (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {p q : Block} (hreg : s.regions = rp ++ R :: rq)
    (hblk : R.blocks = bp ++ p :: q :: bq)
    (hpl : ∀ c, p.addr ∉ s.getList c) (hql : ∀ c, q.addr ∉ s.getList c) :
    Shape { s with regions := rp ++ { R with blocks :=
      bp ++ ⟨p.addr, p.size + 16 + q.size, true⟩ :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hp := (hs.ok R hRmem).sizes p (by simp [hblk])
  have hq := (hs.ok R hRmem).sizes q (by simp [hblk])
  let r : Replaces s { s with regions := rp ++ { R with blocks :=
        bp ++ ⟨p.addr, p.size + 16 + q.size, true⟩ :: bq } :: rq }
      [p, q] [⟨p.addr, p.size + 16 + q.size, true⟩] :=
    ⟨rp, rq, R, bp, bq, hreg, by rw [hblk]; simp, by simp⟩
  -- q follows p
  have hqa : q.addr = p.stop := by
    have hbig : R.big = true := by
      cases hb : R.big
      · have := (hs.ok R hRmem).small hb; rw [hblk] at this; simp at this
      · rfl
    obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
    rw [hblk, chain_append] at hch
    obtain ⟨_, _, h2⟩ := hch
    exact h2.2.1
  refine hs.replace r (by simp) ⟨p.addr, q.stop, ?_, ?_⟩ ?_ hs.size ?_ hs.nodup
  · exact ⟨rfl, hqa, rfl⟩
  · simp only [Chain, Block.stop, Model.hdr] at hqa ⊢
    exact ⟨trivial, by omega⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    simp only [blockMin] at hp hq ⊢; omega
  · intro c a ha
    refine Or.inl ⟨ha, ?_⟩
    rintro ⟨y, hy, hya, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hpl c (hya ▸ ha)
    · exact hql c (hya ▸ ha)

end Valloc.Refine
