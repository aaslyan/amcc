import Valloc.Refine.Shape

/-!
# Splitting a block

A free, unlisted block `x` becomes `⟨x.addr, s1, f1⟩` followed by a free
block `t` holding the rest. Four words change: the first piece's size word,
`t`'s two header words, and the back pointer of the header after `t`.
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- Any word from a block's header up to the next header's size word. -/
theorem Rep.inner_ok {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {R : Model.Region} (hR : R ∈ s.regions) {y : Block} (hy : y ∈ R.blocks)
    {a : Nat} (h1 : y.addr ≤ a) (h2 : a ≤ y.stop + 8) (h3 : a % 8 = 0) :
    PtOk st loc a ∧ loc a = loc y.addr ∧ st.baseOf (loc y.addr) ≤ a := by
  obtain ⟨CR, hc1, hc2, hc3, hloc⟩ := hr.regs R hR
  have hall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hy⟩
  have hf := hs.facts hall
  have hw := (hs.ok R hR).within hy
  have hmin := hf.min
  have h8 := hf.addr8
  have hp := pad_spec R.base
  simp only [Model.hdr, Block.stop, Model.Region.start] at hw h2
  have hb : st.baseOf (loc R.base) = CR.base := baseOf_eq hc1
  have hl0 : loc y.addr = loc R.base := hloc _ (by omega) (by omega)
  have hla : loc a = loc R.base := hloc _ (by omega) (by omega)
  exact ⟨⟨CR, by rw [hla]; exact hc1, by omega, by omega, h3⟩, by rw [hla, hl0],
    by rw [hl0, hb]; omega⟩

theorem Rep.split {st st' : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region} {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hxl : ∀ c, x.addr ∉ s.getList c)
    {s1 : Nat} (hs1 : 16 ≤ s1) (hrest : s1 + 16 + 16 ≤ x.size) (f1 : Bool)
    (hreg' : st'.regions = st.regions) (hobj : ∀ f i, st'.obj hid f i = st.obj hid f i)
    (hw : ∀ a, a ≠ x.addr + 8 → a ≠ x.addr + 16 + s1 → a ≠ x.addr + 16 + s1 + 8 → a ≠ x.stop →
      st'.word a = st.word a)
    (h1 : st'.word (x.addr + 8) = .int .w64 (s1 + flags ⟨x.addr, s1, f1⟩ (prevFreeOf bp.getLast?)))
    (h2 : st'.word (x.addr + 16 + s1) = pt st loc x.addr)
    (h3 : st'.word (x.addr + 16 + s1 + 8) =
      .int .w64 (x.size - s1 - 16 + flags ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩ f1))
    (h4 : st'.word x.stop = pt st loc (x.addr + 16 + s1)) :
    Rep st' hid loc { s with regions := rp ++ { R with blocks :=
      bp ++ ⟨x.addr, s1, f1⟩ :: ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩ :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hxmem : x ∈ R.blocks := by simp [hblk]
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
  have hsz : ∀ y ∈ R.blocks, 16 ≤ y.size := fun y hy => ((hs.ok R hRmem).sizes y hy).1
  obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
  rw [hblk, chain_append] at hch
  obtain ⟨mm, hch1, hch2⟩ := hch
  have hxa : x.addr = mm := hch2.1
  subst hxa
  have hchq := hch2.2
  have hbp : ∀ y ∈ bp, y.stop ≤ x.addr := fun y hy => (chain_bounds hch1 y hy).2
  have hbq : ∀ y ∈ bq, x.stop ≤ y.addr ∧ y.stop ≤ R.sentinel := fun y hy => chain_bounds hchq y hy
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk] at hH hS
  have hxs : x.stop = x.addr + 16 + x.size := rfl
  simp only [Block.stop, Model.hdr] at hbp hbq
  -- the four changed words lie in [x.addr + 8, x.stop]
  have hfr : ∀ a, (a < x.addr + 8 ∨ x.stop < a) → st'.word a = st.word a := by
    intro a ha; apply hw <;> (rw [hxs] at ha; omega)
  let m1 : Block := ⟨x.addr, s1, f1⟩
  let t : Block := ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩
  have hHnew : HOk st' loc none (bp ++ m1 :: t :: bq) := by
    rw [HOk_append] at hH ⊢
    obtain ⟨hHp, hHx⟩ := hH
    obtain ⟨hx0, _, hHq⟩ := hHx
    refine ⟨HOk.frame hreg' hHp (fun y hy => ?_), ?_, ?_, ?_, ?_, ?_⟩
    · have := hbp y hy
      have := hsz y (by simp [hblk, hy])
      exact ⟨hfr _ (by omega), hfr _ (by omega)⟩
    · show st'.word x.addr = _
      rw [hfr _ (by omega), hx0, pto_congr hreg']
    · show st'.word (x.addr + 8) = _
      rw [h1]; simp [lastOr, m1, Option.or_none]
    · show st'.word (x.addr + 16 + s1) = _
      rw [h2, pto_congr hreg']; rfl
    · show st'.word (x.addr + 16 + s1 + 8) = _
      rw [h3]; rfl
    · cases bq with
      | nil => trivial
      | cons n bq' =>
        obtain ⟨hn1, hn2, hn3⟩ := hHq
        have hnx : n.addr = x.stop := hchq.1
        have hnsz := hsz n (by simp [hblk])
        have htx : t.stop = x.stop := by
          simp only [t, Block.stop, Model.hdr, hxs]; omega
        refine ⟨?_, ?_, ?_⟩
        · show st'.word n.addr = _
          rw [hnx, h4, pto_congr hreg']; rfl
        · show st'.word (n.addr + 8) = _
          rw [hfr _ (by omega), hn2]
          simp [prevFreeOf, hxf, t]
        · refine HOk.frame hreg' hn3 (fun y hy => ?_)
          have hy1 : n.stop ≤ y.addr := (chain_bounds hchq.2 y hy).1
          simp only [Block.stop, Model.hdr] at hy1
          exact ⟨hfr _ (by omega), hfr _ (by omega)⟩
  have hSnew : SOk st' loc (bp ++ m1 :: t :: bq).getLast? R.sentinel := by
    obtain ⟨hS1, hS2⟩ := hS
    cases bq with
    | nil =>
      have hTe : R.sentinel = x.stop := chain_end_unique hchq (show Chain x.stop [] x.stop from rfl)
      simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some_or] at hS1 hS2 ⊢
      refine ⟨?_, ?_⟩
      · rw [hTe, h4, pto_congr hreg']; rfl
      · rw [hfr _ (by rw [hTe]; omega), hS2]
        simp [prevFreeOf, hxf, t]
    | cons n bq' =>
      have hlast : (bp ++ m1 :: t :: n :: bq').getLast? = (bp ++ x :: n :: bq').getLast? := by
        simp [List.getLast?_append, List.getLast?_cons]
      rw [hlast]
      have hn := hbq n (by simp)
      have hnx : n.addr = x.stop := hchq.1
      have hnsz := hsz n (by simp [hblk])
      simp only [Block.stop, Model.hdr] at hn hnx
      exact ⟨by rw [hfr _ (by omega), hS1, pto_congr hreg'], by rw [hfr _ (by omega), hS2]⟩
  refine hr.update_region hreg' hreg rfl rfl rfl (fun _ => rfl) (fun _ => ⟨hHnew, hSnew⟩) ?_ ?_ hobj
  · intro R₀ hR₀ hb₀
    have hR₀m : R₀ ∈ s.regions := by
      rw [hreg]; rcases List.mem_append.1 hR₀ with h | h <;> simp [h]
    have hdj := hs.others_disj hreg hR₀
    obtain ⟨hH₀, hS₀⟩ := hr.hdr R₀ hR₀m hb₀
    have hT₀ := (hs.ok R₀ hR₀m).sent_bounds hb₀
    have hxw := (hs.ok R hRmem).within hxmem
    simp only [Block.stop, Model.hdr] at hxw
    refine ⟨HOk.frame hreg' hH₀ (fun y hy => ?_), ?_⟩
    · have hyw := (hs.ok R₀ hR₀m).within hy
      have := pad_spec R₀.base
      have := pad_spec R.base
      simp only [Block.stop, Model.hdr, Model.Region.start] at hyw hxw
      exact ⟨hfr _ (by omega), hfr _ (by omega)⟩
    · obtain ⟨hs1', hs2'⟩ := hS₀
      have := pad_spec R.base
      simp only [Model.Region.start] at hxw
      exact ⟨by rw [hfr _ (by omega), hs1', pto_congr hreg'], by rw [hfr _ (by omega), hs2']⟩
  · intro c hc
    refine LOk.frame hreg' (hr.lst c hc) (fun y hy => ?_)
    obtain ⟨z, hz, hza, _, _⟩ := hs.listed c y hy
    subst hza
    have hzx : z.addr ≠ x.addr := fun e => hxl c (e ▸ hy)
    have hsx := SpansDisjoint.disj hs.spans hz hxall hzx
    rw [span_disjoint_iff] at hsx
    simp only [Block.stop, Model.hdr] at hsx
    have hzsz := (hs.facts hz).min
    exact ⟨hfr _ (by omega), hfr _ (by omega)⟩

theorem Shape.split {s : State} (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block} (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq)
    (hxl : ∀ c, x.addr ∉ s.getList c)
    {s1 : Nat} (hs1 : 16 ≤ s1) (hs8 : s1 % 8 = 0) (hrest : s1 + 16 + 16 ≤ x.size) (f1 : Bool) :
    Shape { s with regions := rp ++ { R with blocks :=
      bp ++ ⟨x.addr, s1, f1⟩ :: ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩ :: bq } :: rq } := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hx := (hs.ok R hRmem).sizes x (by simp [hblk])
  let r : Replaces s { s with regions := rp ++ { R with blocks :=
        bp ++ ⟨x.addr, s1, f1⟩ :: ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩ :: bq } :: rq }
      [x] [⟨x.addr, s1, f1⟩, ⟨x.addr + 16 + s1, x.size - s1 - 16, true⟩] :=
    ⟨rp, rq, R, bp, bq, hreg, by rw [hblk]; simp, by simp⟩
  refine hs.replace r (by simp) ⟨x.addr, x.stop, ?_, ?_⟩ ?_ hs.size ?_ hs.nodup
  · exact ⟨rfl, rfl⟩
  · simp only [Chain, Block.stop, Model.hdr]
    exact ⟨trivial, trivial, by omega⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [blockMin] at hx ⊢
    rcases hb with rfl | rfl <;> (simp only; omega)
  · intro c a ha
    refine Or.inl ⟨ha, ?_⟩
    rintro ⟨y, hy, hya, _⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact hxl c (hya ▸ ha)

end Valloc.Refine
