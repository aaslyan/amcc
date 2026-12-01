import Valloc.Model.AddRegion

/-!
# Good fit, growth, and the view

* `Inv.view_wf`: the invariant gives the laws' `View.WF`.
* `Region.Ok.extent`: if every free block of a region is below `L` bytes,
  no stretch of the region that avoids the used blocks reaches `L + 46`
  bytes. The 46 is the free block's header, the next header (or the
  sentinel's), and up to 7 bytes of padding at each end.
* `allocate_none`: a failed allocation leaves no free extent of
  `slack n al` bytes.
* `allocate_addRegion`: after adding a fresh region of `growSize n al`
  bytes, allocation succeeds.
-/

namespace Valloc.Model

/-- The good-fit margin: the search size, its class rounding, and 46. -/
def slack (n al : Nat) : Nat := need n al + need n al / 32 + 46

/-! ## The view is well formed -/

theorem Inv.view_wf {s : State} (hs : Inv s) : View.WF s.view := by
  have hused : ∀ b ∈ s.live, ∃ x ∈ s.allBlocks, x.free = false ∧ x.payload = b := by
    intro b hb
    obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.1 (hs.live.mem_iff.1 hb)
    refine ⟨x, hx, ?_, ?_⟩ <;> cases h : x.free <;> simp_all [usedOf]
  refine ⟨hs.disjoint, ?_, ?_, ?_⟩
  · apply List.Pairwise.perm _ hs.live.symm (fun h => Blk.Disjoint.symm h)
    apply List.Pairwise.filterMap _ _ hs.spans
    intro x y hxy b hb b' hb'
    simp only [usedOf] at hb hb'
    split at hb <;> split at hb' <;> simp only [Option.some.injEq, reduceCtorEq] at hb hb'
    subst hb; subst hb'
    rw [span_disjoint_iff] at hxy
    simp only [Blk.Disjoint, Block.payload, Blk.stop, Block.stop, hdr] at hxy ⊢
    omega
  · intro b hb
    obtain ⟨x, hx, _, rfl⟩ := hused b hb
    obtain ⟨R, hR, hxR⟩ := List.mem_flatMap.1 hx
    refine ⟨R.toBlk, List.mem_map.2 ⟨R, hR, rfl⟩, ?_⟩
    have := (hs.ok R hR).span_within hxR
    simp only [Blk.Within, Block.payload, Region.toBlk, Blk.stop, hdr] at this ⊢
    omega
  · intro b hb
    obtain ⟨x, hx, _, rfl⟩ := hused b hb
    have := (hs.facts hx).min
    simp only [Block.payload]; omega

/-! ## Free extents -/

/-- The block of a chain that holds a given address. -/
theorem chain_locate : ∀ {p q z : Nat} {l : List Block}, Chain p l q → p ≤ z → z < q →
    ∃ pre b post, l = pre ++ b :: post ∧ b.addr ≤ z ∧ z < b.stop ∧
      (post = [] → b.stop = q) ∧ (∀ c post', post = c :: post' → c.addr = b.stop)
  | p, q, z, [], h, h1, h2 => by simp [Chain] at h; omega
  | p, q, z, b :: l, h, h1, h2 => by
    by_cases hz : z < b.stop
    · refine ⟨[], b, l, rfl, by rw [h.1]; exact h1, hz, ?_, ?_⟩
      · rintro rfl; exact h.2
      · rintro c post' rfl; exact h.2.1
    · obtain ⟨pre, c, post, e, h3, h4, h5, h6⟩ := chain_locate h.2 (by omega) h2
      exact ⟨b :: pre, c, post, by simp [e], h3, h4, h5, h6⟩

theorem Region.Ok.extent {R : Region} (h : R.Ok) {L : Nat} (hL : 16 ≤ L)
    (hfree : ∀ b ∈ R.blocks, b.free = true → b.size < L)
    {e : Blk} (he : e.Within R.toBlk)
    (hd : ∀ b ∈ R.blocks, b.free = false → e.Disjoint b.payload) :
    e.size < L + 46 := by
  apply Nat.not_le.1
  intro hbig
  have hp := pad_spec R.base
  simp only [Blk.Within, Region.toBlk, Blk.stop] at he
  by_cases hb : R.big = true
  · obtain ⟨_, hch⟩ := h.shape hb
    simp only [Region.big, decide_eq_true_eq] at hb
    have hu1 : (R.len - pad R.base) / 8 * 8 ≤ R.len - pad R.base := Nat.div_mul_le_self _ _
    have hu2 : R.len - pad R.base < (R.len - pad R.base) / 8 * 8 + 8 := by omega
    by_cases hx : R.sentinel ≤ e.addr
    · simp only [Region.sentinel, Region.start, Region.usable, hdr] at hx; omega
    · -- the block holding the first byte of `e` past the padding
      have hz1 : R.start ≤ max e.addr R.start := Nat.le_max_right _ _
      have hz2 : max e.addr R.start < R.sentinel := by
        simp only [Region.sentinel, Region.start, Region.usable, hdr] at hx ⊢; omega
      have hzx : max e.addr R.start ≤ e.addr + 7 := by
        simp only [Region.start]; omega
      have hxz : e.addr ≤ max e.addr R.start := Nat.le_max_left _ _
      obtain ⟨pre, b, post, hl, hb1, hb2, hb3, hb4⟩ := chain_locate hch hz1 hz2
      have hbR : b ∈ R.blocks := by rw [hl]; simp
      cases hbf : b.free
      · -- a used block: `e` ends before its payload
        have := hd b hbR hbf
        simp only [Blk.Disjoint, Block.payload, Blk.stop, Block.stop, hdr] at this hb2
        omega
      · have hbs := hfree b hbR hbf
        cases post with
        | nil =>
          have := hb3 rfl
          simp only [Block.stop, Region.sentinel, Region.start, Region.usable, hdr] at this hb2
          omega
        | cons c post' =>
          have hca := hb4 c post' rfl
          have hcR : c ∈ R.blocks := by rw [hl]; simp
          have hadj := h.noadj
          rw [hl] at hadj
          have hcf := (noAdj_neighbours hadj hbf).2 c (by simp)
          have := hd c hcR hcf
          simp only [Blk.Disjoint, Block.payload, Blk.stop, Block.stop, hdr] at this hca hb2
          omega
  · simp only [Region.big, decide_eq_true_eq] at hb
    omega

/-! ## Failure and success -/

theorem State.view_regions (s : State) : s.view.regions = s.regions.map Region.toBlk := rfl
theorem State.view_live (s : State) : s.view.live = s.live := rfl

/-- Under the invariant, once the search finds a class, allocation
succeeds. -/
theorem allocate_isSome_of_search {s : State} (hs : Inv s) {n al c : Nat}
    (hrej : ¬ (n = 0 ∨ (!pow2 al) = true ∨ 2 ^ 30 < n + al))
    (hci : ¬ classes ≤ searchClass (need n al))
    (hsr : s.search (searchClass (need n al)) = some c) :
    (allocate s n al).isSome := by
  obtain ⟨_, _, hne⟩ := search_some hsr
  unfold allocate
  rw [if_neg hrej]
  dsimp only
  rw [if_neg hci, hsr]
  cases hl : s.getList c with
  | nil => exact absurd hl hne
  | cons a rest =>
  simp only [hl]
  have ha : a ∈ s.getList c := by rw [hl]; simp
  obtain ⟨w, hw, hwa, hwf, _⟩ := (hs.lists c a).1 ha
  subst hwa
  obtain ⟨R, hR, hwR⟩ := List.mem_flatMap.1 hw
  obtain ⟨rp, rq, hreg⟩ := List.append_of_mem hR
  obtain ⟨bp, bq, hblk⟩ := List.append_of_mem hwR
  rw [modifyAt_eq (s := s.setList c rest) hs.spans hreg hblk]
  simp [hwf]

/-- Good fit: a failed allocation leaves no free extent of `slack n al`
bytes. -/
theorem allocate_none {s : State} (hs : Inv s) {n al : Nat} (hn : 0 < n) (hal : IsPow2 al)
    (h : allocate s n al = none) : ∀ e, s.view.Free e → e.size < slack n al := by
  intro e ⟨⟨r, hr, hew⟩, hed⟩
  rw [State.view_regions] at hr
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hr
  have hRok := hs.ok R hR
  have hesz : e.size ≤ 2 ^ 30 := by
    have := hRok.len_le
    simp only [Blk.Within, Region.toBlk, Blk.stop, maxRegion] at hew this; omega
  have hneed := need_ge n al
  have hadj := adjust_ge n
  -- the used blocks of R are live, so `e` avoids them
  have hd : ∀ b ∈ R.blocks, b.free = false → e.Disjoint b.payload := by
    intro b hb hbf
    apply hed
    rw [State.view_live]
    apply hs.live.mem_iff.2
    exact List.mem_filterMap.2 ⟨b, List.mem_flatMap.2 ⟨R, hR, hb⟩, by simp [usedOf, hbf]⟩
  by_cases hrej : n = 0 ∨ (!pow2 al) = true ∨ 2 ^ 30 < n + al
  · -- rejected: the request is larger than any region
    have hbig : 2 ^ 30 < n + al := by
      rcases hrej with h0 | hp | hb
      · omega
      · by_cases hle : n + al ≤ 2 ^ 30
        · have := pow2_of_isPow2 hal (by omega)
          simp [this] at hp
        · omega
      · exact hb
    unfold slack need at *
    split <;> omega
  by_cases hci : classes ≤ searchClass (need n al)
  · -- the search class is past the largest class: slack exceeds 2^30
    have h1 := classLow_mono hci
    have h2 := classLow_searchClass_le (need_mod4 (n := n) (pow2_of_isPow2 hal (by
      simp only [not_or, Bool.not_eq_eq_eq_not, Bool.not_true, Nat.not_lt] at hrej; omega)))
    unfold classes at h1
    rw [classLow_768] at h1
    unfold slack; omega
  have hpow : pow2 al = true := by
    simp only [not_or, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hrej
    exact hrej.2.1
  cases hsr : s.search (searchClass (need n al)) with
  | some c =>
    have := allocate_isSome_of_search hs hrej hci hsr
    rw [h] at this; cases this
  | none =>
    -- every free block is in a class below the search class
    have hfree : ∀ b ∈ R.blocks, b.free = true → b.size < classLow (searchClass (need n al)) := by
      intro b hb hbf
      apply lt_classLow_of_insertClass_lt
      apply Nat.not_le.1
      intro hge
      have hball : b ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hR, hb⟩
      have hlt := hs.class_lt hball
      rw [hs.size] at hlt
      have := search_none hsr _ hge hlt
      have hmem := (hs.lists _ b.addr).2 ⟨b, hball, rfl, hbf, rfl⟩
      rw [this] at hmem; simp at hmem
    have hL := le_classLow_searchClass (need_mod4 (n := n) hpow)
    have hL2 := classLow_searchClass_le (need_mod4 (n := n) hpow)
    have := hRok.extent (by omega) hfree hew hd
    unfold slack; omega

/-- The size of the region `tlsf_alloc` asks for, as the laws state it. -/
theorem growSize_eq (n al : Nat) : growSize n al = need n al + need n al / 32 + 64 := rfl

/-- Growing works: after adding a fresh region of `growSize n al` bytes,
allocation succeeds. -/
theorem allocate_addRegion {s : State} (hs : Inv s) {r : Blk} {n al : Nat}
    (hdis : ∀ R ∈ s.regions, r.Disjoint R.toBlk) (hn : 0 < n) (hal : IsPow2 al)
    (hgrow : growSize n al ≤ r.size) (hle : r.size ≤ maxRegion) :
    (allocate (addRegion s r) n al).isSome := by
  have hneed := need_ge n al
  have hadj := adjust_ge n
  have hle' : n + al ≤ 2 ^ 30 := by
    unfold growSize need maxRegion at *; split at hgrow <;> omega
  have hpow : pow2 al = true := pow2_of_isPow2 hal (by omega)
  have hf : s.fresh r = true := fresh_iff.2 ⟨by unfold growSize at hgrow; omega, hle, hdis⟩
  obtain ⟨hs', _⟩ := addRegion_fresh hs hf
  have hp := pad_spec r.addr
  -- the region's block
  let B : Nat := (r.size - pad r.addr) / 8 * 8 - 2 * hdr
  have hB : need n al + need n al / 32 ≤ B := by
    have : r.size - pad r.addr < (r.size - pad r.addr) / 8 * 8 + 8 := by omega
    show _ ≤ (r.size - pad r.addr) / 8 * 8 - 2 * 16
    unfold growSize at hgrow; omega
  have hbig : pad r.addr + 48 ≤ r.size := by unfold growSize at hgrow; omega
  have hb0 : (⟨r.addr + pad r.addr, B, true⟩ : Block) ∈ (addRegion s r).allBlocks := by
    unfold addRegion; rw [if_pos hf]
    simp only [firstBlock, if_pos hbig]
    simp [State.allBlocks, State.push, State.setList]
    exact Or.inl rfl
  have hcls : searchClass (need n al) ≤ insertClass B := by
    apply Nat.not_lt.1; intro hlt
    have := lt_classLow_of_insertClass_lt hlt
    have := classLow_searchClass_le (need_mod4 (n := n) hpow)
    omega
  have hBcl := hs'.class_lt hb0
  rw [hs'.size] at hBcl
  have hrej : ¬ (n = 0 ∨ (!pow2 al) = true ∨ 2 ^ 30 < n + al) := by simp [hpow]; omega
  have hci : ¬ classes ≤ searchClass (need n al) := Nat.not_le.2 (Nat.lt_of_le_of_lt hcls hBcl)
  cases hsr : (addRegion s r).search (searchClass (need n al)) with
  | none =>
    have := search_none hsr _ hcls hBcl
    have hmem := (hs'.lists _ (r.addr + pad r.addr)).2 ⟨_, hb0, rfl, rfl, rfl⟩
    rw [this] at hmem; simp at hmem
  | some c => exact allocate_isSome_of_search hs' hrej hci hsr

end Valloc.Model
