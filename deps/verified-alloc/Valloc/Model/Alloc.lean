import Valloc.Model.Facts

/-!
# Allocation keeps the invariant

`allocate_some`: a successful allocation keeps `Inv`, returns an address
aligned to `al`, and adds exactly one live block of at least `n` bytes.
-/

namespace Valloc.Model

/-- What carving a free block produces. -/
structure CarveOk (s : State) (b : Block) (sz al : Nat) (s₂ : State) (mid : List Block)
    (u : Block) : Prop where
  chain  : Chain b.addr mid b.stop
  sizes  : ∀ x ∈ mid, blockMin ≤ x.size ∧ x.size % 8 = 0
  noadj  : NoAdjFree mid
  used   : mid.filterMap usedOf = [u.payload]
  usz    : sz ≤ u.size
  ualign : (u.addr + hdr) % al = 0
  regions : s₂.regions = s.regions
  live   : s₂.live = s.live
  size   : s₂.lists.size = s.lists.size
  lists  : ∀ c a, a ∈ s₂.getList c ↔ a ∈ s.getList c ∨ FreeIn mid c a
  nodup  : ∀ c, (s₂.getList c).Nodup

theorem freeIn_nil {c a : Nat} : ¬ FreeIn [] c a := by simp [FreeIn]

theorem freeIn_used {x : Block} {c a : Nat} (hx : x.free = false) : FreeIn [x] c a ↔ False := by
  simp [FreeIn, hx]

theorem freeIn_single {x : Block} {c a : Nat} (hx : x.free = true) :
    FreeIn [x] c a ↔ insertClass x.size = c ∧ a = x.addr := by
  simp only [FreeIn, List.mem_singleton]
  constructor
  · rintro ⟨y, rfl, h1, _, h3⟩; exact ⟨h3, h1.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, rfl, h2.symm, hx, h1⟩

theorem freeIn_cons {x : Block} {l : List Block} {c a : Nat} :
    FreeIn (x :: l) c a ↔ FreeIn [x] c a ∨ FreeIn l c a := by
  rw [show x :: l = [x] ++ l from rfl, freeIn_append]

/-- The trailing step. -/
theorem carveTrail_spec {s : State} {r : Block} {sz : Nat}
    (hr8 : r.size % 8 = 0) (hsz8 : sz % 8 = 0) (hsz16 : 16 ≤ sz) (hle : sz ≤ r.size)
    (hsmall : r.size + 32 ≤ 2 ^ 30) (hsize : s.lists.size = classes)
    (hn : ∀ c, (s.getList c).Nodup)
    (hout : ∀ c a, a ∈ s.getList c → a ≤ r.addr ∨ r.stop ≤ a) :
    let y := carveTrail s r sz
    Chain r.addr y.2.1 r.stop ∧ (∀ x ∈ y.2.1, blockMin ≤ x.size ∧ x.size % 8 = 0) ∧
      NoAdjFree y.2.1 ∧ y.2.1.filterMap usedOf = [y.2.2.payload] ∧ sz ≤ y.2.2.size ∧
      y.2.2.addr = r.addr ∧ y.1.regions = s.regions ∧ y.1.live = s.live ∧
      y.1.lists.size = s.lists.size ∧
      (∀ c a, a ∈ y.1.getList c ↔ a ∈ s.getList c ∨ FreeIn y.2.1 c a) ∧
      (∀ c, (y.1.getList c).Nodup) := by
  unfold carveTrail
  split
  · next hsplit =>
    simp only [hdr, blockMin] at hsplit
    have hcls : insertClass (r.size - sz - hdr) < s.lists.size := by
      rw [hsize]; exact insertClass_lt_classes (by simp [hdr]; omega)
    refine ⟨?_, ?_, ?_, ?_, Nat.le_refl _, rfl, rfl, rfl, by simp, ?_, ?_⟩
    · simp [Chain, Block.stop, hdr]; omega
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> simp [blockMin, hdr] <;> omega
    · simp [NoAdjFree]
    · simp [usedOf]
    · intro c a
      rw [push_mem hcls, freeIn_cons, freeIn_used (x := ⟨r.addr, sz, false⟩) rfl,
        freeIn_single (x := ⟨r.addr + hdr + sz, r.size - sz - hdr, true⟩) rfl]
      simp
    · apply push_nodup hcls hn
      intro hmem
      have := hout _ _ hmem
      simp [Block.stop, hdr] at this
      omega
  · refine ⟨?_, ?_, ?_, ?_, hle, rfl, rfl, rfl, rfl, ?_, hn⟩
    · simp [Chain, Block.stop]
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx
      simp [blockMin]; omega
    · simp [NoAdjFree]
    · simp [usedOf, Block.payload]
    · intro c a
      rw [freeIn_used (x := { r with free := false }) rfl]; simp

/-- Carving a free block. -/
theorem carve_spec {s : State} {b : Block} {sz al : Nat} (hal : pow2 al = true)
    (hb : BlockFacts b) (hsz8 : sz % 8 = 0) (hsz16 : 16 ≤ sz)
    (hneed : (if al ≤ 8 then sz else sz + al + 24) ≤ b.size)
    (hsize : s.lists.size = classes) (hn : ∀ c, (s.getList c).Nodup)
    (hout : ∀ c a, a ∈ s.getList c → a < b.addr ∨ b.stop ≤ a) :
    CarveOk s b sz al (carve s b sz al).1 (carve s b sz al).2.1 (carve s b sz al).2.2 := by
  have hbs := hb.small
  have hb8 := hb.addr8
  have hbz := hb.size8
  by_cases h8 : al ≤ 8
  · -- no leading piece
    simp only [h8, if_true] at hneed
    obtain ⟨hch, hsz, hadj, hused, husz, huaddr, hreg, hlive, hsize', hl, hnd⟩ :=
      carveTrail_spec (s := s) (r := b) hbz hsz8 hsz16 hneed (by omega)
        hsize hn (fun c a ha => by have := hout c a ha; omega)
    simp only [carve, carveLead, h8, if_true, List.nil_append]
    refine ⟨hch, hsz, hadj, hused, husz, ?_, hreg, hlive, hsize', hl, hnd⟩
    rw [huaddr]
    have h8a := dvd_eight hal h8
    have : (b.addr + hdr) % 8 = 0 := by simp [hdr]; omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8a (Nat.dvd_of_mod_eq_zero this))
  · -- a leading free piece of `gap - 16` bytes
    simp only [h8, if_false] at hneed
    obtain ⟨hg1, hg2, hg3⟩ := gap_bounds hal (by omega) hb8
    have hal0 := pow2_pos hal
    let l : Block := ⟨b.addr, gap b.addr al - hdr, true⟩
    let rb : Block := ⟨b.addr + gap b.addr al, b.size - gap b.addr al, true⟩
    have hcl : insertClass l.size < s.lists.size := by
      rw [hsize]; exact insertClass_lt_classes (by show gap b.addr al - 16 < 2 ^ 30; omega)
    have hsize1 : (s.push l).lists.size = classes := by simp [hsize]
    have hn1 := push_nodup hcl hn (by
      intro hmem; have := hout _ _ hmem; simp [l, Block.stop, hdr] at this; omega)
    obtain ⟨hch, hsz, hadj, hused, husz, huaddr, hreg, hlive, hsize', hl, hnd⟩ :=
      carveTrail_spec (s := s.push l) (r := rb) (sz := sz)
        (by show (b.size - gap b.addr al) % 8 = 0; omega) hsz8 hsz16
        (by show sz ≤ b.size - gap b.addr al; omega)
        (by show b.size - gap b.addr al + 32 ≤ 2 ^ 30; omega) hsize1 hn1
        (by
          intro c a ha
          rw [push_mem hcl] at ha
          rcases ha with ha | ⟨_, rfl⟩
          · have := hout c a ha
            simp only [rb, Block.stop, hdr] at this ⊢; omega
          · show b.addr ≤ b.addr + gap b.addr al ∨ _; omega)
    simp only [carve, carveLead, h8, if_false]
    refine ⟨?_, ?_, ?_, ?_, husz, ?_, by simpa using hreg, by simpa using hlive,
      by simpa using hsize', ?_, hnd⟩
    · show Chain b.addr ([l] ++ _) b.stop
      rw [chain_append]
      refine ⟨rb.addr, by simp [Chain, l, rb, Block.stop, hdr]; omega, ?_⟩
      have : rb.stop = b.stop := by simp [rb, Block.stop, hdr]; omega
      rw [← this]; exact hch
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_singleton] at hx; subst hx
        simp [blockMin, hdr]; omega
      · exact hsz x hx
    · show NoAdjFree ([l] ++ _)
      rw [noAdjFree_append]
      refine ⟨by simp [NoAdjFree], hadj, ?_⟩
      intro x y _ hy
      -- the trailing step starts with the used block
      unfold carveTrail at hy
      split at hy <;> simp at hy <;> subst hy <;> simp
    · show ([l] ++ _).filterMap usedOf = _
      rw [List.filterMap_append, hused]; simp [usedOf, l]; rfl
    · rw [huaddr]
      exact gap_aligned hal0
    · intro c a
      rw [hl, push_mem hcl, freeIn_append, freeIn_single (x := l) rfl]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h)
      · rintro (h | (⟨h1, h2⟩ | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h

end Valloc.Model

namespace Valloc.Model

/-- A successful allocation keeps the invariant, returns an aligned address
and adds exactly one live block of at least `n` bytes. -/
theorem allocate_some {s : State} {n al p : Nat} {s' : State} (hs : Inv s)
    (h : allocate s n al = some (p, s')) :
    Inv s' ∧ p % al = 0 ∧ ∃ sz, n ≤ sz ∧ s'.live = ⟨p, sz⟩ :: s.live ∧
      s'.regions.map Region.toBlk = s.regions.map Region.toBlk := by
  unfold allocate at h
  split at h
  · cases h
  next hrej =>
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false, Nat.not_lt] at hrej
  obtain ⟨hn0, hal, hle⟩ := hrej
  dsimp only at h
  split at h
  · cases h
  next hci =>
  cases hsr : s.search (searchClass (need n al)) with
  | none => simp [hsr] at h
  | some c =>
  simp only [hsr] at h
  cases hl : s.getList c with
  | nil => simp [hl] at h
  | cons a rest =>
  simp only [hl, Option.map_eq_some_iff] at h
  obtain ⟨⟨s2, u⟩, hm, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rp, R, rq, bp, b, bq, s2', bs, hreg, hblk, hba, hf, hs2⟩ := modifyAt_some hm
  subst hs2
  cases hbf : b.free
  · simp [hbf] at hf
  simp only [hbf, if_true, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  -- the block taken is the head of class list c
  have hreg0 : s.regions = rp ++ R :: rq := hreg
  have hball : b ∈ s.allBlocks := by
    rw [State.allBlocks_split hreg0, hblk]; simp
  have hsp := hs.spans
  have ha : a ∈ s.getList c := by rw [hl]; simp
  obtain ⟨w, hw, hwa, _, hwc⟩ := (hs.lists c a).1 ha
  have hwb : w = b := SpansDisjoint.unique hsp hw hball (hwa.trans hba.symm)
  subst hwb
  have hfacts := hs.facts hball
  obtain ⟨hcge, hclt, _⟩ := search_some hsr
  have hbig : need n al ≤ w.size := by
    have h1 := le_classLow_searchClass (need_mod4 (n := n) hal)
    have h2 := classLow_le_of_le_insertClass (show searchClass (need n al) ≤ insertClass w.size by omega)
    omega
  have hadj0 := (hs.ok R (by simp [hreg0])).noadj
  rw [hblk] at hadj0
  have hnodup_al : (a :: rest).Nodup := hl ▸ hs.nodup c
  -- the class lists once the head is popped
  have hs1mem : ∀ c' a', a' ∈ (s.setList c rest).getList c' ↔
      a' ∈ s.getList c' ∧ ¬ (insertClass w.size = c' ∧ a' = w.addr) := by
    intro c' a'
    rw [State.getList_setList _ _ (by rw [hs.size]; exact hclt)]
    by_cases hcc : c = c'
    · subst hcc
      rw [if_pos rfl, hl]
      have := List.nodup_cons.1 hnodup_al
      constructor
      · intro h1; exact ⟨by simp [h1], fun ⟨_, h3⟩ => this.1 (by rw [h3, hwa] at h1; exact h1)⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with h1 | h1
        · exact absurd ⟨hwc, h1.trans hwa.symm⟩ h2
        · exact h1
    · rw [if_neg hcc]
      constructor
      · intro h1; exact ⟨h1, fun ⟨h2, _⟩ => hcc (hwc.symm.trans h2)⟩
      · exact fun h1 => h1.1
  have hout : ∀ c' a', a' ∈ (s.setList c rest).getList c' → a' < w.addr ∨ w.stop ≤ a' := by
    intro c' a' hm'
    obtain ⟨hm1, hm2⟩ := (hs1mem c' a').1 hm'
    obtain ⟨x, hx, hxa, _, hxc⟩ := (hs.lists c' a').1 hm1
    have hne : x.addr ≠ w.addr := by
      intro he
      have : x = w := SpansDisjoint.unique hsp hx hball he
      subst this
      exact hm2 ⟨hxc, hxa.symm.trans he⟩
    have := SpansDisjoint.disj hsp hx hball hne
    rw [span_disjoint_iff] at this
    simp only [Block.stop, hdr] at this ⊢
    omega
  have hcv := carve_spec (s := s.setList c rest) (b := w) (sz := adjust n) hal hfacts
    (adjust_mod n) (adjust_ge n).1 (by unfold need at hbig; exact hbig)
    (by simp [hs.size]) (by
      intro c'
      rw [State.getList_setList _ _ (by rw [hs.size]; exact hclt)]
      split
      · exact (List.nodup_cons.1 hnodup_al).2
      · exact hs.nodup c') hout
  -- the replacement
  let C := carve (s.setList c rest) w (adjust n) al
  let r : Replaces s ⟨rp ++ { R with blocks := bp ++ C.2.1 ++ bq } :: rq, C.1.lists,
      C.2.2.payload :: s.live⟩ [w] C.2.1 :=
    ⟨rp, rq, R, bp, bq, hreg0, by rw [hblk]; simp, rfl⟩
  refine ⟨?_, ?_, ⟨_, Nat.le_trans (adjust_ge n).2.1 hcv.usz, rfl, ?_⟩⟩
  · apply hs.replace r (by simp) ⟨w.addr, w.stop, by simp [Chain], hcv.chain⟩ hcv.sizes
    · have hp : NoAdjFree bp := noAdjFree_left hadj0
      have hq : NoAdjFree bq := noAdjFree_right (l₁ := [w]) (noAdjFree_right (l₁ := bp) hadj0)
      exact noAdj_replace hp hq hcv.noadj (noAdj_neighbours hadj0 hbf).1
        (noAdj_neighbours hadj0 hbf).2
    · show (carve (s.setList c rest) w (adjust n) al).1.lists.size = classes
      simp [hcv.size, hs.size]
    · intro c' a'
      show a' ∈ (carve (s.setList c rest) w (adjust n) al).1.getList c' ↔ _
      rw [hcv.lists, hs1mem, freeIn_single hbf]
    · exact hcv.nodup
    · show (_ :: s.live).Perm _
      have hl0 := hs.live
      rw [r.allBlocks] at hl0
      rw [List.filterMap_append, List.filterMap_append, hcv.used]
      rw [List.filterMap_append, List.filterMap_append] at hl0
      simp only [usedOf, hbf, if_true, List.filterMap_cons, List.filterMap_nil,
        List.append_nil] at hl0
      rw [List.append_assoc, List.singleton_append]
      exact (List.Perm.cons _ hl0).trans List.perm_middle.symm
  · exact hcv.ualign
  · show (rp ++ _ :: rq).map Region.toBlk = _
    rw [hreg0]; simp [Region.toBlk]

end Valloc.Model
