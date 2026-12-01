import Valloc.Refine.Frame

/-!
# `tlsf_free` refines `release`

Through `tlsf_merge_prev` (the model's `mergePrev`), `tlsf_merge_next`
(`mergeNext`) and `tlsf_insert` (`push`).
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_merge_prev : P.find "tlsf_merge_prev" = some fMergePrev := by rfl
theorem find_merge_next : P.find "tlsf_merge_next" = some fMergeNext := by rfl
theorem find_free : P.find "tlsf_free" = some fFree := by rfl

/-- Merging with a free predecessor: no merge when the predecessor is
used or absent. -/
theorem merge_prev_none {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {x : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hpf : prevFreeOf bp.getLast? = false) :
    callStmt P X (n + 4) "tlsf_merge_prev" [.obj hid, pt st loc x.addr] st = .ok (pt st loc x.addr, st) := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hwx := hr.words' hs hRmem (y := x) (by simp [hblk])
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, by simp [hblk]⟩
  have hxfacts := hs.facts hxall
  obtain ⟨hH, _⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hx8, _⟩ := hH
  simp only [lastOr, Option.or_none] at hx8
  rw [hpf] at hx8
  have hfl : flags x false = 1 := by simp [flags, hxf]
  rw [hfl] at hx8
  have := hwx.w8; have := hwx.l8; have := hwx.base
  have h4 : x.size % 4 = 0 := by have := hxfacts.size8; omega
  have hlt : x.size < 2 ^ 64 := by have := hxfacts.small; omega
  apply callStmt_ok_res find_merge_prev rfl _ rfl
  all_goals (try simp only [fMergePrev])
  all_goals cunfold
  all_goals (try simp only [seqs, when])
  crun

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- Lists of a shape: their members are spaced and valid words. -/
theorem Rep.list_words {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {c : Nat} : ∀ x ∈ s.getList c, WordsOk st loc x := by
  intro x hx
  obtain ⟨z, hz, hza, _⟩ := hs.listed c x hx
  subst hza
  obtain ⟨R, hR, hzR⟩ := List.mem_flatMap.1 hz
  exact hr.words' hs hR hzR

/-- Merging with a free predecessor `q`. -/
theorem merge_prev_some {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {q x : Block} {pre post : List Nat}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ q :: x :: bq) (hbig : R.big = true)
    (hxf : x.free = true) (hqf : q.free = true) (hxl : ∀ c, x.addr ∉ s.getList c)
    (hpq : prevFreeOf bp.getLast? = false)
    (hqL : s.getList (insertClass q.size) = pre ++ q.addr :: post) (hd : st.Disjoint) :
    ∃ st', callStmt P X (n + 4) "tlsf_merge_prev" [.obj hid, pt st loc x.addr] st =
        .ok (pt st loc q.addr, st') ∧ st'.regions = st.regions ∧
      Rep st' hid loc { s.unlink q with regions := rp ++ { R with blocks :=
        bp ++ ⟨q.addr, q.size + 16 + x.size, true⟩ :: bq } :: rq } ∧
      Shape { s.unlink q with regions := rp ++ { R with blocks :=
        bp ++ ⟨q.addr, q.size + 16 + x.size, true⟩ :: bq } :: rq } ∧
      (∀ c, q.addr ∉ (s.unlink q).getList c) ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hxmem : x ∈ R.blocks := by simp [hblk]
  have hqmem : q ∈ R.blocks := by simp [hblk]
  have hxall : x ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hxmem⟩
  have hqall : q ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hqmem⟩
  have hwx := hr.words' hs hRmem hxmem
  have hwq := hr.words' hs hRmem hqmem
  have hxF := hs.facts hxall
  have hqF := hs.facts hqall
  have hqc : insertClass q.size < classes := insertClass_lt_classes (by have := hqF.small; omega)
  -- header words
  obtain ⟨hH, _⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, hq0, hq8, hx0, hx8, _⟩ := hH
  simp only [lastOr, Option.or_none, hpq, Option.map_some, pto_some, prevFreeOf_some, hqf] at hq8 hx0 hx8
  have hfq : flags q false = 1 := by simp [flags, hqf]
  have hfx : flags x true = 3 := by simp [flags, hxf]
  rw [hfq] at hq8
  rw [hfx] at hx8
  -- unlink q
  have hqmemL : q.addr ∈ s.getList (insertClass q.size) := by rw [hqL]; simp
  have hnd := hs.nodup (insertClass q.size)
  obtain ⟨st₁, hrem, hreg₁, hw₁, ho₁, hlok₁, hctl₁⟩ :=
    remove_spec (X := X) (n := n) (st := st) (hid := hid) (loc := loc) (L := s.getList) (b := q.addr)
      (s := q.size) (f := 1) hq8 (by have := hqF.size8; omega) (by omega) (by have := hqF.small; omega)
      hqL hnd (fun a ha b hb hab => hs.list_spaced ha hb hab) hd hr.ctl (hr.lst _ hqc)
      (hr.list_words hs)
  -- the words the absorb reads are header words, unchanged by the unlink
  have hlinkfar : ∀ a, (∃ y ∈ R.blocks, a = y.addr ∨ a = y.addr + 8) → st₁.word a = st.word a := by
    intro a ⟨y, hy, ha⟩
    have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hy⟩
    apply hw₁
    · intro z hz
      have hzm : z ∈ s.getList (insertClass q.size) := by
        rw [hqL]; exact List.mem_append_left _ (List.mem_of_getLast? hz)
      obtain ⟨w, hw, hwa, _⟩ := hs.listed _ z hzm
      subst hwa
      have := (hs.link_ne_hdr hw hRmem hbig).1 y hy 16 (by simp)
      rcases ha with rfl | rfl
      · exact fun e => this 0 (by simp) (by simpa using e.symm)
      · exact fun e => this 8 (by simp) e.symm
    · intro z hz
      have hzm : z ∈ s.getList (insertClass q.size) := by rw [hqL]; simp [List.mem_of_mem_head? hz]
      obtain ⟨w, hw, hwa, _⟩ := hs.listed _ z hzm
      subst hwa
      have := (hs.link_ne_hdr hw hRmem hbig).1 y hy 24 (by simp)
      rcases ha with rfl | rfl
      · exact fun e => this 0 (by simp) (by simpa using e.symm)
      · exact fun e => this 8 (by simp) e.symm
  have hq8₁ : st₁.word (q.addr + 8) = .int .w64 (q.size + 1) := by
    rw [hlinkfar _ ⟨q, hqmem, Or.inr rfl⟩]; exact hq8
  have hx8₁ : st₁.word (x.addr + 8) = .int .w64 (x.size + 3) := by
    rw [hlinkfar _ ⟨x, hxmem, Or.inr rfl⟩]; exact hx8
  have hwq₁ := hwq.congr hreg₁
  have hwx₁ := hwx.congr hreg₁
  have hx4 : x.size % 4 = 0 := by have := hxF.size8; omega
  have hq4 : q.size % 4 = 0 := by have := hqF.size8; omega
  have hxlt : x.size < 2 ^ 20 * 2 ^ 10 := by have := hxF.small; omega
  have hqlt : q.size < 2 ^ 20 * 2 ^ 10 := by have := hqF.small; omega
  -- q's next header is x's
  have hqx : q.addr + 16 + q.size = x.addr := by
    obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
    rw [hblk, chain_append] at hch
    obtain ⟨_, _, h2⟩ := hch
    have := h2.2.1; simp only [Block.stop, Model.hdr] at this; omega
  have := hwx.w0; have := hwx.w8; have := hwx.l8; have := hwx.base
  have := hwq₁.w0; have := hwq₁.w8; have := hwq₁.l8; have := hwq₁.base
  -- x's next header
  obtain ⟨hxs0, hxs8, hlxs, hlxs8, hbxs⟩ := hr.stop_ok hs hRmem hxmem
  obtain ⟨_, _, hlqs, _, _⟩ := hr.stop_ok hs hRmem hqmem
  simp only [Block.stop, Model.hdr] at hxs0 hxs8 hlxs hlxs8 hbxs hlqs
  rw [hqx] at hlqs
  have hlxq : loc (x.addr + 16 + x.size) = loc q.addr := hlxs.trans hlqs
  have hbxq : st.baseOf (loc q.addr) ≤ x.addr + 16 + x.size := by rw [← hlqs]; exact hbxs
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · apply callStmt_ok_res find_merge_prev rfl _ rfl
    all_goals (try simp only [fMergePrev])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · simp only [St.write_regions, hreg₁]
  · have hsize : insertClass q.size < s.lists.size := by rw [hs.size]; exact hqc
    have hr₁ := hr.after_unlink hs hqc hqL hreg₁ hw₁ hlok₁ hctl₁
    have hql₁ : ∀ c, q.addr ∉ (s.unlink q).getList c := by
      intro c hc
      rw [State.getList_unlink _ _ _ hsize] at hc
      split at hc
      · rename_i e; subst e; exact ((List.Nodup.mem_erase_iff hnd).1 hc).1 rfl
      · rename_i e; exact e (hs.addr_one_list hqmemL hc)
    have hxl₁ : ∀ c, x.addr ∉ (s.unlink q).getList c := by
      intro c hc
      rw [State.getList_unlink _ _ _ hsize] at hc
      split at hc
      · exact hxl _ (List.mem_of_mem_erase hc)
      · exact hxl _ hc
    have hA := hr₁.absorb (hs.unlink q hqc) (p := q) (q := x) hreg hblk hbig hqf hxf hql₁ hxl₁
    rw [hpq, hfq, pt_congr hreg₁] at hA
    simp only [Block.stop, Model.hdr] at hA
    rw [show q.size + x.size + 16 + 1 = q.size + 16 + x.size + 1 by omega,
      show q.addr + (16 + (q.size + x.size + 16)) + 0 = x.addr + 16 + x.size by omega]
    refine ⟨hA, (hs.unlink q hqc).absorb hreg hblk hql₁ hxl₁, hql₁, ?_, ?_⟩
    · intro a ha
      have hcq := hs.used_clear ha hqall hqf
      have hcx := hs.used_clear ha hxall hxf
      have hn := fun {c z} (hz : z ∈ s.getList c) => hs.used_notLink ha hz
      simp only [Block.stop, Model.hdr] at hcq hcx
      simp only [St.write_word]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hw₁ a (fun z hz => (hn (show z ∈ s.getList (insertClass q.size) by
          rw [hqL]; exact List.mem_append_left _ (List.mem_of_getLast? hz))).1)
        (fun z hz => (hn (show z ∈ s.getList (insertClass q.size) by
          rw [hqL]; simp [List.mem_of_mem_head? hz])).2)
    · intro id f i h
      exact ho₁ id f i h

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- Merging with a free successor: no merge when the next header is the
sentinel's or a used block's. -/
theorem merge_next_none {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {m : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ m :: bq) (hbig : R.big = true)
    (hmf : m.free = true) (hno : ∀ y qs, bq = y :: qs → y.free = false) :
    callStmt P X (n + 4) "tlsf_merge_next" [.obj hid, pt st loc m.addr] st = .ok (.unit, st) := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hmmem : m ∈ R.blocks := by simp [hblk]
  have hmall : m ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hmmem⟩
  have hmF := hs.facts hmall
  have hwm := hr.words' hs hRmem hmmem
  obtain ⟨hH, hS⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hm8, hrest⟩ := hH
  have hfm : flags m (prevFreeOf (lastOr none bp)) < 4 := by
    simp only [flags]; split <;> split <;> omega
  have := hwm.w8; have := hwm.l8; have := hwm.base
  have hm4 : m.size % 4 = 0 := by have := hmF.size8; omega
  have hmlt : m.size < 2 ^ 20 * 2 ^ 10 := by have := hmF.small; omega
  obtain ⟨hs0, hs8, hls, hls8, hbs⟩ := hr.stop_ok hs hRmem hmmem
  simp only [Block.stop, Model.hdr] at hs0 hs8 hls hls8 hbs
  obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
  rw [hblk, chain_append] at hch
  obtain ⟨_, _, hch2⟩ := hch
  have hstop := hch2.2
  simp only [Block.stop, Model.hdr] at hstop
  cases bq with
  | nil =>
    -- the next header is the sentinel's: size 0
    simp only [Chain] at hstop
    rw [hblk] at hS
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      SOk, Option.map_some, prevFreeOf_some, hmf] at hS
    have hT : st.word (m.addr + 16 + m.size + 8) = .int .w64 (0 + 2) := by
      rw [hstop]; rw [hS.2]; simp
    have hTh : HdrOk st loc (m.addr + 16 + m.size) :=
      ⟨by rw [hls]; exact hbs, hs8, hls8.trans hls.symm⟩
    apply callStmt_ok_void find_merge_next rfl _ rfl
    all_goals (try simp only [fMergeNext])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  | cons y qs =>
    -- the next header is a used block's
    have hyf := hno y qs rfl
    have hymem : y ∈ R.blocks := by simp [hblk]
    have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hymem⟩
    have hyF := hs.facts hyall
    have hwy := hr.words' hs hRmem hymem
    simp only [Chain] at hstop
    obtain ⟨hya, _⟩ := hstop
    obtain ⟨_, hy8, _⟩ := hrest
    simp only [prevFreeOf_some, hmf, flags, hyf] at hy8
    rw [hya] at hy8 hwy
    have hy8' : st.word (m.addr + 16 + m.size + 8) = .int .w64 (y.size + 2) := by simpa using hy8
    clear hy8
    have hy4 : y.size % 4 = 0 := by have := hyF.size8; omega
    have hylt : y.size < 2 ^ 20 * 2 ^ 10 := by have := hyF.small; omega
    have hy16 : 16 ≤ y.size := hyF.min
    apply callStmt_ok_void find_merge_next rfl _ rfl
    all_goals (try simp only [fMergeNext])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- Merging with a free successor `y`: unlink it, then absorb it. -/
theorem merge_next_some {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp qs : List Block} {m y : Block} {pre post : List Nat}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ m :: y :: qs) (hbig : R.big = true)
    (hmf : m.free = true) (hyf : y.free = true) (hml : ∀ c, m.addr ∉ s.getList c)
    (hpf : prevFreeOf bp.getLast? = false)
    (hyL : s.getList (insertClass y.size) = pre ++ y.addr :: post) (hd : st.Disjoint) :
    ∃ st', callStmt P X (n + 4) "tlsf_merge_next" [.obj hid, pt st loc m.addr] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧ Rep st' hid loc { s.unlink y with regions := rp ++ { R with blocks :=
        bp ++ ⟨m.addr, m.size + 16 + y.size, true⟩ :: qs } :: rq } ∧
      Shape { s.unlink y with regions := rp ++ { R with blocks :=
        bp ++ ⟨m.addr, m.size + 16 + y.size, true⟩ :: qs } :: rq } ∧
      (∀ c, m.addr ∉ (s.unlink y).getList c) ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hmmem : m ∈ R.blocks := by simp [hblk]
  have hymem : y ∈ R.blocks := by simp [hblk]
  have hmall : m ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hmmem⟩
  have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hymem⟩
  have hwm := hr.words' hs hRmem hmmem
  have hwy := hr.words' hs hRmem hymem
  have hmF := hs.facts hmall
  have hyF := hs.facts hyall
  have hyc : insertClass y.size < classes := insertClass_lt_classes (by have := hyF.small; omega)
  -- header words
  obtain ⟨hH, _⟩ := hr.hdr R hRmem hbig
  rw [hblk, HOk_append] at hH
  obtain ⟨_, _, hm8, _, hy8, _⟩ := hH
  simp only [lastOr, Option.or_none, hpf, prevFreeOf_some, hmf] at hm8 hy8
  have hfm : flags m false = 1 := by simp [flags, hmf]
  have hfy : flags y true = 3 := by simp [flags, hyf]
  rw [hfm] at hm8
  rw [hfy] at hy8
  -- y follows m
  have hya : y.addr = m.addr + (16 + m.size) := by
    obtain ⟨_, hch⟩ := (hs.ok R hRmem).shape hbig
    rw [hblk, chain_append] at hch
    obtain ⟨_, _, h2⟩ := hch
    have := h2.2.1; simp only [Block.stop, Model.hdr] at this; omega
  -- unlink y
  have hymemL : y.addr ∈ s.getList (insertClass y.size) := by rw [hyL]; simp
  have hnd := hs.nodup (insertClass y.size)
  have hyL' := hyL
  rw [hya] at hyL' hy8
  obtain ⟨st₁, hrem, hreg₁, hw₁, ho₁, hlok₁, hctl₁⟩ :=
    remove_spec (X := X) (n := n) (st := st) (hid := hid) (loc := loc) (L := s.getList)
      (b := m.addr + (16 + m.size)) (s := y.size) (f := 3) hy8 (by have := hyF.size8; omega) (by omega)
      (by have := hyF.small; omega) hyL' hnd
      (fun a ha b hb hab => hs.list_spaced ha hb hab) hd hr.ctl (hr.lst _ hyc) (hr.list_words hs)
  -- the words the absorb reads are header words, unchanged by the unlink
  have hlinkfar : ∀ a, (∃ z ∈ R.blocks, a = z.addr ∨ a = z.addr + 8) → st₁.word a = st.word a := by
    intro a ⟨z', hz', ha⟩
    apply hw₁
    · intro z hz
      have hzm : z ∈ s.getList (insertClass y.size) := by
        rw [hyL]; exact List.mem_append_left _ (List.mem_of_getLast? hz)
      obtain ⟨w, hw, hwa, _⟩ := hs.listed _ z hzm
      subst hwa
      have := (hs.link_ne_hdr hw hRmem hbig).1 z' hz' 16 (by simp)
      rcases ha with rfl | rfl
      · exact fun e => this 0 (by simp) (by simpa using e.symm)
      · exact fun e => this 8 (by simp) e.symm
    · intro z hz
      have hzm : z ∈ s.getList (insertClass y.size) := by rw [hyL]; simp [List.mem_of_mem_head? hz]
      obtain ⟨w, hw, hwa, _⟩ := hs.listed _ z hzm
      subst hwa
      have := (hs.link_ne_hdr hw hRmem hbig).1 z' hz' 24 (by simp)
      rcases ha with rfl | rfl
      · exact fun e => this 0 (by simp) (by simpa using e.symm)
      · exact fun e => this 8 (by simp) e.symm
  have hm8₁ : st₁.word (m.addr + 8) = .int .w64 (m.size + 1) := by
    rw [hlinkfar _ ⟨m, hmmem, Or.inr rfl⟩]; exact hm8
  have hy8₁ : st₁.word (m.addr + (16 + m.size) + 8) = .int .w64 (y.size + 3) := by
    rw [hlinkfar _ ⟨y, hymem, Or.inr (by rw [hya])⟩]; exact hy8
  have hwm₁ := hwm.congr hreg₁
  have hwy₁ := hwy.congr hreg₁
  rw [hya] at hwy hwy₁
  have hm4 : m.size % 4 = 0 := by have := hmF.size8; omega
  have hy4 : y.size % 4 = 0 := by have := hyF.size8; omega
  have hmlt : m.size < 2 ^ 20 * 2 ^ 10 := by have := hmF.small; omega
  have hylt : y.size < 2 ^ 20 * 2 ^ 10 := by have := hyF.small; omega
  have hy16 : 16 ≤ y.size := hyF.min
  -- y's next header
  obtain ⟨_, _, hlys, _, hbys⟩ := hr.stop_ok hs hRmem hymem
  obtain ⟨_, _, hlms, _, _⟩ := hr.stop_ok hs hRmem hmmem
  have hys := hr.stop_ok hs hRmem hymem
  simp only [Block.stop, Model.hdr] at hlys hbys hlms hys
  rw [hya] at hlys hbys hys
  have hlyq : loc (m.addr + (16 + m.size) + 16 + y.size) = loc m.addr := by
    rw [hlys]; simpa [Nat.add_assoc] using hlms
  have hbym : st.baseOf (loc m.addr) ≤ m.addr + (16 + m.size) + 16 + y.size := by
    rw [← hlms]; simpa [Nat.add_assoc] using hbys
  have hys0 := hys.1
  have := hwm.w8; have := hwm.l8; have := hwm.base; have := hwy.w0
  have := hwm₁.w8; have := hwm₁.l8; have := hwm₁.base
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · apply callStmt_ok_void find_merge_next rfl _ rfl
    all_goals (try simp only [fMergeNext])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · simp only [St.write_regions, hreg₁]
  · have hsize : insertClass y.size < s.lists.size := by rw [hs.size]; exact hyc
    have hr₁ := hr.after_unlink hs hyc hyL hreg₁ hw₁ hlok₁ hctl₁
    have hyl₁ : ∀ c, y.addr ∉ (s.unlink y).getList c := by
      intro c hc
      rw [State.getList_unlink _ _ _ hsize] at hc
      split at hc
      · rename_i e; subst e; exact ((List.Nodup.mem_erase_iff hnd).1 hc).1 rfl
      · rename_i e; exact e (hs.addr_one_list hymemL hc)
    have hml₁ : ∀ c, m.addr ∉ (s.unlink y).getList c := by
      intro c hc
      rw [State.getList_unlink _ _ _ hsize] at hc
      split at hc
      · exact hml _ (List.mem_of_mem_erase hc)
      · exact hml _ hc
    have hA := hr₁.absorb (hs.unlink y hyc) (p := m) (q := y) hreg hblk hbig hmf hyf hml₁ hyl₁
    rw [hpf, hfm, pt_congr hreg₁] at hA
    simp only [Block.stop, Model.hdr] at hA
    rw [show m.size + y.size + 16 + 1 = m.size + 16 + y.size + 1 by omega,
      show m.addr + (16 + (m.size + y.size + 16)) + 0 = y.addr + 16 + y.size by omega]
    refine ⟨hA, (hs.unlink y hyc).absorb hreg hblk hml₁ hyl₁, hml₁, ?_, ?_⟩
    · intro a ha
      have hcm := hs.used_clear ha hmall hmf
      have hcy := hs.used_clear ha hyall hyf
      have hn := fun {c z} (hz : z ∈ s.getList c) => hs.used_notLink ha hz
      simp only [Block.stop, Model.hdr] at hcm hcy
      simp only [St.write_word]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hw₁ a (fun z hz => (hn (show z ∈ s.getList (insertClass y.size) by
          rw [hyL]; exact List.mem_append_left _ (List.mem_of_getLast? hz))).1)
        (fun z hz => (hn (show z ∈ s.getList (insertClass y.size) by
          rw [hyL]; simp [List.mem_of_mem_head? hz])).2)
    · intro id f i h
      exact ho₁ id f i h

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_mark_free : P.find "tlsf_mark_free" = some fMarkFree := by rfl

theorem flags_or_prev (y : Block) : flags y false ||| 2 = flags y true := by
  unfold flags; cases y.free <;> rfl

theorem flags_or_free {b : Block} (hb : b.free = false) (pf : Bool) :
    flags b pf ||| 1 = flags { b with free := true } pf := by
  unfold flags; rw [hb]; cases pf <;> simp

theorem flags_lt (b : Block) (pf : Bool) : flags b pf < 4 := by
  unfold flags; split <;> split <;> omega

/-- `tlsf_mark_free` on a used block: the words `Rep.flip` describes. -/
theorem mark_free_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {b : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ b :: bq) (hbig : R.big = true)
    (hbu : b.free = false) :
    callStmt P X (n + 4) "tlsf_mark_free" [pt st loc b.addr] st = .ok (.unit,
      (st.write (b.stop + 8) (.int .w64 (nextWord bq true))).write (b.addr + 8)
        (.int .w64 (b.size + flags { b with free := true } (prevFreeOf bp.getLast?)))) := by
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
  -- the next header word, as size plus flags
  obtain ⟨S, F, hN, hS4, hF4, hSlt, hNW⟩ : ∃ S F, st.word (b.addr + 16 + b.size + 8) = .int .w64 (S + F) ∧
      S % 4 = 0 ∧ F < 4 ∧ S < 2 ^ 64 ∧ S + (F ||| 2) = nextWord bq true := by
    cases bq with
    | nil =>
      simp only [Chain] at hstop
      rw [hblk] at hS
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, SOk, Option.map_some,
        prevFreeOf_some, hbu] at hS
      refine ⟨0, 0, ?_, rfl, by omega, by omega, rfl⟩
      rw [hstop, hS.2]; rfl
    | cons y qs =>
      simp only [Chain] at hstop
      obtain ⟨hya, _⟩ := hstop
      obtain ⟨_, hy8, _⟩ := hrest
      simp only [prevFreeOf_some, hbu] at hy8
      have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, by simp [hblk]⟩
      have hyF := hs.facts hyall
      refine ⟨y.size, flags y false, by rw [← hya]; exact hy8, by have := hyF.size8; omega,
        flags_lt _ _, by have := hyF.small; omega, by simp only [nextWord]; rw [flags_or_prev]⟩
  have hl88 : loc (b.addr + 16 + b.size + 8) = loc (b.addr + 16 + b.size) := hls8.trans hls.symm
  rw [show b.stop + 8 = b.addr + (16 + b.size) + 8 by simp [Block.stop, Model.hdr]; omega, ← hNW,
    ← flags_or_free hbu]
  apply callStmt_ok_void find_mark_free rfl _ rfl
  all_goals (try simp only [fMarkFree])
  all_goals cunfold
  all_goals (try simp only [seqs, when])
  crun
  all_goals try cside

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- States with the same regions and lists have the same shape. -/
theorem Shape.congr {s s' : State} (hs : Shape s) (hreg : s'.regions = s.regions)
    (hl : s'.lists = s.lists) : Shape s' := by
  have hg : s'.getList = s.getList := by funext c; simp [State.getList, hl]
  have ha : s'.allBlocks = s.allBlocks := by simp [State.allBlocks, hreg]
  exact ⟨by rw [hl]; exact hs.size, by rw [hreg]; exact hs.ok, by rw [hreg]; exact hs.disjoint,
    by rw [ha]; exact hs.spans, by rw [hg, ha]; exact hs.listed, by rw [hg]; exact hs.nodup⟩

/-- A used block is on no free list. -/
theorem _root_.Valloc.Model.Inv.not_listed {s : State} (hs : Inv s) {b : Block} (hb : b ∈ s.allBlocks) (hbu : b.free = false) :
    ∀ c, b.addr ∉ s.getList c := by
  intro c hc
  obtain ⟨z, hz, hza, hzf, _⟩ := (hs.lists c b.addr).1 hc
  have := SpansDisjoint.unique hs.spans hz hb hza
  subst this; rw [hzf] at hbu; cases hbu

/-- A free block is on its class's list. -/
theorem _root_.Valloc.Model.Inv.listed {s : State} (hs : Inv s) {b : Block} (hb : b ∈ s.allBlocks) (hbf : b.free = true) :
    ∃ pre post, s.getList (insertClass b.size) = pre ++ b.addr :: post :=
  List.append_of_mem ((hs.lists _ b.addr).2 ⟨b, hb, rfl, hbf, rfl⟩)

/-- `tlsf_free`, first part: mark the block free and merge it with a free
predecessor. The C state then represents `mergePrev`'s result with the
region's blocks updated. -/
theorem free_prev {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {b : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ b :: bq) (hbig : R.big = true)
    (hbu : b.free = false) :
    ∃ st₁ st₂, callStmt P X (n + 4) "tlsf_mark_free" [pt st loc b.addr] st = .ok (.unit, st₁) ∧
      callStmt P X (n + 4) "tlsf_merge_prev" [.obj hid, pt st loc b.addr] st₁ =
        .ok (pt st loc (mergePrev s bp b).2.2.addr, st₂) ∧
      st₁.regions = st.regions ∧ st₂.regions = st.regions ∧
      Rep st₂ hid loc { (mergePrev s bp b).1 with regions :=
        rp ++ { R with blocks := (mergePrev s bp b).2.1 ++ (mergePrev s bp b).2.2 :: bq } :: rq } ∧
      Shape { (mergePrev s bp b).1 with regions :=
        rp ++ { R with blocks := (mergePrev s bp b).2.1 ++ (mergePrev s bp b).2.2 :: bq } :: rq } ∧
      (∀ c, (mergePrev s bp b).2.2.addr ∉ (mergePrev s bp b).1.getList c) ∧
      (mergePrev s bp b).2.2.free = true ∧ prevFreeOf (mergePrev s bp b).2.1.getLast? = false ∧
      (∀ y ∈ bq, ∀ c, y.addr ∈ s.getList c → y.addr ∈ (mergePrev s bp b).1.getList c) ∧
      (∀ a, UsedPayloadBut s b.addr a → st₂.word a = st.word a) ∧ ObjFrame hid st st₂ := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hRok := hs.ok R hRmem
  have hbmem : b ∈ R.blocks := by simp [hblk]
  have hball : b ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hbmem⟩
  have hnl := hs.not_listed hball hbu
  have hshape := hs.shape
  have hmark := mark_free_spec (X := X) (n := n) hr hshape hreg hblk hbig hbu
  have hr₁ := hr.flip hshape hreg hblk hbig hnl true
  have hs₁ := hshape.flip hreg hblk hnl true
  generalize hst₁ : (st.write (b.stop + 8) (.int .w64 (nextWord bq true))).write (b.addr + 8)
    (.int .w64 (b.size + flags { b with free := true } (prevFreeOf bp.getLast?))) = st₁ at hmark hr₁
  have hreg₁ : st₁.regions = st.regions := by rw [← hst₁]; simp [St.write_regions]
  have hfr₁ : ∀ a, UsedPayloadBut s b.addr a → st₁.word a = st.word a := by
    intro a ha
    have hc := hshape.usedBut_clear ha hball rfl
    simp only [Block.stop, Model.hdr] at hc
    rw [← hst₁]; wsimp
  have hof₁ : ObjFrame hid st st₁ := ObjFrame.of_eq (by rw [← hst₁]; rfl)
  have hadj := hRok.noadj
  rw [hblk] at hadj
  have hbpadj : NoAdjFree bp := noAdjFree_left hadj
  obtain ⟨old, hbp, hl1, hc⟩ := mergePrev_spec (s := s) (b := b) hbpadj
  generalize mergePrev s bp b = x at hbp hl1 hc ⊢
  have hpf : prevFreeOf x.2.1.getLast? = false := by
    cases h : x.2.1.getLast? with
    | none => rfl
    | some y => exact hl1 y h
  rcases hc with ⟨hold, hm, hx1⟩ | ⟨q, hold, hqf, hm, hx1⟩
  · -- no merge
    subst hold
    rw [List.append_nil] at hbp
    subst hbp
    have hnone := merge_prev_none (X := X) (n := n) hr₁ hs₁ (rp := rp) (rq := rq)
      (R := { R with blocks := x.2.1 ++ { b with free := true } :: bq }) (bp := x.2.1) (bq := bq)
      (x := { b with free := true }) rfl rfl (by simpa using hbig) rfl hpf
    rw [pt_congr hreg₁] at hnone
    refine ⟨st₁, st₁, hmark, ?_, hreg₁, hreg₁, ?_⟩
    · rw [hm]; exact hnone
    · rw [hm, hx1]; exact ⟨hr₁, hs₁, hnl, rfl, hpf, fun _ _ _ h => h, hfr₁, hof₁⟩
  · -- merge with q
    subst hold
    subst hbp
    have hqmem : q ∈ R.blocks := by simp [hblk]
    have hqall : q ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hqmem⟩
    obtain ⟨pre, post, hqL⟩ := hs.listed hqall hqf
    obtain ⟨st₂, hcall, hreg₂, hr₂, hs₂, hql₂, hfr₂, hof₂⟩ := merge_prev_some (X := X) (n := n) hr₁ hs₁ (rp := rp) (rq := rq)
      (R := { R with blocks := x.2.1 ++ [q] ++ { b with free := true } :: bq }) (bp := x.2.1) (bq := bq)
      (q := q) (x := { b with free := true }) (pre := pre) (post := post) rfl (by simp)
      (by simpa using hbig) rfl hqf (fun c => hnl c) hpf hqL hr₁.disj
    rw [pt_congr hreg₁, pt_congr hreg₁] at hcall
    refine ⟨st₁, st₂, hmark, ?_, hreg₁, hreg₂.trans hreg₁, ?_⟩
    · rw [hm]; exact hcall
    · rw [hm, hx1]
      -- q lies before b, so it is not one of the blocks after b
      have hqy : ∀ y ∈ bq, q.addr < y.addr := by
        obtain ⟨_, hch⟩ := hRok.shape hbig
        rw [hblk, chain_append] at hch
        obtain ⟨mm, hch1, hch2⟩ := hch
        have h1 := (chain_bounds hch1 q (by simp)).2
        intro y hy
        have h2 := (chain_bounds hch2.2 y hy).1
        have h3 := hch2.1
        simp only [Block.stop, Model.hdr] at h1 h2
        omega
      have hsize : insertClass q.size < s.lists.size := by
        rw [hs.size]; exact insertClass_lt_classes (by have := (hs.shape.facts hqall).small; omega)
      refine ⟨hr₂.state_congr (by simp [Model.hdr]) rfl, hs₂.congr (by simp [Model.hdr]) rfl, hql₂,
        rfl, hpf, ?_, ?_, hof₁.trans hof₂⟩
      rotate_left
      · intro a ha
        let rr : Replaces s { s with regions := rp ++ { R with blocks :=
            x.2.1 ++ [q] ++ { b with free := true } :: bq } :: rq } [b] [{ b with free := true }] :=
          ⟨rp, rq, R, x.2.1 ++ [q], bq, hreg, by rw [hblk]; simp, by simp⟩
        rw [hfr₂ a (UsedPayloadBut.replace rr (by simp) ha), hfr₁ a ha]
      intro y hy c hc
      rw [State.getList_unlink _ _ _ hsize]
      split
      · rename_i e; subst e
        exact (List.mem_erase_of_ne (Nat.ne_of_gt (hqy y hy))).2 hc
      · exact hc

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- `tlsf_free`, second part: merge the (free, unlisted) block with a free
successor. The C state then represents `mergeNext`'s result. -/
theorem free_next {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Shape s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {m : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ m :: bq) (hbig : R.big = true)
    (hmf : m.free = true) (hml : ∀ c, m.addr ∉ s.getList c) (hpf : prevFreeOf bp.getLast? = false)
    (hadj : NoAdjFree bq)
    (hlist : ∀ y ∈ bq, y.free = true → ∃ pre post, s.getList (insertClass y.size) = pre ++ y.addr :: post) :
    ∃ st', callStmt P X (n + 4) "tlsf_merge_next" [.obj hid, pt st loc m.addr] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧
      Rep st' hid loc { (mergeNext s m bq).1 with regions :=
        rp ++ { R with blocks := bp ++ (mergeNext s m bq).2.2 :: (mergeNext s m bq).2.1 } :: rq } ∧
      Shape { (mergeNext s m bq).1 with regions :=
        rp ++ { R with blocks := bp ++ (mergeNext s m bq).2.2 :: (mergeNext s m bq).2.1 } :: rq } ∧
      (∀ c, (mergeNext s m bq).2.2.addr ∉ (mergeNext s m bq).1.getList c) ∧
      (mergeNext s m bq).2.2.addr = m.addr ∧ (mergeNext s m bq).2.2.free = true ∧
      (∀ a, UsedPayload s a → st'.word a = st.word a) ∧ ObjFrame hid st st' := by
  obtain ⟨old, hbq, hl2, hc⟩ := mergeNext_spec (s := s) (m := m) hadj
  generalize mergeNext s m bq = y at hbq hl2 hc ⊢
  rcases hc with ⟨hold, hm, hy1⟩ | ⟨q, hold, hqf, hm, hy1⟩
  · subst hold
    rw [List.nil_append] at hbq
    subst hbq
    have hnone := merge_next_none (X := X) (n := n) hr hs hreg hblk hbig hmf
      (fun z qs h => hl2 z (by rw [h]; rfl))
    have eR : ({ R with blocks := bp ++ m :: y.2.1 } : Model.Region) = R := by rw [← hblk]
    rw [hm, hy1, eR, ← hreg]
    exact ⟨st, hnone, rfl, hr, hs, hml, rfl, hmf, fun _ _ => rfl, ObjFrame.refl⟩
  · subst hold
    subst hbq
    obtain ⟨pre, post, hqL⟩ := hlist q (by simp) hqf
    obtain ⟨st', hcall, hreg', hr', hs', hml', hfr', hof'⟩ := merge_next_some (X := X) (n := n) hr hs
      (qs := y.2.1) (m := m) (y := q) (pre := pre) (post := post) hreg (by simpa using hblk) hbig hmf hqf
      hml hpf hqL hr.disj
    rw [hm, hy1]
    exact ⟨st', hcall, hreg', hr', hs', hml', rfl, rfl, hfr', hof'⟩

end Valloc.Refine

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem mergeNext_snd (s s' : State) (m : Block) (bq : List Block) :
    (mergeNext s m bq).2 = (mergeNext s' m bq).2 := by
  unfold mergeNext; split
  · split <;> rfl
  · rfl

theorem mergeNext_lists {s s' : State} (h : s.lists = s'.lists) (m : Block) (bq : List Block) :
    (mergeNext s m bq).1.lists = (mergeNext s' m bq).1.lists := by
  unfold mergeNext; split
  · split
    · simp [State.unlink, State.setList, State.getList, h]
    · exact h
  · exact h

theorem push_lists {s s' : State} (h : s.lists = s'.lists) (b : Block) :
    (s.push b).lists = (s'.push b).lists := by
  simp [State.push, State.setList, State.getList, h]

/-- `tlsf_free` on the payload of a used block computes `release`. -/
theorem free_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) {rp rq : List Model.Region} {R : Model.Region}
    {bp bq : List Block} {b : Block}
    (hreg : s.regions = rp ++ R :: rq) (hblk : R.blocks = bp ++ b :: bq) (hbu : b.free = false) :
    ∃ st', callStmt P X (n + 5) "tlsf_free" [.obj hid, pt st loc (b.addr + 16)] st = .ok (.unit, st') ∧
      Rep st' hid loc (release s (b.addr + 16)) ∧
      (∀ a, UsedPayloadBut s b.addr a → st'.word a = st.word a) ∧ ObjFrame hid st st' ∧
      st'.regions = st.regions := by
  have hRmem : R ∈ s.regions := by simp [hreg]
  have hRok := hs.ok R hRmem
  have hbmem : b ∈ R.blocks := by simp [hblk]
  have hball : b ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, hbmem⟩
  have hbig : R.big = true := by
    cases h : R.big
    · have := hRok.small h; rw [hblk] at this; simp at this
    · rfl
  have hwb := hr.words' hs.shape hRmem hbmem
  have hadj := hRok.noadj
  rw [hblk] at hadj
  have hadjq : NoAdjFree bq := noAdjFree_right (l₁ := [b]) (noAdjFree_right (l₁ := bp) hadj)
  -- mark free and merge back
  obtain ⟨st₁, st₂, hmark, hmp, hreg₁, hreg₂, hr₂, hs₂, hml₂, hmf₂, hpf₂, hkeep, hfrP, hofP⟩ :=
    free_prev (X := X) (n := n) hr hs hreg hblk hbig hbu
  obtain ⟨old1, hbp1, -, hc1⟩ := mergePrev_spec (s := s) (b := b) (noAdjFree_left hadj)
  generalize hx : mergePrev s bp b = x at hmp hr₂ hs₂ hml₂ hmf₂ hpf₂ hkeep hbp1 hc1
  -- merge forward
  have hlist : ∀ y ∈ bq, y.free = true → ∃ pre post,
      x.1.getList (insertClass y.size) = pre ++ y.addr :: post := by
    intro y hy hyf
    have hyall : y ∈ s.allBlocks := List.mem_flatMap.2 ⟨R, hRmem, by simp [hblk, hy]⟩
    exact List.append_of_mem (hkeep y hy _ ((hs.lists _ y.addr).2 ⟨y, hyall, rfl, hyf, rfl⟩))
  obtain ⟨st₃, hmn, hreg₃, hr₃, hs₃, hml₃, hma₃, hmf₃, hfrN, hofN⟩ := free_next (X := X) (n := n) hr₂ hs₂
    (rp := rp) (rq := rq) (R := { R with blocks := x.2.1 ++ x.2.2 :: bq }) (bp := x.2.1) (bq := bq)
    (m := x.2.2) rfl rfl (by simpa using hbig) hmf₂ hml₂ hpf₂ hadjq hlist
  rw [pt_congr hreg₂] at hmn
  obtain ⟨old2, hbq2, -, hc2⟩ := mergeNext_spec
    (s := { x.1 with regions := rp ++ { R with blocks := x.2.1 ++ x.2.2 :: bq } :: rq }) (m := x.2.2) hadjq
  generalize hy : mergeNext { x.1 with regions := rp ++ { R with blocks := x.2.1 ++ x.2.2 :: bq } :: rq }
    x.2.2 bq = y at hr₃ hs₃ hml₃ hma₃ hmf₃ hbq2 hc2 hfrN
  -- insert the merged block
  generalize hR₃ : ({ { R with blocks := x.2.1 ++ x.2.2 :: bq } with
    blocks := x.2.1 ++ y.2.2 :: y.2.1 } : Model.Region) = R₃ at hr₃ hs₃
  have hR₃mem : R₃ ∈ (rp ++ R₃ :: rq) := by simp
  have hR₃blk : R₃.blocks = x.2.1 ++ y.2.2 :: y.2.1 := by rw [← hR₃]
  have hR₃big : R₃.big = true := by rw [← hR₃]; simpa using hbig
  have hmmem : y.2.2 ∈ R₃.blocks := by simp [hR₃blk]
  have hmall : y.2.2 ∈ ({ y.1 with regions := rp ++ R₃ :: rq } : State).allBlocks :=
    List.mem_flatMap.2 ⟨R₃, hR₃mem, hmmem⟩
  have hmF := hs₃.facts hmall
  have hmc : insertClass y.2.2.size < classes := insertClass_lt_classes (by have := hmF.small; omega)
  obtain ⟨hH, _⟩ := hr₃.hdr R₃ hR₃mem hR₃big
  rw [hR₃blk, HOk_append] at hH
  obtain ⟨_, _, hm8, _⟩ := hH
  simp only [lastOr, Option.or_none, hpf₂] at hm8
  rw [show flags y.2.2 false = 1 by simp [flags, hmf₃]] at hm8
  obtain ⟨st₄, hins, hreg₄, hw₄, ho₄, hlok₄, hctl₄⟩ :=
    insert_spec (X := X) (n := n + 1) (st := st₃) (hid := hid) (loc := loc)
      (L := ({ y.1 with regions := rp ++ R₃ :: rq } : State).getList) (b := y.2.2.addr)
      (s := y.2.2.size) (f := 1) hm8 (by have := hmF.size8; omega) (by omega)
      (by have := hmF.small; omega) (hml₃ _) (hs₃.nodup _)
      (fun a ha => by
        obtain ⟨z, hz, hza, _⟩ := hs₃.listed _ a ha
        subst hza
        exact hs₃.spaced hz hmall (fun e => hml₃ _ (e ▸ ha)))
      (fun a ha b hb hab => hs₃.list_spaced ha hb hab) hr₃.disj hr₃.ctl (hr₃.lst _ hmc)
      (hr₃.list_words hs₃) (hr₃.words' hs₃ hR₃mem hmmem)
  have hr₄ := hr₃.after_link hs₃ hmall hml₃ hmc hreg₄ hw₄ hlok₄ hctl₄
  rw [pt_congr (hreg₃.trans hreg₂), hma₃] at hins
  have hins' : callStmt P X (n + 4) "tlsf_insert" [.obj hid, pt st loc x.2.2.addr] st₃ =
      .ok (.unit, st₄) := hins
  clear hins
  have h0 := hwb.w0
  have hl16 : loc b.addr = loc (b.addr + 16) := hwb.l16.symm
  have hb16 : st.baseOf (loc (b.addr + 16)) + 16 ≤ b.addr + 16 := by
    rw [← hl16]; have := hwb.base; omega
  refine ⟨st₄, ?_, ?_, ?_, hofP.trans (hofN.trans ho₄), hreg₄.trans (hreg₃.trans hreg₂)⟩
  rotate_left 2
  · intro a ha
    let s₂ : State := { x.1 with regions := rp ++ { R with blocks := x.2.1 ++ x.2.2 :: bq } :: rq }
    let r1 : Replaces s s₂ (old1 ++ [b]) [x.2.2] :=
      ⟨rp, rq, R, x.2.1, bq, hreg, by rw [hblk, hbp1]; simp, by simp [s₂]⟩
    have ha2 : UsedPayload s₂ a := UsedPayloadBut.replace r1 (by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · rcases hc1 with ⟨rfl, -⟩ | ⟨q, rfl, hqf, -⟩
        · cases hz
        · simp at hz; subst hz; exact Or.inl hqf
      · exact Or.inr rfl) ha
    let r2 : Replaces s₂ ({ y.1 with regions := rp ++ R₃ :: rq } : State) (x.2.2 :: old2) [y.2.2] :=
      ⟨rp, rq, { R with blocks := x.2.1 ++ x.2.2 :: bq }, x.2.1, y.2.1, rfl, by rw [hbq2]; simp,
        by rw [← hR₃]; simp⟩
    have ha3 : UsedPayload ({ y.1 with regions := rp ++ R₃ :: rq } : State) a :=
      UsedPayload.replace r2 (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hmf₂
        · rcases hc2 with ⟨rfl, -⟩ | ⟨q, rfl, hqf, -⟩
          · cases hz
          · simp at hz; subst hz; exact hqf) ha2
    have hcm := hs₃.used_clear ha3 hmall hmf₃
    simp only [Block.stop, Model.hdr] at hcm
    rw [hw₄ a (by omega) (by omega) (fun z hz => (hs₃.used_notLink ha3 (List.mem_of_mem_head? hz)).2),
      hfrN a ha2, hfrP a ha]
  · apply callStmt_ok_void find_free rfl _ rfl
    all_goals (try simp only [fFree])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · rw [release_eq, if_neg (by simp [Model.hdr]), show b.addr + 16 - hdr = b.addr by simp [Model.hdr],
      modifyAt_eq hs.spans hreg hblk]
    simp only [releaseStep, hbu, Bool.false_eq_true, if_false, Option.map_some, hx]
    have hsnd : y.2 = (mergeNext x.1 x.2.2 bq).2 := by rw [← hy]; exact mergeNext_snd _ _ _ _
    have hfst : y.1.lists = (mergeNext x.1 x.2.2 bq).1.lists := by rw [← hy]; exact mergeNext_lists (by rfl) _ _
    refine hr₄.state_congr ?_ ?_
    · simp only [State.push, State.setList]
      rw [← hR₃, ← hsnd]
    · rw [← hsnd]
      exact push_lists hfst.symm _

end Valloc.Refine
