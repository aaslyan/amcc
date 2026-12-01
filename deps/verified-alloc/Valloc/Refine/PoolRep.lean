import Valloc.Refine.Grow
import Valloc.Model.PoolLaws

/-!
# How the C state represents a pool

The pool object holds the chunk source (the heap's: `tlsf_chunk_alloc_`,
`tlsf_chunk_free_` and the heap), the configuration, the free list's head,
the current chunk and its next fresh row, and the chunk list. A free row's
first word links to the next free row; a chunk's word after its rows links
to the next chunk. All of these words lie in the payloads of the heap's
blocks in use (the chunks).
-/

namespace Valloc.Refine

open Valloc.C Valloc.Model

/-- The free list's links. -/
def FL (st : St) (loc : Nat → Nat) : List Nat → Prop
  | [] => True
  | a :: l => st.word a = pto st loc l.head? ∧ FL st loc l

/-- The chunk list's links, after each chunk's rows. -/
def CL (st : St) (loc : Nat → Nat) (cfg : PoolCfg) : List Blk → Prop
  | [] => True
  | c :: cs => st.word (c.addr + cfg.rows * cfg.rowSize) = pto st loc (cs.head?.map Blk.addr) ∧ CL st loc cfg cs

structure PRep (st : St) (pid hid : Nat) (loc : Nat → Nat) (cfg : PoolCfg) (p : PState) : Prop where
  ne        : pid ≠ hid
  src_alloc : st.obj pid .src_alloc 0 = .fn "tlsf_chunk_alloc_"
  src_free  : st.obj pid .src_free 0 = .fn "tlsf_chunk_free_"
  ctx       : st.obj pid .ctx 0 = .obj hid
  row_size  : st.obj pid .row_size 0 = .int .w64 cfg.rowSize
  row_align : st.obj pid .row_align 0 = .int .w64 cfg.rowAlign
  rows      : st.obj pid .rows 0 = .int .w64 cfg.rows
  free_head : st.obj pid .free_head 0 = pto st loc p.free.head?
  free_words : FL st loc p.free
  cur       : st.obj pid .cur 0 = pto st loc p.cur
  next      : st.obj pid .next 0 = .int .w64 p.next
  chunks    : st.obj pid .chunks 0 = pto st loc (p.chunks.head?.map Blk.addr)
  chunk_words : CL st loc cfg p.chunks
  nchunks   : st.obj pid .nchunks 0 = .int .w64 p.chunks.length
  size8     : cfg.rowSize % 8 = 0
  bound     : cfg.rows * cfg.rowSize ≤ 2 ^ 30
  align_le  : cfg.rowAlign ≤ 2 ^ 30

/-! ## Words of the heap's used blocks -/

/-- A live block of the heap is a used block's payload. -/
theorem _root_.Valloc.Model.Inv.live_used {s : State} (hs : Inv s) {c : Blk} (hc : c ∈ s.live) :
    ∃ u ∈ s.allBlocks, u.free = false ∧ c = u.payload := by
  have := (hs.live.mem_iff).1 hc
  obtain ⟨u, hu, hu'⟩ := List.mem_filterMap.1 this
  unfold usedOf at hu'
  split at hu'
  · cases hu'
  · next hf => simp only [Option.some.injEq] at hu'; exact ⟨u, hu, by simpa using hf, hu'.symm⟩

/-- A word inside a live block of the heap: a used payload word, valid, in
the block's C region. -/
theorem Rep.live_word {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Inv s) {c : Blk} (hc : c ∈ s.live) {a : Nat} (h1 : c.addr ≤ a) (h2 : a + 8 ≤ c.addr + c.size)
    (h3 : a % 8 = 0) :
    UsedPayload s a ∧ PtOk st loc a ∧ loc a = loc c.addr ∧ st.baseOf (loc c.addr) ≤ a ∧
      st.baseOf (loc c.addr) ≤ c.addr := by
  obtain ⟨u, hu, huf, rfl⟩ := hs.live_used hc
  simp only [Block.payload, Model.hdr] at h1 h2 ⊢
  obtain ⟨R, hR, huR⟩ := List.mem_flatMap.1 hu
  have hsh := hs.shape
  obtain ⟨hp, hl, hb⟩ := hr.inner_ok hsh hR huR (a := a) (by omega)
    (by simp [Block.stop, Model.hdr]; omega) h3
  have hu8 := (hsh.facts hu).addr8
  obtain ⟨_, hl', hb'⟩ := hr.inner_ok hsh hR huR (a := u.addr + 16) (by omega)
    (by simp [Block.stop, Model.hdr]; have := (hsh.facts hu).min; omega) (by omega)
  refine ⟨⟨u, hu, huf, h1, by simp [Block.stop, Model.hdr]; omega⟩, hp, by rw [hl, hl'], ?_, ?_⟩
  · rw [hl']; exact hb
  · rw [hl']; exact hb'

/-- Writing a used payload word keeps the heap represented. -/
theorem Rep.write_used {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Shape s) {a : Nat} (ha : UsedPayload s a) (v : Val) : Rep (st.write a v) hid loc s := by
  have hw : ∀ b, b ≠ a → (st.write a v).word b = st.word b := fun b h => by simp [h]
  refine ⟨hr.disj, hr.regs, fun R hR hbig => ?_, fun c hc => ?_, ?_⟩
  · obtain ⟨hH, hS⟩ := hr.hdr R hR hbig
    refine ⟨HOk.frame (st := st) (st' := st.write a v) rfl hH (fun y hy => ?_), ?_⟩
    · have := hs.used_header ha (List.mem_flatMap.2 ⟨R, hR, hy⟩)
      exact ⟨hw _ (fun e => this.1 e.symm), hw _ (fun e => this.2 e.symm)⟩
    · obtain ⟨h1, h2⟩ := hS
      -- the sentinel's words are past every block of its region, and outside other regions
      obtain ⟨u, hu, _, hu1, hu2⟩ := ha
      have hT := (hs.ok R hR).sent_bounds hbig
      have hne : a ≠ R.sentinel ∧ a ≠ R.sentinel + 8 := by
        rcases hs.block_vs_region hu hR with ⟨_, _, h3⟩ | h3 | h3 <;>
          (simp only [Block.stop, Model.hdr] at h3 hu2; omega)
      exact ⟨by rw [hw _ (fun e => hne.1 e.symm), h1]; exact (pto_congr (st' := st.write a v) rfl loc _).symm,
        by rw [hw _ (fun e => hne.2 e.symm), h2]⟩
  · refine LOk.frame (st := st) (st' := st.write a v) rfl (hr.lst c hc) (fun z hz => ?_)
    have := hs.used_notLink ha hz
    exact ⟨hw _ (fun e => this.1 e.symm), hw _ (fun e => this.2 e.symm)⟩
  · exact hr.ctl.congr (st' := st.write a v) rfl (fun _ _ => rfl)

/-! ## The pool's words -/

theorem FL.frame {st st' : St} {loc : Nat → Nat} (hreg : st'.regions = st.regions) :
    ∀ {l : List Nat}, FL st loc l → (∀ x ∈ l, st'.word x = st.word x) → FL st' loc l
  | [], _, _ => trivial
  | a :: l, ⟨h1, h2⟩, hw => ⟨by rw [hw a (by simp), h1, pto_congr hreg], FL.frame hreg h2 (fun x hx => hw x (by simp [hx]))⟩

theorem CL.frame {st st' : St} {loc : Nat → Nat} {cfg : PoolCfg} (hreg : st'.regions = st.regions) :
    ∀ {l : List Blk}, CL st loc cfg l → (∀ c ∈ l, st'.word (c.addr + cfg.rows * cfg.rowSize) =
      st.word (c.addr + cfg.rows * cfg.rowSize)) → CL st' loc cfg l
  | [], _, _ => trivial
  | c :: l, ⟨h1, h2⟩, hw => ⟨by rw [hw c (by simp), h1, pto_congr hreg], CL.frame hreg h2 (fun x hx => hw x (by simp [hx]))⟩

/-- A row of the pool: in a chunk, a used payload word of the heap, valid. -/
theorem row_facts {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s) (hs : Inv s)
    {cfg : PoolCfg} {p : PState} (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live) (h8 : cfg.rowSize % 8 = 0)
    {a : Nat} (ha : a ∈ p.live ++ p.free ++ p.fresh cfg) :
    ∃ c ∈ p.chunks, a ∈ cfg.slots c.addr ∧ UsedPayload s a ∧ PtOk st loc a ∧ loc a = loc c.addr ∧
      st.baseOf (loc c.addr) ≤ a ∧ a + 8 ≤ c.addr + cfg.rows * cfg.rowSize := by
  obtain ⟨c, hc, hac⟩ := hpi.mem_slots ha
  obtain ⟨i, hi, rfl⟩ := mem_slots.1 hac
  have hcs := (hpi.chunk_ok c hc).2
  have hrs := cfg.rowSize_pos
  have hle : (i + 1) * cfg.rowSize ≤ cfg.rows * cfg.rowSize := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hle
  obtain ⟨u, hu, huf, hcu⟩ := hs.live_used (hl c hc)
  have hu8 := (hs.shape.facts hu).addr8
  have hc8 : c.addr % 8 = 0 := by rw [hcu]; simp [Block.payload, Model.hdr]; omega
  have hi8 : (i * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, h8]; simp
  simp only [PoolCfg.chunkBytes] at hcs
  obtain ⟨h1, h2, h3, h4, _⟩ := hr.live_word hs (hl c hc) (a := c.addr + i * cfg.rowSize) (by omega)
    (by omega) (by omega)
  exact ⟨c, hc, hac, h1, h2, h3, h4, by omega⟩

/-- A used payload word lies in one of the heap's regions. -/
theorem UsedPayload.in_region {s : State} (hs : Shape s) {a : Nat} (ha : UsedPayload s a) :
    ∃ R ∈ s.regions, R.base ≤ a ∧ a < R.base + R.len := by
  obtain ⟨u, hu, _, h1, h2⟩ := ha
  obtain ⟨R, hR, huR⟩ := List.mem_flatMap.1 hu
  have hw := (hs.ok R hR).within huR
  have := pad_spec R.base
  simp only [Block.stop, Model.hdr, Model.Region.start] at hw h2
  exact ⟨R, hR, by omega, by omega⟩

/-- The addresses the pool stores: its rows and its chunks' addresses. -/
theorem pool_addr_in_region {st : St} {hid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hs : Inv s) {cfg : PoolCfg} {p : PState} (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live)
    (h8 : cfg.rowSize % 8 = 0) :
    (∀ a ∈ p.live ++ p.free ++ p.fresh cfg, ∃ R ∈ s.regions, R.base ≤ a ∧ a < R.base + R.len) ∧
    (∀ c ∈ p.chunks, ∃ R ∈ s.regions, R.base ≤ c.addr ∧ c.addr < R.base + R.len) := by
  refine ⟨fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨_, _, _, hup, _⟩ := row_facts hr hs hpi hl h8 ha
    exact hup.in_region hs.shape
  · have hcs := (hpi.chunk_ok c hc).2
    simp only [PoolCfg.chunkBytes] at hcs
    obtain ⟨u, hu, huf, hcu⟩ := hs.live_used (hl c hc)
    have hu8 := (hs.shape.facts hu).addr8
    have hc8 : c.addr % 8 = 0 := by rw [hcu]; simp [Block.payload, Model.hdr]; omega
    obtain ⟨hup, _⟩ := hr.live_word hs (hl c hc) (a := c.addr) (Nat.le_refl _) (by omega) hc8
    exact hup.in_region hs.shape

theorem FL.transfer {st st' : St} {loc loc' : Nat → Nat} :
    ∀ {l : List Nat}, FL st loc l → (∀ x ∈ l, st'.word x = st.word x) →
      (∀ x ∈ l, pt st' loc' x = pt st loc x) → FL st' loc' l
  | [], _, _, _ => trivial
  | a :: l, ⟨h1, h2⟩, hw, hp => by
    refine ⟨?_, FL.transfer h2 (fun x hx => hw x (by simp [hx])) (fun x hx => hp x (by simp [hx]))⟩
    rw [hw a (by simp), h1]
    cases l with
    | nil => rfl
    | cons b l => exact (hp b (by simp)).symm

theorem CL.transfer {st st' : St} {loc loc' : Nat → Nat} {cfg : PoolCfg} :
    ∀ {l : List Blk}, CL st loc cfg l →
      (∀ c ∈ l, st'.word (c.addr + cfg.rows * cfg.rowSize) = st.word (c.addr + cfg.rows * cfg.rowSize)) →
      (∀ c ∈ l, pt st' loc' c.addr = pt st loc c.addr) → CL st' loc' cfg l
  | [], _, _, _ => trivial
  | c :: l, ⟨h1, h2⟩, hw, hp => by
    refine ⟨?_, CL.transfer h2 (fun x hx => hw x (by simp [hx])) (fun x hx => hp x (by simp [hx]))⟩
    rw [hw c (by simp), h1]
    cases l with
    | nil => rfl
    | cons b l => exact (hp b (by simp)).symm

/-- A heap operation that keeps used payloads, the pool object, and the
meaning of pointers into the old regions keeps the pool represented. -/
theorem PRep.transfer {st st' : St} {pid hid : Nat} {loc loc' : Nat → Nat} {s : State} {cfg : PoolCfg}
    {p : PState} (hp : PRep st pid hid loc cfg p) (hr : Rep st hid loc s) (hs : Inv s) (hpi : PInv cfg p)
    (hl : ∀ c ∈ p.chunks, c ∈ s.live)
    (hw : ∀ a, UsedPayload s a → st'.word a = st.word a) (ho : ∀ f i, st'.obj pid f i = st.obj pid f i)
    (hpt : PtSame s st st' loc loc') : PRep st' pid hid loc' cfg p := by
  obtain ⟨hra, hrc⟩ := pool_addr_in_region hr hs hpi hl hp.size8
  have hfree : ∀ x ∈ p.free, pt st' loc' x = pt st loc x := fun x hx => hpt x (hra x (by simp [hx]))
  have hch : ∀ c ∈ p.chunks, pt st' loc' c.addr = pt st loc c.addr := fun c hc => hpt _ (hrc c hc)
  have hrow : ∀ x ∈ p.live ++ p.free ++ p.fresh cfg, UsedPayload s x := fun x hx => by
    obtain ⟨_, _, _, hup, _⟩ := row_facts hr hs hpi hl hp.size8 hx; exact hup
  have htr : ∀ c ∈ p.chunks, UsedPayload s (c.addr + cfg.rows * cfg.rowSize) := by
    intro c hc
    have hcs := (hpi.chunk_ok c hc).2
    simp only [PoolCfg.chunkBytes] at hcs
    obtain ⟨u, hu, huf, hcu⟩ := hs.live_used (hl c hc)
    have hu8 := (hs.shape.facts hu).addr8
    have hc8 : c.addr % 8 = 0 := by rw [hcu]; simp [Block.payload, Model.hdr]; omega
    have h8 : (cfg.rows * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, hp.size8]; simp
    exact (hr.live_word hs (hl c hc) (a := c.addr + cfg.rows * cfg.rowSize) (by omega) (by omega)
      (by omega)).1
  refine ⟨hp.ne, by rw [ho]; exact hp.src_alloc, by rw [ho]; exact hp.src_free, by rw [ho]; exact hp.ctx,
    by rw [ho]; exact hp.row_size, by rw [ho]; exact hp.row_align, by rw [ho]; exact hp.rows, ?_,
    FL.transfer hp.free_words (fun x hx => hw x (hrow x (by simp [hx]))) hfree, ?_,
    by rw [ho]; exact hp.next, ?_,
    CL.transfer hp.chunk_words (fun c hc => hw _ (htr c hc)) hch,
    by rw [ho]; exact hp.nchunks, hp.size8, hp.bound, hp.align_le⟩
  · rw [ho, hp.free_head]
    cases hf : p.free with
    | nil => rfl
    | cons x l => exact (hfree x (by simp [hf])).symm
  · rw [ho, hp.cur]
    cases hc : p.cur with
    | none => rfl
    | some c =>
      obtain ⟨_, b, hb, hba⟩ := hpi.cur_ok c hc
      rw [← hba]; exact (hch b hb).symm
  · rw [ho, hp.chunks]
    cases hc : p.chunks with
    | nil => rfl
    | cons c l => exact (hch c (by simp [hc])).symm

end Valloc.Refine
