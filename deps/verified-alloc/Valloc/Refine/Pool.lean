import Valloc.Refine.PoolRep

/-!
# The pool functions refine the pool model

Over the heap `Tlsf`, with the heap's chunk source.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_pool_free : P.find "pool_free" = some fPoolFree := by rfl

theorem Rep.setObj_other {st : St} {hid pid : Nat} {loc : Nat → Nat} {s : State} (hr : Rep st hid loc s)
    (hne : pid ≠ hid) (f : Field) (i : Nat) (v : Val) : Rep (st.setObj pid f i v) hid loc s :=
  hr.ext rfl (fun _ => rfl) (fun f' i' => by simp [St.setObj, Ne.symm hne])

/-- `pool_free` on a live row: the row goes on the free list. -/
theorem pool_free_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} (hr : Rep st hid loc s) (hs : Inv s) (hp : PRep st pid hid loc cfg p)
    (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live) {a : Nat} (ha : a ∈ p.live) :
    ∃ st', callStmt P X (n + 2) "pool_free" [.obj pid, pt st loc a] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧ Rep st' hid loc s ∧ PRep st' pid hid loc cfg (pfree p a) := by
  obtain ⟨c, hc, hac, hup, hpt, hloc, hb, hlt⟩ := row_facts hr hs hpi hl hp.size8 (a := a) (by simp [ha])
  have hfh := hp.free_head
  have hk := pto_kind (st := st) (loc := loc) p.free.head?
  have hloc' : loc (a + 0) = loc a := rfl
  have hb' : st.baseOf (loc a) ≤ a := by rw [hloc]; exact hb
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply callStmt_ok_void find_pool_free rfl _ rfl
    all_goals (try simp only [fPoolFree])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · simp
  · rw [show a + 0 = a from rfl]
    exact (hr.write_used hs.shape hup _).setObj_other hp.ne _ _ _
  · -- the row is not free, and is no chunk's link word
    have hnd := hpi.nodup
    rw [List.append_assoc, List.nodup_append] at hnd
    have haf : a ∉ p.free := fun h => hnd.2.2 a ha a (by simp [h]) rfl
    have htr : ∀ c' ∈ p.chunks, a ≠ c'.addr + cfg.rows * cfg.rowSize := by
      intro c' hc' e
      by_cases hcc : c' = c
      · subst hcc; omega
      · have hd := pairwise_mem_ne Blk.Disjoint.symm hpi.disjoint hc' hc hcc
        have h1 := (hpi.chunk_ok c hc).2
        have h2 := (hpi.chunk_ok c' hc').2
        have hw := (slot_within h1 hac).1
        simp only [PoolCfg.chunkBytes, Blk.Disjoint, Blk.stop, Blk.Within] at hd h1 h2 hw
        omega
    have hreg' : ((st.write (a + 0) (pto st loc p.free.head?)).setObj pid Field.free_head 0
        (pt st loc a)).regions = st.regions := rfl
    unfold pfree
    rw [if_pos ha]
    refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.size8, hp.bound, hp.align_le⟩
    all_goals (try simp only [St.setObj_obj, St.write_obj, reduceCtorEq, and_false, false_and,
      and_true, if_false, if_true, true_and])
    · exact hp.src_alloc
    · exact hp.src_free
    · exact hp.ctx
    · exact hp.row_size
    · exact hp.row_align
    · exact hp.rows
    · simp [pto, pt_congr hreg']
    · refine ⟨?_, FL.frame hreg' hp.free_words (fun x hx => ?_)⟩
      · simp [pto_congr hreg']
      · have : x ≠ a := fun e => haf (e ▸ hx)
        simp [this]
    · rw [hp.cur, pto_congr hreg']
    · exact hp.next
    · rw [hp.chunks, pto_congr hreg']
    · exact CL.frame hreg' hp.chunk_words (fun c' hc' => by
        have := htr c' hc'
        simp [Ne.symm this])
    · exact hp.nchunks

/-- The heap object's source, its context and the growth size. -/
structure HeapObj (st : St) (hid g : Nat) (ctx : Val) : Prop where
  src  : st.obj hid .src 0 = .ext 0 ∨ st.obj hid .src 0 = .null
  ctxv : st.obj hid .src_ctx 0 = ctx
  ctxu : ctx ≠ Val.undef
  grow : st.obj hid .grow_bytes 0 = .int .w64 g
  glt  : g < 2 ^ 63

theorem find_pool_alloc : P.find "pool_alloc" = some fPoolAlloc := by rfl

/-- `pool_alloc` when the pool has a free row: the free list's head. -/
theorem pool_alloc_free {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} (hr : Rep st hid loc s) (hs : Inv s) (hp : PRep st pid hid loc cfg p)
    (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live) {a : Nat} {rest : List Nat}
    (hf : p.free = a :: rest) :
    ∃ st', callStmt P X (n + 9) "pool_alloc" [.obj pid] st = .ok (pt st loc a, st') ∧
      st'.regions = st.regions ∧ (∀ a, st'.word a = st.word a) ∧ (∀ f i, st'.obj hid f i = st.obj hid f i) ∧
      Rep st' hid loc s ∧ PRep st' pid hid loc cfg { p with free := rest, live := a :: p.live } := by
  obtain ⟨c, hc, hac, hup, hpt, hloc, hb, hlt⟩ := row_facts hr hs hpi hl hp.size8 (a := a) (by simp [hf])
  have hfh := hp.free_head
  rw [hf] at hfh
  have hfw := hp.free_words
  rw [hf] at hfw
  obtain ⟨hw0, hfw⟩ := hfw
  have hk := pto_kind (st := st) (loc := loc) rest.head?
  have hloc' : loc (a + 0) = loc a := rfl
  have hb' : st.baseOf (loc a) ≤ a := by rw [hloc]; exact hb
  simp only [List.head?_cons] at hfh
  have hpa : pto st loc (some a) = pt st loc a := rfl
  rw [hpa] at hfh
  have hw0' : st.word (a + 0) = pto st loc rest.head? := hw0
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply callStmt_ok_res find_pool_alloc rfl _ rfl
    all_goals (try simp only [fPoolAlloc])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · rfl
  · intro _; rfl
  · intro f i; simp [St.setObj, Ne.symm hp.ne]
  · exact hr.setObj_other hp.ne _ _ _
  · refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, FL.frame (st := st) (st' := st.setObj pid Field.free_head 0 (pto st loc rest.head?)) rfl hfw (fun _ _ => rfl), ?_, ?_, ?_,
      CL.frame (st := st) (st' := st.setObj pid Field.free_head 0 (pto st loc rest.head?)) rfl hp.chunk_words (fun _ _ => rfl), ?_, hp.size8, hp.bound, hp.align_le⟩
    all_goals (simp only [St.setObj_obj, reduceCtorEq, and_false, false_and, and_true, if_false,
      if_true, true_and])
    · exact hp.src_alloc
    · exact hp.src_free
    · exact hp.ctx
    · exact hp.row_size
    · exact hp.row_align
    · exact hp.rows
    · rfl
    · exact hp.cur
    · exact hp.next
    · exact hp.chunks
    · exact hp.nchunks

/-- `pool_alloc` when the pool has no free row but a fresh row in its
current chunk. -/
theorem pool_alloc_fresh {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} (hr : Rep st hid loc s) (hs : Inv s) (hp : PRep st pid hid loc cfg p)
    (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live) (hf : p.free = []) {a : Nat} {l : List Nat}
    (hfr : p.fresh cfg = a :: l) :
    ∃ st', callStmt P X (n + 9) "pool_alloc" [.obj pid] st = .ok (pt st loc a, st') ∧
      st'.regions = st.regions ∧ (∀ a, st'.word a = st.word a) ∧ (∀ f i, st'.obj hid f i = st.obj hid f i) ∧
      Rep st' hid loc s ∧ PRep st' pid hid loc cfg { p with next := p.next + 1, live := a :: p.live } := by
  obtain ⟨c, hcur, hac, _⟩ := fresh_cons hfr
  obtain ⟨hn, b, hb, hbc⟩ := hpi.cur_ok c hcur
  -- next < rows, as a fresh row exists
  have hnr : p.next < cfg.rows := by
    unfold PState.fresh at hfr; rw [hcur] at hfr
    simp only [PoolCfg.freshFrom] at hfr
    cases hr' : cfg.rows - p.next with
    | zero => simp [hr'] at hfr
    | succ k => omega
  have hfh := hp.free_head
  rw [hf] at hfh
  have hcu := hp.cur
  rw [hcur] at hcu
  have hpc : pto st loc (some c) = pt st loc c := rfl
  rw [hpc] at hcu
  have hnx := hp.next
  have hrs := hp.row_size
  have hrw := hp.rows
  have hb2 := hp.bound
  have hle : (p.next + 1) * cfg.rowSize ≤ cfg.rows * cfg.rowSize := Nat.mul_le_mul_right _ hnr
  rw [Nat.add_mul, Nat.one_mul] at hle
  -- the row's pointer facts, from its chunk
  have hcb := (hpi.chunk_ok b hb).2
  simp only [PoolCfg.chunkBytes] at hcb
  obtain ⟨u, hu, huf, hbu⟩ := hs.live_used (hl b hb)
  have hu8 := (hs.shape.facts hu).addr8
  have hb8 : b.addr % 8 = 0 := by rw [hbu]; simp [Block.payload, Model.hdr]; omega
  have hi8 : (p.next * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, hp.size8]; simp
  obtain ⟨_, hpta, hla, hba, hbb⟩ := hr.live_word hs (hl b hb) (a := b.addr + p.next * cfg.rowSize)
    (by omega) (by omega) (by omega)
  rw [hbc] at hpta hla hba hbb
  have hrows : cfg.rows ≤ cfg.rows * cfg.rowSize := Nat.le_mul_of_pos_right _ cfg.rowSize_pos
  have hnlt : p.next + 1 < 2 ^ 64 := by omega
  rw [hac]
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply callStmt_ok_res find_pool_alloc rfl _ rfl
    all_goals (try simp only [fPoolAlloc])
    all_goals cunfold
    all_goals (try simp only [seqs, when])
    crun
    all_goals try cside
  · rfl
  · intro _; rfl
  · intro f i; simp [St.setObj, Ne.symm hp.ne]
  · exact hr.setObj_other hp.ne _ _ _
  · refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      FL.frame (st := st) (st' := st.setObj pid Field.next 0 (Val.int W.w64 (p.next + 1))) rfl
        hp.free_words (fun _ _ => rfl),
      ?_, ?_, ?_,
      CL.frame (st := st) (st' := st.setObj pid Field.next 0 (Val.int W.w64 (p.next + 1))) rfl
        hp.chunk_words (fun _ _ => rfl), ?_, hp.size8, hp.bound, hp.align_le⟩
    all_goals (simp only [St.setObj_obj, reduceCtorEq, and_false, and_true, if_false, if_true, true_and])
    all_goals first
      | exact hp.src_alloc | exact hp.src_free | exact hp.ctx | exact hp.row_size
      | exact hp.row_align | exact hp.rows | exact hp.free_head | exact hp.cur | exact hp.next
      | exact hp.chunks | exact hp.nchunks | rfl

theorem find_chunk_alloc : P.find "tlsf_chunk_alloc_" = some fChunkAlloc := by rfl

/-- The heap's chunk source is `tlsf_alloc`. -/
theorem chunk_alloc_call {X : Ext} {n : Nat} {st st' : St} {hid nn al : Nat} {v : Val}
    (h : callStmt P X (n + 6) "tlsf_alloc" [.obj hid, .int .w64 nn, .int .w64 al] st = .ok (v, st'))
    (hv : v ≠ .undef) :
    callStmt P X (n + 7) "tlsf_chunk_alloc_" [.obj hid, .int .w64 nn, .int .w64 al] st = .ok (v, st') := by
  apply callStmt_ok_res find_chunk_alloc rfl _ rfl
  all_goals (try simp only [fChunkAlloc])
  all_goals cunfold
  crun
  all_goals try cside

theorem find_new_chunk : P.find "pool_new_chunk" = some fNewChunk := by rfl

/-- When `tlsf_alloc` does not call the source, its answer does not matter. -/
theorem allocGrow_indep {s : State} {n al g : Nat} {src src' : Nat → Option Nat}
    (h : ((allocate s n al).isNone && !(n = 0 || !pow2 al || 2 ^ 30 < n + al)) = false) :
    allocGrow s n al g src = allocGrow s n al g src' := by
  unfold allocGrow
  cases ha : allocate s n al with
  | some r => rfl
  | none =>
    simp only [ha, Option.isNone_none, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true,
      decide_eq_true_eq] at h
    simp only
    have hc : n = 0 ∨ (!pow2 al) = true ∨ 2 ^ 30 < n + al := by
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rw [if_pos hc, if_pos hc]

/-- The model's `Heap.grow` on `Tlsf` is `allocGrow` with the source's next
answer, needed only when the heap asks the source. -/
theorem tlsf_grow_eq {h : Tlsf} {s : State} {g : Nat} {o : Option Nat} (n al : Nat) (hst : h.st = s)
    (hgb : h.growBytes = g) (hso : h.asks n al = true → h.source.headD none = o) :
    (Heap.grow h n al).1 = (allocGrow s n al g fun _ => o).1 ∧
      (Heap.grow h n al).2.st = (allocGrow s n al g fun _ => o).2 := by
  show (Tlsf.grow h n al).1 = _ ∧ (Tlsf.grow h n al).2.st = _
  unfold Tlsf.grow
  cases ha : h.asks n al with
  | true =>
    simp only [hso ha, hst, hgb]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl
  | false =>
    have he : allocGrow h.st n al h.growBytes (fun _ => h.source.headD none) =
        allocGrow h.st n al h.growBytes (fun _ => o) := allocGrow_indep ha
    refine ⟨?_, ?_⟩
    · show (allocGrow h.st n al h.growBytes fun _ => h.source.headD none).1 = _
      rw [he, hst, hgb]
    · show (allocGrow h.st n al h.growBytes fun _ => h.source.headD none).2 = _
      rw [he, hst, hgb]

set_option maxHeartbeats 4000000 in
/-- `pool_new_chunk`: one chunk from the heap through the chunk source,
linked into the chunk list. -/
theorem new_chunk_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} {g : Nat} {ctx : Val} (hr : Rep st hid loc s) (hs : Inv s)
    (hH : HeapObj st hid g ctx) (hp : PRep st pid hid loc cfg p) (hpi : PInv cfg p)
    (hl : ∀ c ∈ p.chunks, c ∈ s.live) (hX : SourceOk X) (hlen : p.chunks.length + 1 < 2 ^ 64) :
    ∃ v st' loc' o, callStmt P X (n + 8) "pool_new_chunk" [.obj pid] st = .ok (v, st') ∧
      PtSame s st st' loc loc' ∧ HeapObj st' hid g ctx ∧
      ∀ h : Tlsf, h.st = s → h.growBytes = g → (h.asks cfg.chunkBytes cfg.rowAlign = true → h.source.headD none = o) →
        (∀ b h', takeChunk cfg p h = (some b, h') →
          v = pt st' loc' b.addr ∧ Rep st' hid loc' h'.st ∧ Inv h'.st ∧ b ∈ h'.st.live ∧
            (∀ c ∈ p.chunks, c ∈ h'.st.live) ∧ PRep st' pid hid loc' cfg { p with chunks := b :: p.chunks }) ∧
        (∀ h', takeChunk cfg p h = (none, h') →
          v = .null ∧ Rep st' hid loc' h'.st ∧ Inv h'.st ∧ (∀ c ∈ p.chunks, c ∈ h'.st.live) ∧
            PRep st' pid hid loc' cfg p) := by
  have hcb : cfg.chunkBytes < 2 ^ 64 := by have := hp.bound; unfold PoolCfg.chunkBytes; omega
  have hra : cfg.rowAlign < 2 ^ 64 := by have := hp.align_le; omega
  obtain ⟨v, st₁, o, loc', hcall, hv, hr₁, hfr₁, hof₁, hps₁⟩ := alloc_spec (X := X) (n := n) hr hs hX
    hH.src hH.ctxv hH.ctxu hH.grow hH.glt (nn := cfg.chunkBytes) (al := cfg.rowAlign) hcb hra
  have hs₁ := allocGrow_inv hs cfg.chunkBytes cfg.rowAlign g (fun _ => o)
  have hp₁ := hp.transfer hr hs hpi hl hfr₁ (fun f i => hof₁ pid f i (Or.inl hp.ne)) hps₁
  have hH₁ : HeapObj st₁ hid g ctx := ⟨by rw [hof₁ hid .src 0 (Or.inr ⟨by decide, by decide, by decide⟩)]; exact hH.src,
    by rw [hof₁ hid .src_ctx 0 (Or.inr ⟨by decide, by decide, by decide⟩)]; exact hH.ctxv, hH.ctxu,
    by rw [hof₁ hid .grow_bytes 0 (Or.inr ⟨by decide, by decide, by decide⟩)]; exact hH.grow, hH.glt⟩
  have hvu : v ≠ .undef := by rw [hv]; split <;> simp [pt]
  have hcall' : callStmt P X (n + 7) "tlsf_chunk_alloc_"
      [.obj hid, .int .w64 (cfg.rows * cfg.rowSize + 8), .int .w64 cfg.rowAlign] st = .ok (v, st₁) :=
    chunk_alloc_call hcall hvu
  have hsa := hp.src_alloc
  have hcx := hp.ctx
  have hrw := hp.rows
  have hrs := hp.row_size
  have hral := hp.row_align
  have hbd := hp.bound
  have hch₁ := hp₁.chunks
  have hnc₁ := hp₁.nchunks
  cases ho : (allocGrow s cfg.chunkBytes cfg.rowAlign g fun _ => o).1 with
  | none =>
    rw [ho] at hv; simp only at hv; subst hv
    refine ⟨.null, st₁, loc', o, ?_, hps₁, hH₁, fun h hst hgb hso => ⟨?_, ?_⟩⟩
    · apply callStmt_ok_res find_new_chunk rfl _ rfl
      all_goals (try simp only [fNewChunk])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    · intro b h' ht
      obtain ⟨hg', _⟩ := takeChunk_some ht
      have := (tlsf_grow_eq cfg.chunkBytes cfg.rowAlign hst hgb hso).1
      rw [hg', ho] at this; cases this
    · intro h' ht
      have hwf : View.WF (Heap.view h) := by show View.WF h.st.view; rw [hst]; exact hs.view_wf
      have hlk : Linked p.view h := fun c hc => by show c ∈ h.st.live; rw [hst]; exact hl c hc
      have hg' := takeChunk_none hwf hlk ht
      have he := tlsf_grow_eq cfg.chunkBytes cfg.rowAlign hst hgb hso
      rw [hg'] at he
      obtain ⟨_, hv'⟩ := Heap.grow_none h _ _ _ hg'
      refine ⟨rfl, by rw [← he.2] at hr₁; exact hr₁, by rw [← he.2] at hs₁; exact hs₁, ?_, hp₁⟩
      intro c hc
      have hlive : (Heap.view h').live = (Heap.view h).live := by
        rcases hv' with e | ⟨r, _, e⟩ <;> rw [e]
      have : c ∈ (Heap.view h').live := by rw [hlive]; exact hlk c hc
      exact this
  | some c =>
    rw [ho] at hv; simp only at hv; subst hv
    obtain ⟨hca, sz, rs, hsz, _, hview⟩ := allocGrow_some hs (Prod.ext ho rfl)
    have hlive₁ : (allocGrow s cfg.chunkBytes cfg.rowAlign g fun _ => o).2.live = ⟨c, sz⟩ :: s.live :=
      congrArg View.live hview
    have hbl : (⟨c, sz⟩ : Blk) ∈ (allocGrow s cfg.chunkBytes cfg.rowAlign g fun _ => o).2.live := by
      rw [hlive₁]; simp
    obtain ⟨u, hu, huf, hcu⟩ := hs₁.live_used hbl
    have hu8 := (hs₁.shape.facts hu).addr8
    have hc8 : c % 8 = 0 := by
      have := congrArg Blk.addr hcu; simp [Block.payload, Model.hdr] at this; omega
    have h8 : (cfg.rows * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, hp.size8]; simp
    simp only [PoolCfg.chunkBytes] at hsz
    obtain ⟨hut, hpt, hlt, hbt, hbc⟩ := hr₁.live_word hs₁ hbl (a := c + cfg.rows * cfg.rowSize)
      (by simp) (by simp; omega) (by omega)
    simp only at hlt hbt hbc
    have hk := pto_kind (st := st₁) (loc := loc') (p.chunks.head?.map Blk.addr)
    have hlen' : p.chunks.length + 1 < 2 ^ 64 := hlen
    have hrw₁ := hp₁.rows
    have hrs₁ := hp₁.row_size
    refine ⟨pt st₁ loc' c, ((st₁.write (c + cfg.rows * cfg.rowSize)
      (pto st₁ loc' (Option.map Blk.addr p.chunks.head?))).setObj pid .chunks 0 (pt st₁ loc' c)).setObj pid
        .nchunks 0 (.int .w64 (p.chunks.length + 1)), loc', o, ?_, ?_, ?_, ?_⟩
    · apply callStmt_ok_res find_new_chunk rfl _ rfl
      all_goals (try simp only [fNewChunk])
      all_goals cunfold
      all_goals (try simp only [seqs, when])
      crun
      all_goals try cside
    · exact hps₁.trans (PtSame.of_regions rfl)
    · exact ⟨by simp [St.setObj, Ne.symm hp.ne]; exact hH₁.src, by simp [St.setObj, Ne.symm hp.ne]; exact hH₁.ctxv,
        hH₁.ctxu, by simp [St.setObj, Ne.symm hp.ne]; exact hH₁.grow, hH₁.glt⟩
    · intro h hst hgb hso
      have he := tlsf_grow_eq cfg.chunkBytes cfg.rowAlign hst hgb hso
      have hwf : View.WF (Heap.view h) := by show View.WF h.st.view; rw [hst]; exact hs.view_wf
      have hlk : Linked p.view h := fun c hc => by show c ∈ h.st.live; rw [hst]; exact hl c hc
      refine ⟨fun b h' ht => ?_, fun h' ht => ?_⟩
      · obtain ⟨hg', _, _, _, hlv', _⟩ := takeChunk_some ht
        rw [hg'] at he
        simp only [ho, Option.some.injEq] at he
        obtain ⟨hbc, hst'⟩ := he
        have hlv'' : h'.st.live = b :: h.st.live := hlv'
        rw [hst', hlive₁, hst] at hlv''
        obtain ⟨hb, -⟩ := List.cons.inj hlv''
        subst hb
        -- the new chunk is disjoint from the heap's other live blocks
        have hdj : ∀ x ∈ s.live, Blk.Disjoint ⟨c, sz⟩ x := by
          have := hs₁.view_wf.live_disjoint
          simp only [State.view, hlive₁, List.pairwise_cons] at this
          exact this.1
        have hrow : ∀ a ∈ p.free, a ≠ c + cfg.rows * cfg.rowSize := by
          intro a ha e
          obtain ⟨c', hc', hac', _⟩ := row_facts hr hs hpi hl hp.size8 (a := a) (by simp [ha])
          have hw := (slot_within (hpi.chunk_ok c' hc').2 hac').1
          have hd := hdj c' (hl c' hc')
          have := hp.bound
          simp only [Blk.Within, Blk.Disjoint, Blk.stop] at hw hd
          omega
        have htr : ∀ c' ∈ p.chunks, c'.addr + cfg.rows * cfg.rowSize ≠ c + cfg.rows * cfg.rowSize := by
          intro c' hc' e
          have hcs := (hpi.chunk_ok c' hc').2
          have hd := hdj c' (hl c' hc')
          simp only [PoolCfg.chunkBytes, Blk.Disjoint, Blk.stop] at hcs hd
          omega
        rw [hst']
        refine ⟨rfl, ((hr₁.write_used hs₁.shape hut _).setObj_other hp.ne _ _ _).setObj_other hp.ne _ _ _,
          hs₁, hbl, fun c' hc' => by rw [hlive₁]; exact List.mem_cons_of_mem _ (hl c' hc'), ?_⟩
        refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, hp.size8, hp.bound, hp.align_le⟩
        all_goals (try simp only [St.setObj_obj, St.write_obj, reduceCtorEq, and_false, and_true, if_false,
          if_true, true_and])
        all_goals first
          | exact hp₁.src_alloc | exact hp₁.src_free | exact hp₁.ctx | exact hp₁.row_size
          | exact hp₁.row_align | exact hp₁.rows | exact hp₁.free_head | exact hp₁.cur | exact hp₁.next
          | rfl | skip
        · refine FL.frame (st := st₁) ?_ hp₁.free_words (fun a ha => ?_)
          · rfl
          · have := hrow a ha; simp [St.setObj, this]
        · simp only [St.setObj, St.write_word, if_true]
          exact (pto_congr (st := st₁) rfl loc' _).symm
        · refine CL.frame (st := st₁) ?_ hp₁.chunk_words (fun c' hc' => ?_)
          · rfl
          · have := htr c' hc'
            have hne : c'.addr ≠ c := fun e => this (by rw [e])
            simp [St.setObj, hne]
      · have hg' := takeChunk_none hwf hlk ht
        rw [hg', ho] at he
        cases he.1

set_option maxHeartbeats 4000000 in
/-- `pool_alloc` refines `palloc` over the heap, with the region source as
the oracle: the free list's head, else the current chunk's next fresh row,
else a new chunk from the heap (which may grow). -/
theorem pool_alloc_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} {g : Nat} {ctx : Val} (hr : Rep st hid loc s) (hs : Inv s)
    (hH : HeapObj st hid g ctx) (hp : PRep st pid hid loc cfg p) (hpi : PInv cfg p)
    (hl : ∀ c ∈ p.chunks, c ∈ s.live) (hX : SourceOk X) (hlen : p.chunks.length + 1 < 2 ^ 64) :
    ∃ v st' loc' o, callStmt P X (n + 9) "pool_alloc" [.obj pid] st = .ok (v, st') ∧
      PtSame s st st' loc loc' ∧ HeapObj st' hid g ctx ∧
      ∀ h : Tlsf, h.st = s → h.growBytes = g → (h.asks cfg.chunkBytes cfg.rowAlign = true → h.source.headD none = o) →
        v = (match (palloc cfg p h).1 with
          | some a => pt st' loc' a
          | none => .null) ∧
        Rep st' hid loc' (palloc cfg p h).2.2.st ∧ Inv (palloc cfg p h).2.2.st ∧
        (∀ c ∈ (palloc cfg p h).2.1.chunks, c ∈ (palloc cfg p h).2.2.st.live) ∧
        PRep st' pid hid loc' cfg (palloc cfg p h).2.1 := by
  have hhid : ∀ st' : St, (∀ f i, st'.obj hid f i = st.obj hid f i) → HeapObj st' hid g ctx := fun st' h =>
    ⟨by rw [h]; exact hH.src, by rw [h]; exact hH.ctxv, hH.ctxu, by rw [h]; exact hH.grow, hH.glt⟩
  cases hf : p.free with
  | cons a rest =>
    obtain ⟨st', hc, hreg, hw, ho, hr', hp'⟩ := pool_alloc_free (X := X) (n := n) hr hs hp hpi hl hf
    refine ⟨_, st', loc, none, hc, PtSame.of_regions hreg, hhid st' ho, fun h hst _ _ => ?_⟩
    simp only [palloc, hf]
    refine ⟨by rw [pt_congr hreg], by rw [hst]; exact hr', by rw [hst]; exact hs, fun c hc => ?_, hp'⟩
    rw [hst]; exact hl c hc
  | nil =>
  cases hfr : p.fresh cfg with
  | cons a l =>
    obtain ⟨st', hc, hreg, hw, ho, hr', hp'⟩ := pool_alloc_fresh (X := X) (n := n) hr hs hp hpi hl hf hfr
    refine ⟨_, st', loc, none, hc, PtSame.of_regions hreg, hhid st' ho, fun h hst _ _ => ?_⟩
    simp only [palloc, hf, hfr]
    refine ⟨by rw [pt_congr hreg], by rw [hst]; exact hr', by rw [hst]; exact hs, fun c hc => ?_, by rw [hf] at hp'; exact hp'⟩
    rw [hst]; exact hl c hc
  | nil =>
  obtain ⟨v, st₁, loc', o, hcall, hps, hH₁, hspec⟩ :=
    new_chunk_spec (X := X) (n := n) hr hs hH hp hpi hl hX hlen
  have hreach : ∀ st' : St, st'.regions = st₁.regions → (∀ f i, st'.obj hid f i = st₁.obj hid f i) →
      HeapObj st' hid g ctx := fun st' _ h =>
    ⟨by rw [h]; exact hH₁.src, by rw [h]; exact hH₁.ctxv, hH₁.ctxu, by rw [h]; exact hH₁.grow, hH₁.glt⟩
  have hrw := hp.rows
  have hfh := hp.free_head
  rw [hf] at hfh
  have hcu := hp.cur
  have hnx := hp.next
  have hrs := hp.row_size
  -- the C's test `cur != NULL && next < rows` fails
  have hnc : p.cur = none ∨ ∃ c, p.cur = some c ∧ cfg.rows ≤ p.next := by
    cases hc : p.cur with
    | none => exact Or.inl rfl
    | some c =>
      refine Or.inr ⟨c, rfl, ?_⟩
      unfold PState.fresh at hfr; rw [hc] at hfr
      simp only [PoolCfg.freshFrom, List.map_eq_nil_iff, List.range'_eq_nil_iff] at hfr
      omega
  have hrp := cfg.rows_pos
  have hr0 : cfg.rows ≠ 0 := by omega
  have hrows : cfg.rows ≤ cfg.rows * cfg.rowSize := Nat.le_mul_of_pos_right _ cfg.rowSize_pos
  have hb2 := hp.bound
  -- the source's answer, from one heap with that answer
  let h₀ : Tlsf := { st := s, inv := hs, growBytes := g, source := [o] }
  have hns := hspec h₀ rfl rfl (fun _ => rfl)
  cases ht₀ : takeChunk cfg p h₀ with
  | mk ob h₀' =>
  cases ob with
  | none =>
    have hvn := ((hns.2 h₀' ht₀).1)
    subst hvn
    refine ⟨.null, st₁, loc', o, ?_, hps, hH₁, fun h hst hgb hso => ?_⟩
    · rcases hnc with hc | ⟨c, hc, hle⟩ <;> rw [hc] at hcu <;> simp only [pto] at hcu
      all_goals try have hn2 := (hpi.cur_ok c hc).1
      all_goals
        apply callStmt_ok_res find_pool_alloc rfl _ rfl
        all_goals (try simp only [fPoolAlloc])
        all_goals cunfold
        all_goals (try simp only [seqs, when])
        crun
        all_goals (try simp only [hr0, decide_true, decide_false, not_false_eq_true, if_true, ne_eq])
        all_goals (try simp only [show ((1 : Nat) != 0) = true by rfl, if_true])
        all_goals try crun
        all_goals try cside
    · cases ht : takeChunk cfg p h with
      | mk ob h' =>
      cases ob with
      | some b =>
        have := ((hspec h hst hgb hso).1 b h' ht).1
        simp [pt] at this
      | none =>
        obtain ⟨_, hr', hs', hl', hp'⟩ := (hspec h hst hgb hso).2 h' ht
        simp only [palloc, hf, hfr, ht]
        exact ⟨by first | rfl | trivial, hr', hs', hl', hp'⟩
  | some b₀ =>
    have hvb := ((hns.1 b₀ h₀' ht₀).1)
    let st₂ := (st₁.setObj pid .cur 0 v).setObj pid .next 0 (.int .w64 1)
    refine ⟨v, st₂, loc', o, ?_, hps.trans (PtSame.of_regions rfl),
      hreach st₂ rfl (fun f i => by simp [st₂, St.setObj, Ne.symm hp.ne]), fun h hst hgb hso => ?_⟩
    · simp only [st₂]
      rw [hvb] at hcall ⊢
      rcases hnc with hc | ⟨c, hc, hle⟩ <;> rw [hc] at hcu <;> simp only [pto] at hcu
      all_goals try have hn2 := (hpi.cur_ok c hc).1
      all_goals
        apply callStmt_ok_res find_pool_alloc rfl _ rfl
        all_goals (try simp only [fPoolAlloc])
        all_goals cunfold
        all_goals (try simp only [seqs, when])
        crun
        all_goals (try simp only [hr0, decide_true, decide_false, not_false_eq_true, if_true, ne_eq])
        all_goals (try simp only [show ((1 : Nat) != 0) = true by rfl, if_true])
        all_goals try crun
        all_goals try cside
    · cases ht : takeChunk cfg p h with
      | mk ob h' =>
      cases ob with
      | none =>
        have := ((hspec h hst hgb hso).2 h' ht).1
        rw [hvb] at this; simp [pt] at this
      | some b =>
        obtain ⟨hv, hr', hs', hbl, hl', hp'⟩ := (hspec h hst hgb hso).1 b h' ht
        simp only [palloc, hf, hfr, ht]
        refine ⟨hv, (hr'.setObj_other hp.ne _ _ _).setObj_other hp.ne _ _ _, hs', ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hbl
          · exact hl' c hc
        · refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            FL.frame (st := st₁) (st' := st₂) rfl (by rw [hf] at hp'; exact hp'.free_words) (fun _ _ => rfl),
            ?_, ?_, ?_,
            CL.frame (st := st₁) (st' := st₂) rfl hp'.chunk_words (fun _ _ => rfl), ?_, hp.size8, hp.bound,
            hp.align_le⟩
          all_goals (simp only [st₂, St.setObj_obj, reduceCtorEq, and_false, and_true, if_false, if_true,
            true_and])
          all_goals first
            | exact hp'.src_alloc | exact hp'.src_free | exact hp'.ctx | exact hp'.row_size
            | exact hp'.row_align | exact hp'.rows | (rw [hf] at hp'; exact hp'.free_head) | exact hv | exact hp'.next
            | exact hp'.chunks | exact hp'.nchunks | rfl

end Valloc.Refine
