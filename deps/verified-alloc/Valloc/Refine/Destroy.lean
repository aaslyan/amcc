import Valloc.Refine.Reserve

/-!
# `pool_destroy` gives every chunk back

The loop unlinks the chunk list's head and frees it through the chunk
source (`tlsf_free`); the pool is then empty.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

theorem find_chunk_free : P.find "tlsf_chunk_free_" = some fChunkFree := by rfl

/-- The heap's chunk source frees with `tlsf_free`. -/
theorem chunk_free_call {X : Ext} {n : Nat} {st st' : St} {hid : Nat} {q : Val}
    (h : callStmt P X (n + 5) "tlsf_free" [.obj hid, q] st = .ok (.unit, st')) (hq : q ≠ .undef) :
    callStmt P X (n + 6) "tlsf_chunk_free_" [.obj hid, q] st = .ok (.unit, st') := by
  apply callStmt_ok_void find_chunk_free rfl _ rfl
  all_goals (try simp only [fChunkFree])
  all_goals cunfold
  crun
  all_goals try cside

/-- `free_spec` for a live block of the heap, by its address. -/
theorem free_live_spec {X : Ext} {n : Nat} {st : St} {hid : Nat} {loc : Nat → Nat} {s : State}
    (hr : Rep st hid loc s) (hs : Inv s) {c : Blk} (hc : c ∈ s.live) :
    ∃ st', callStmt P X (n + 5) "tlsf_free" [.obj hid, pt st loc c.addr] st = .ok (.unit, st') ∧
      Rep st' hid loc (release s c.addr) ∧
      (∀ a, UsedPayloadBut s (c.addr - 16) a → st'.word a = st.word a) ∧ ObjFrame hid st st' ∧
      st'.regions = st.regions := by
  obtain ⟨u, hu, huf, rfl⟩ := hs.live_used hc
  obtain ⟨R, hR, huR⟩ := List.mem_flatMap.1 hu
  obtain ⟨rp, rq, hreg⟩ := List.append_of_mem hR
  obtain ⟨bp, bq, hblk⟩ := List.append_of_mem huR
  have := free_spec (X := X) (n := n) hr hs hreg hblk huf
  simpa [Block.payload, Model.hdr] using this

/-- A word of a live block other than the one at `c` is in a used payload
other than `c`'s block. -/
theorem usedBut_of_live {s : State} (hs : Inv s) {c d : Blk} (hc16 : 16 ≤ c.addr) (hd : d ∈ s.live)
    (hne : d.addr ≠ c.addr)
    {a : Nat} (h1 : d.addr ≤ a) (h2 : a + 8 ≤ d.addr + d.size) : UsedPayloadBut s (c.addr - 16) a := by
  obtain ⟨u, hu, huf, rfl⟩ := hs.live_used hd
  have hu16 : u.addr + 16 ≠ c.addr := by simpa [Block.payload, Model.hdr] using hne
  have := (hs.shape.facts hu).addr8
  refine ⟨u, hu, huf, ?_, ?_, ?_⟩ <;> unfold Block.stop Block.payload Model.hdr at * <;> simp only at * <;> omega

/-- Freeing the chunks one by one. -/
def releaseAll (s : State) (cs : List Blk) : State := cs.foldl (fun s c => release s c.addr) s

theorem tlsf_free_fold : ∀ (cs : List Blk) (h : Tlsf),
    (cs.foldl (fun h c => Heap.free h c.addr) h).st = releaseAll h.st cs ∧
      (cs.foldl (fun h c => Heap.free h c.addr) h).growBytes = h.growBytes ∧
      (cs.foldl (fun h c => Heap.free h c.addr) h).source = h.source
  | [], h => ⟨rfl, rfl, rfl⟩
  | c :: cs, h => by
    simp only [List.foldl_cons, releaseAll]
    exact tlsf_free_fold cs (Heap.free h c.addr)

theorem releaseAll_inv : ∀ {s : State} (cs : List Blk), Inv s → Inv (releaseAll s cs)
  | _, [], hs => hs
  | _, _ :: cs, hs => releaseAll_inv cs (release_inv hs _)

theorem releaseAll_take_succ {s : State} {cs : List Blk} {j : Nat} {c : Blk} {rest : List Blk}
    (hd : cs.drop j = c :: rest) :
    releaseAll s (cs.take (j + 1)) = release (releaseAll s (cs.take j)) c.addr := by
  have : cs.take (j + 1) = cs.take j ++ [c] := by
    rw [List.take_add_one, ← List.head?_drop, hd]; rfl
  rw [this]; simp [releaseAll, List.foldl_append]

/-- The body of `pool_destroy`'s loop. -/
def dropBody : Stmt := seqs [
  .decl .bytes "c" (fld p .chunks),
  .setf p .chunks (.ldp (v "c") (fld p .rows *ᶜ fld p .row_size)),
  .icall none (fld p .src_free) [fld p .ctx, v "c"]]

/-- The heap object's fields other than its lists and bitmaps are unchanged. -/
def HeapF (hid : Nat) (st st' : St) : Prop :=
  ∀ f i, (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap) → st'.obj hid f i = st.obj hid f i

/-- After `j` iterations: the first `j` chunks are freed. -/
def DInv (st : St) (s : State) (loc : Nat → Nat) (pid hid : Nat) (cfg : PoolCfg) (cs : List Blk)
    (j : Nat) (env : Env) (st' : St) : Prop :=
  env "p" = .obj pid ∧ st'.regions = st.regions ∧ Rep st' hid loc (releaseAll s (cs.take j)) ∧
  (∀ c ∈ cs.drop j, c ∈ (releaseAll s (cs.take j)).live) ∧
  st'.obj pid .chunks 0 = pto st' loc ((cs.drop j).head?.map Blk.addr) ∧ CL st' loc cfg (cs.drop j) ∧
  (∀ f, f ≠ .chunks → st'.obj pid f 0 = st.obj pid f 0) ∧ HeapF hid st st'

set_option maxHeartbeats 4000000 in
theorem drop_step {X : Ext} {n : Nat} {st : St} {s : State} {loc : Nat → Nat} {pid hid : Nat} {cfg : PoolCfg}
    {p₀ : PState} (hs : Inv s) (hp : PRep st pid hid loc cfg p₀) (hpi : PInv cfg p₀) {j : Nat} {env : Env}
    {st' : St} (hj : j < p₀.chunks.length) (hI : DInv st s loc pid hid cfg p₀.chunks j env st') :
    ∃ env' st'', exec P X (n + 6) (env.set "i" (.int .w64 j)) st' dropBody = .ok (env', st'') ∧
      DInv st s loc pid hid cfg p₀.chunks (j + 1) env' st'' := by
  obtain ⟨hep, hreg, hr', hlv, hch, hcl, hpf, hhf⟩ := hI
  have hsj := releaseAll_inv (p₀.chunks.take j) hs
  cases hd : p₀.chunks.drop j with
  | nil => simp at hd; omega
  | cons c rest =>
  rw [hd] at hlv hch hcl
  obtain ⟨hw, hcl'⟩ := hcl
  have hc := hlv c (by simp)
  have hcm : c ∈ p₀.chunks := List.mem_of_mem_drop (show c ∈ p₀.chunks.drop j by rw [hd]; simp)
  have hcs := (hpi.chunk_ok c hcm).2
  simp only [PoolCfg.chunkBytes] at hcs
  have h8 : (cfg.rows * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, hp.size8]; simp
  obtain ⟨u, hu, huf, hcu⟩ := hsj.live_used hc
  have hu8 := (hsj.shape.facts hu).addr8
  have hc8 : c.addr % 8 = 0 := by rw [hcu]; simp [Block.payload, Model.hdr]; omega
  have hc16 : 16 ≤ c.addr := by rw [hcu]; simp [Block.payload, Model.hdr]
  obtain ⟨_, hpta, hla, hba, hbb⟩ := hr'.live_word hsj hc (a := c.addr + cfg.rows * cfg.rowSize)
    (by omega) (by omega) (by omega)
  -- the others are distinct from `c`
  have hpw : (c :: rest).Pairwise Blk.Disjoint := by
    rw [← hd]; exact hpi.disjoint.sublist (List.drop_sublist _ _)
  have hne : ∀ d ∈ rest, d.addr ≠ c.addr := by
    intro d hdm e
    have h1 := (List.pairwise_cons.1 hpw).1 d hdm
    have hdm' : d ∈ p₀.chunks := List.mem_of_mem_drop (show d ∈ p₀.chunks.drop j by rw [hd]; simp [hdm])
    have h2 := (hpi.chunk_ok d hdm').2
    simp only [PoolCfg.chunkBytes, Blk.Disjoint, Blk.stop] at h1 h2
    omega
  let st₁ := st'.setObj pid .chunks 0 (pto st' loc (rest.head?.map Blk.addr))
  have hr₁ : Rep st₁ hid loc (releaseAll s (p₀.chunks.take j)) := hr'.setObj_other hp.ne _ _ _
  obtain ⟨st₂, hfree, hr₂, hw₂, hof₂, hreg₂⟩ := free_live_spec (X := X) (n := n) hr₁ hsj hc
  have hpt₁ : pt st₁ loc c.addr = pt st' loc c.addr := pt_congr rfl loc _
  rw [hpt₁] at hfree
  have hcall := chunk_free_call hfree (by simp [pt])
  have hsrc : st₁.obj pid .src_free 0 = .fn "tlsf_chunk_free_" := by
    simp only [st₁, St.setObj_obj]; simp; rw [hpf _ (by decide)]; exact hp.src_free
  have hctx : st₁.obj pid .ctx 0 = .obj hid := by
    simp only [st₁, St.setObj_obj]; simp; rw [hpf _ (by decide)]; exact hp.ctx
  have hctx' : st'.obj pid .ctx 0 = .obj hid := by rw [hpf _ (by decide)]; exact hp.ctx
  have hsrc' : st'.obj pid .src_free 0 = .fn "tlsf_chunk_free_" := by
    rw [hpf _ (by decide)]; exact hp.src_free
  have hrw : st'.obj pid .rows 0 = .int .w64 cfg.rows := by rw [hpf _ (by decide)]; exact hp.rows
  have hrs : st'.obj pid .row_size 0 = .int .w64 cfg.rowSize := by rw [hpf _ (by decide)]; exact hp.row_size
  have hbd := hp.bound
  have hk := pto_kind (st := st') (loc := loc) (rest.head?.map Blk.addr)
  have hch' : st'.obj pid .chunks 0 = pt st' loc c.addr := hch
  refine ⟨(env.set "i" (.int .w64 j)).set "c" (pt st' loc c.addr), st₂, ?_, ?_⟩
  · have henv : env = env.set "p" (.obj pid) := by
      funext x; simp only [Env.set]; split
      · next h => rw [h]; exact hep
      · rfl
    rw [henv]
    simp only [dropBody, seqs]
    crunv
    all_goals try cside
  · have hdr : p₀.chunks.drop (j + 1) = rest := by rw [← List.drop_drop, hd]; rfl
    have hrel := releaseAll_take_succ (s := s) hd
    obtain ⟨_, hlive, _⟩ := release_live hsj hc
    have ho₂ : ∀ f i, (pid ≠ hid ∨ (f ≠ .heads ∧ f ≠ .sl_bitmap ∧ f ≠ .fl_bitmap)) →
        st₂.obj pid f i = st₁.obj pid f i := fun f i h => hof₂ pid f i h
    have hreg₂' : st₂.regions = st'.regions := hreg₂
    have hwd : ∀ d ∈ rest, st₂.word (d.addr + cfg.rows * cfg.rowSize) = st'.word (d.addr + cfg.rows * cfg.rowSize) := by
      intro d hdm
      have hdm' : d ∈ p₀.chunks := List.mem_of_mem_drop (show d ∈ p₀.chunks.drop j by rw [hd]; simp [hdm])
      have h2 := (hpi.chunk_ok d hdm').2
      simp only [PoolCfg.chunkBytes] at h2
      exact hw₂ _ (usedBut_of_live hsj hc16 (hlv d (by simp [hdm])) (hne d hdm) (by omega) (by omega))
    refine ⟨by simp [Env.set, hep], hreg₂'.trans hreg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrel]; exact hr₂
    · rw [hdr, hrel, hlive]
      intro d hdm
      exact (List.mem_erase_of_ne (fun e => hne d hdm (by rw [e]))).2 (hlv d (by simp [hdm]))
    · rw [hdr, ho₂ _ _ (Or.inl hp.ne)]
      simp only [st₁, St.setObj_obj]; simp
      exact (pto_congr hreg₂' loc _).symm
    · rw [hdr]
      exact CL.frame (st := st') hreg₂' hcl' hwd
    · intro f hf
      rw [ho₂ _ _ (Or.inl hp.ne)]
      simp only [st₁, St.setObj_obj]; simp [hf]
      exact hpf f hf
    · intro f i hf
      rw [hof₂ hid f i (Or.inr hf)]
      simp only [st₁, St.setObj_obj]; simp [Ne.symm hp.ne]
      exact hhf f i hf

theorem find_destroy : P.find "pool_destroy" = some fPoolDestroy := by rfl

set_option maxHeartbeats 4000000 in
/-- `pool_destroy` refines `pdestroy`: every chunk goes back to the heap,
and the pool is empty. -/
theorem pool_destroy_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p₀ : PState} {g : Nat} {ctx : Val} (hr : Rep st hid loc s) (hs : Inv s)
    (hH : HeapObj st hid g ctx) (hp : PRep st pid hid loc cfg p₀) (hpi : PInv cfg p₀)
    (hl : ∀ c ∈ p₀.chunks, c ∈ s.live) :
    ∃ st', callStmt P X (n + 7) "pool_destroy" [.obj pid] st = .ok (.unit, st') ∧
      st'.regions = st.regions ∧ HeapObj st' hid g ctx ∧
      ∀ h : Tlsf, h.st = s →
        Rep st' hid loc (pdestroy p₀ h).2.st ∧ Inv (pdestroy p₀ h).2.st ∧
        PRep st' pid hid loc cfg (pdestroy p₀ h).1 ∧
        (pdestroy p₀ h).2.growBytes = h.growBytes ∧ (pdestroy p₀ h).2.source = h.source := by
  have hinit : DInv st s loc pid hid cfg p₀.chunks 0
      ((Env.empty.set "p" (.obj pid)).set "n" (.int .w64 p₀.chunks.length)) st :=
    ⟨by simp [Env.set], rfl, by simpa [releaseAll] using hr, by simpa [releaseAll] using hl,
      by simpa using hp.chunks, by simpa using hp.chunk_words, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨env', st', hloop, hep, hreg, hr', _, hch, _, hpf, hhf⟩ :=
    execLoop_inv (P := P) (X := X) (fuel := n + 6) (i := "i") (w := .w64) (body := dropBody)
      (k := p₀.chunks.length) (DInv st s loc pid hid cfg p₀.chunks)
      (fun j env st' hj hI => drop_step hs hp hpi hj hI) p₀.chunks.length 0 _ st (by omega) hinit
  simp only [List.take_length, List.drop_length] at hr' hch
  have henv : env' = env'.set "p" (.obj pid) := by
    funext x; simp only [Env.set]; split
    · next h => rw [h]; exact hep
    · rfl
  have hnc := hp.nchunks
  apply Exists.intro
  refine ⟨?_, ?_, ?_, fun h hst => ?_⟩
  · apply callStmt_ok_void find_destroy rfl _ rfl
    show exec P X (n + 6) (Env.empty.set "p" (.obj pid)) st fPoolDestroy.body = _
    simp only [fPoolDestroy, seqs]
    apply exec_seq (exec_decl (by crun; all_goals try cside))
    apply exec_seq (exec_loop_eval (by crun; all_goals try cside) hloop)
    rw [henv]
    crun
    all_goals try cside
  · exact hreg
  · refine ⟨?_, ?_, hH.ctxu, ?_, hH.glt⟩
    all_goals (simp only [St.setObj_obj]; simp [Ne.symm hp.ne])
    · rw [hhf _ _ ⟨by decide, by decide, by decide⟩]; exact hH.src
    · rw [hhf _ _ ⟨by decide, by decide, by decide⟩]; exact hH.ctxv
    · rw [hhf _ _ ⟨by decide, by decide, by decide⟩]; exact hH.grow
  · obtain ⟨h1, h2, h3⟩ := tlsf_free_fold p₀.chunks h
    have hpd : (pdestroy p₀ h).2.st = releaseAll s p₀.chunks := by
      show (p₀.chunks.foldl (fun h c => Heap.free h c.addr) h).st = _
      rw [h1, hst]
    refine ⟨?_, ?_, ?_, h2, h3⟩
    · rw [hpd]
      exact (((((hr'.setObj_other hp.ne _ _ _).setObj_other hp.ne _ _ _).setObj_other hp.ne _ _ _).setObj_other
        hp.ne _ _ _).setObj_other hp.ne _ _ _)
    · rw [hpd]; exact releaseAll_inv _ hs
    · show PRep _ pid hid loc cfg PState.empty
      refine ⟨hp.ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_, trivial, ?_, hp.size8, hp.bound,
        hp.align_le⟩
      all_goals (simp only [St.setObj_obj, PState.empty]; simp [pto])
      all_goals (try rw [hpf _ (by decide)])
      · exact hp.src_alloc
      · exact hp.src_free
      · exact hp.ctx
      · exact hp.row_size
      · exact hp.row_align
      · exact hp.rows

end Valloc.Refine
