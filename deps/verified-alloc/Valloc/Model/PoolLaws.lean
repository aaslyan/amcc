import Valloc.Model.Pool

/-!
# The pool model is a `Pool`, over any `Heap`

`PoolM H cfg` is a pool state with its invariant. The laws are proved from
the `Heap` laws alone.
-/

namespace Valloc.Model

/-- A pool on heap `H` with configuration `cfg`. -/
def PoolM (H : Type) (cfg : PoolCfg) : Type := { p : PState // PInv cfg p }

section Laws

variable {cfg : PoolCfg} {H : Type} [Heap H]

theorem fresh_congr {p q : PState} (h1 : p.cur = q.cur) (h2 : p.next = q.next) :
    p.fresh cfg = q.fresh cfg := by
  simp [PState.fresh, h1, h2]

theorem not_mem_live_of_mem {p : PState} (hp : PInv cfg p) {a : Nat}
    (ha : a ∈ p.free ++ p.fresh cfg) : a ∉ p.live := by
  intro hl
  have := hp.nodup
  rw [List.append_assoc, List.nodup_append] at this
  exact this.2.2 a hl a ha rfl

theorem palloc_some {p : PState} (hp : PInv cfg p) {h : H} {a : Nat} {p' : PState} {h' : H}
    (hm : palloc cfg p h = (some a, p', h')) :
    a ∉ p.live ∧ p'.live = a :: p.live ∧
    ((h' = h ∧ p'.chunks = p.chunks ∧ p'.avail cfg + 1 = p.avail cfg) ∨
     (p.avail cfg = 0 ∧ p'.avail cfg + 1 = cfg.rows ∧
      ∃ c : Blk, Heap.grow h (cfg.rows * cfg.rowSize + 8) cfg.rowAlign = (some c.addr, h') ∧
        (Heap.view h').live = c :: (Heap.view h).live ∧ p'.chunks = c :: p.chunks)) := by
  unfold palloc at hm
  cases hf : p.free with
  | cons x rest =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨not_mem_live_of_mem hp (by simp [hf]), rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp [PState.avail, PState.fresh, hf]; omega
  | nil =>
    simp only [hf] at hm
    cases hfr : p.fresh cfg with
    | cons y l =>
      simp only [hfr, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨_, _, _, hl⟩ := fresh_cons hfr
      refine ⟨not_mem_live_of_mem hp (by simp [hfr]), rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
      have he : PState.fresh cfg { p with next := p.next + 1, free := [], live := y :: p.live } = l := by
        rw [← hl]; exact fresh_congr rfl rfl
      simp only [PState.avail, hf, hfr, he, List.length_nil, List.length_cons]
      omega
    | nil =>
      simp only [hfr] at hm
      cases ht : takeChunk cfg p h with
      | mk ob h'' =>
      cases ob with
      | none => simp [ht] at hm
      | some b =>
        simp only [ht, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        obtain ⟨halloc, _, hsz, hd, hlive, _⟩ := takeChunk_some ht
        have hrows := cfg.rows_pos
        refine ⟨?_, rfl, Or.inr ⟨by simp [PState.avail, hf, hfr], ?_, b, halloc, hlive, rfl⟩⟩
        · intro hl
          obtain ⟨c, hc, hbc⟩ := hp.mem_slots (a := b.addr) (by simp [hl])
          exact slots_disjoint hsz (hp.chunk_ok c hc).2 (hd c hc)
            (mem_slots.2 ⟨0, hrows, by simp⟩) hbc
        · simp [PState.avail, PState.fresh, PoolCfg.freshFrom]; omega

theorem palloc_avail {p : PState} {h : H} (hav : 0 < p.avail cfg) :
    ∃ a p', palloc cfg p h = (some a, p', h) := by
  unfold palloc
  cases hf : p.free with
  | cons x rest => exact ⟨_, _, rfl⟩
  | nil =>
    cases hfr : p.fresh cfg with
    | cons y l => exact ⟨_, _, rfl⟩
    | nil => simp [PState.avail, hf, hfr] at hav

theorem palloc_none {p : PState} {h : H} (hwf : View.WF (Heap.view h)) (hl : Linked p.view h)
    {p' : PState} {h' : H} (hm : palloc cfg p h = (none, p', h')) :
    p.avail cfg = 0 ∧ p' = p ∧ Heap.grow h (cfg.rows * cfg.rowSize + 8) cfg.rowAlign = (none, h') := by
  unfold palloc at hm
  cases hf : p.free with
  | cons x rest => simp [hf] at hm
  | nil =>
    simp only [hf] at hm
    cases hfr : p.fresh cfg with
    | cons y l => simp [hfr] at hm
    | nil =>
      simp only [hfr] at hm
      cases ht : takeChunk cfg p h with
      | mk ob h'' =>
      cases ob with
      | some b => simp [ht] at hm
      | none =>
        simp only [ht, Prod.mk.injEq] at hm
        obtain ⟨-, rfl, rfl⟩ := hm
        exact ⟨by simp [PState.avail, hf, hfr], rfl, takeChunk_none hwf hl ht⟩

/-- What the reservation loop does. -/
theorem reserveLoop_spec : ∀ (m : Nat) {p : PState} {h : H}, View.WF (Heap.view h) →
    Linked p.view h → ∀ {b : Bool} {p' : PState} {h' : H}, reserveLoop cfg p h m = (b, p', h') →
    (b = true → p'.avail cfg = p.avail cfg + m * cfg.rows) ∧
    (b = false → ∃ h₀, View.WF (Heap.view h₀) ∧
      Heap.grow h₀ (cfg.rows * cfg.rowSize + 8) cfg.rowAlign = (none, h')) ∧
    p'.live = p.live ∧
    ∃ cs rs, p'.chunks = cs ++ p.chunks ∧
      Heap.view h' = ⟨rs ++ (Heap.view h).regions, cs ++ (Heap.view h).live⟩
  | 0, p, h, _, _, b, p', h', hr => by
    simp only [reserveLoop, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨fun _ => by simp, fun hb => by simp at hb, rfl, [], [], rfl, by simp⟩
  | m + 1, p, h, hwf, hl, b, p', h', hr => by
    unfold reserveLoop at hr
    cases ht : takeChunk cfg p h with
    | mk ob h₁ =>
    cases ob with
    | none =>
      simp only [ht, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      have hg := takeChunk_none hwf hl ht
      refine ⟨fun hb => by simp at hb, fun _ => ⟨h, hwf, hg⟩, rfl, [], ?_⟩
      rcases Heap.grow_none h _ _ _ hg with ⟨_, hv | ⟨r, _, hv⟩⟩
      · exact ⟨[], rfl, by rw [hv]; simp⟩
      · exact ⟨[r], rfl, by rw [hv]; simp⟩
    | some c =>
      simp only [ht] at hr
      obtain ⟨halloc, _, _, _, hlive, rs₁, hreg⟩ := takeChunk_some ht
      have hwf₁ := Heap.wf_grow h _ _ _ _ hwf halloc
      let p₁ : PState := { p with chunks := c :: p.chunks, free := cfg.slots c.addr ++ p.free }
      have hl₁ : Linked p₁.view h₁ := by
        intro x hx
        simp only [p₁, PState.view, List.mem_cons] at hx
        rw [hlive]
        rcases hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (hl x hx)
      obtain ⟨h1, h2, h3, cs, rs, h4, h5⟩ := reserveLoop_spec m hwf₁ hl₁ hr
      refine ⟨fun hb => ?_, h2, h3, cs ++ [c], rs ++ rs₁, by rw [h4]; simp [p₁], ?_⟩
      · rw [h1 hb]
        have hf1 : PState.fresh cfg p₁ = PState.fresh cfg p := fresh_congr rfl rfl
        have : p₁.avail cfg = p.avail cfg + cfg.rows := by
          unfold PState.avail
          rw [hf1]
          simp only [p₁, List.length_append, PoolCfg.slots, List.length_map, List.length_range]
          omega
        rw [this, Nat.add_mul, Nat.one_mul]
        omega
      · rw [h5, hlive, hreg]
        simp

theorem preserve_spec {p : PState} {h : H} (hwf : View.WF (Heap.view h)) (hl : Linked p.view h)
    {k : Nat} {b : Bool} {p' : PState} {h' : H} (hr : preserve cfg p h k = (b, p', h')) :
    (b = true → k ≤ p'.avail cfg) ∧
    (b = false → ∃ h₀, View.WF (Heap.view h₀) ∧
      Heap.grow h₀ (cfg.rows * cfg.rowSize + 8) cfg.rowAlign = (none, h')) ∧
    p'.live = p.live ∧
    ∃ cs rs, p'.chunks = cs ++ p.chunks ∧
      Heap.view h' = ⟨rs ++ (Heap.view h).regions, cs ++ (Heap.view h).live⟩ := by
  unfold preserve at hr
  split at hr
  · next hk =>
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨fun _ => hk, fun hb => by simp at hb, rfl, [], [], rfl, by simp⟩
  · next hk =>
    obtain ⟨h1, h2, h3, h4⟩ := reserveLoop_spec _ hwf hl hr
    refine ⟨fun hb => ?_, h2, h3, h4⟩
    rw [h1 hb]
    have hrows := cfg.rows_pos
    have := Nat.div_add_mod (k - p.avail cfg + cfg.rows - 1) cfg.rows
    have := Nat.mod_lt (k - p.avail cfg + cfg.rows - 1) hrows
    rw [Nat.mul_comm]
    omega

/-- Freeing every chunk erases exactly the chunks from the heap's live blocks. -/
theorem destroy_spec : ∀ {cs : List Blk} {h : H}, View.WF (Heap.view h) →
    (∀ c ∈ cs, c ∈ (Heap.view h).live) → cs.Pairwise Blk.Disjoint → (∀ c ∈ cs, 0 < c.size) →
    Heap.view (cs.foldl (fun h c => Heap.free h c.addr) h) =
      { Heap.view h with live := cs.foldl (fun l c => l.erase c) (Heap.view h).live }
  | [], h, _, _, _, _ => by simp
  | c :: cs, h, hwf, hin, hd, hpos => by
    simp only [List.foldl_cons]
    have hv := Heap.free_view h c (hin c (by simp))
    have hwf' := Heap.wf_free h c hwf (hin c (by simp))
    rw [List.pairwise_cons] at hd
    have ih := destroy_spec (cs := cs) (h := Heap.free h c.addr) hwf'
      (by
        intro d hdm
        rw [hv]
        apply (List.mem_erase_of_ne _).2 (hin d (by simp [hdm]))
        intro he; subst he
        have hdd := hd.1 d hdm
        have hp := hpos d (by simp [hdm])
        simp only [Blk.Disjoint, Blk.stop] at hdd; omega)
      hd.2 (fun d hdm => hpos d (by simp [hdm]))
    rw [ih, hv]

end Laws

instance (H : Type) [Heap H] (cfg : PoolCfg) : Pool (PoolM H cfg) H where
  rowSize := cfg.rowSize
  rowAlign := cfg.rowAlign
  rows := cfg.rows
  view p := p.1.view
  avail p := p.1.avail cfg
  empty := ⟨PState.empty, empty_pinv⟩
  alloc p h := ((palloc cfg p.1 h).1, ⟨(palloc cfg p.1 h).2.1, palloc_pinv p.2 rfl⟩,
    (palloc cfg p.1 h).2.2)
  free p a := ⟨pfree p.1 a, pfree_pinv p.2 a⟩
  reserve p h k := ((preserve cfg p.1 h k).1, ⟨(preserve cfg p.1 h k).2.1, preserve_pinv p.2 h k⟩,
    (preserve cfg p.1 h k).2.2)
  destroy p h := (⟨PState.empty, empty_pinv⟩, (pdestroy p.1 h).2)
  rowSize_pos := cfg.rowSize_pos
  rows_pos := cfg.rows_pos
  rowAlign_pow2 := cfg.rowAlign_pow2
  empty_view := rfl
  avail_empty := rfl
  alloc_some := by
    intro p h a p' h' _ _ hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨h1, rfl, rfl⟩ := hm
    exact palloc_some p.2 (Prod.ext h1 rfl)
  alloc_avail := by
    intro p h _ _ hav
    obtain ⟨a, p', hm⟩ := palloc_avail (cfg := cfg) (p := p.1) (h := h) hav
    refine ⟨a, ⟨p', palloc_pinv p.2 hm⟩, ?_⟩
    apply Prod.ext
    · show (palloc cfg p.1 h).1 = _; rw [hm]
    · apply Prod.ext
      · apply Subtype.ext; show (palloc cfg p.1 h).2.1 = _; rw [hm]
      · show (palloc cfg p.1 h).2.2 = _; rw [hm]
  alloc_none := by
    intro p h p' h' hwf hl hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨h1, rfl, rfl⟩ := hm
    obtain ⟨a1, a2, a3⟩ := palloc_none hwf hl (Prod.ext h1 rfl)
    exact ⟨a1, Subtype.ext a2, a3⟩
  free_view := by
    intro p a ha
    show PState.view (pfree p.1 a) = _ ∧ PState.avail cfg (pfree p.1 a) = _
    unfold pfree
    rw [if_pos (show a ∈ p.1.live from ha)]
    exact ⟨rfl, by simp [PState.avail, PState.fresh]; omega⟩
  reserve_view := by
    intro p h k b p' h' hwf hl hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    obtain ⟨_, _, h3, h4⟩ := preserve_spec (cfg := cfg) hwf hl (k := k) rfl
    exact ⟨h3, h4⟩
  reserve_ok := by
    intro p h k p' h' hwf hl hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨hb, rfl, rfl⟩ := hr
    exact (preserve_spec (cfg := cfg) hwf hl (k := k) rfl).1 hb
  reserve_fail := by
    intro p h k p' h' hwf hl hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨hb, rfl, rfl⟩ := hr
    exact (preserve_spec (cfg := cfg) hwf hl (k := k) rfl).2.1 hb
  destroy_view := by
    intro p h p' h' hwf hl hd
    simp only [Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    refine ⟨rfl, rfl, ?_⟩
    exact destroy_spec hwf hl p.2.disjoint (fun c hc => by
      have := (p.2.chunk_ok c hc).2; unfold PoolCfg.chunkBytes at this; omega)
  rows_in_chunks := by
    intro p a ha
    obtain ⟨c, hc, hac⟩ := p.2.mem_slots (a := a) (by simp [PState.view] at ha; simp [ha])
    exact ⟨c, hc, slot_within (p.2.chunk_ok c hc).2 hac⟩
  row_aligned := by
    intro p a ha
    obtain ⟨c, hc, hac⟩ := p.2.mem_slots (a := a) (by simp [PState.view] at ha; simp [ha])
    obtain ⟨i, _, rfl⟩ := mem_slots.1 hac
    have h1 := (p.2.chunk_ok c hc).1
    have h2 := cfg.aligned
    rw [Nat.add_mod, h1, Nat.mul_mod, h2]
    simp
  rows_nodup := by
    intro p
    have := p.2.nodup
    rw [List.append_assoc, List.nodup_append] at this
    exact this.1

end Valloc.Model
