import Valloc.Refine.Pool
import Valloc.Refine.Init

/-!
# Counting and reserving rows

`pool_avail_upto` walks at most `k` links of the free list; `pool_reserve`
takes chunks until enough rows are available and pushes their rows on the
free list.
-/

namespace Valloc.Refine

open Valloc.C Valloc.C.Dsl Valloc.Model

/-- A counted loop, by an invariant over the iterations done. -/
theorem execLoop_inv {P : Prog} {X : Ext} {fuel : Nat} {i : String} {w : W} {body : Stmt} {k : Nat}
    (I : Nat → Env → St → Prop)
    (hstep : ∀ j env st, j < k → I j env st →
      ∃ env' st', exec P X fuel (env.set i (.int w j)) st body = .ok (env', st') ∧ I (j + 1) env' st') :
    ∀ d j env st, j + d = k → I j env st →
      ∃ env' st', execLoop P X fuel i w body k j env st = .ok (env', st') ∧ I k env' st' := by
  intro d
  induction d with
  | zero =>
    intro j env st hj h
    rw [execLoop, dif_neg (by omega)]
    exact ⟨env, st, rfl, by rw [← hj]; simpa using h⟩
  | succ d ih =>
    intro j env st hj h
    rw [execLoop, dif_pos (by omega)]
    obtain ⟨env', st', he, h'⟩ := hstep j env st (by omega) h
    rw [he]
    simp only [Res.bind_ok]
    exact ih (j + 1) env' st' (by omega) h'

theorem FL.drop {st : St} {loc : Nat → Nat} : ∀ {l : List Nat} (j : Nat), FL st loc l → FL st loc (l.drop j)
  | [], _, _ => by simp [FL]
  | _ :: _, 0, h => h
  | _ :: l, j + 1, ⟨_, h⟩ => FL.drop (l := l) j h

theorem Env.set_comm {e : Env} {x y : String} {a b : Val} (h : x ≠ y) :
    (e.set x a).set y b = (e.set y b).set x a := by
  funext z; simp only [Env.set]
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all

theorem fresh_length {cfg : PoolCfg} {p : PState} :
    (p.fresh cfg).length = match p.cur with | some _ => cfg.rows - p.next | none => 0 := by
  unfold PState.fresh; cases p.cur <;> simp [PoolCfg.freshFrom]

theorem find_avail_upto : P.find "pool_avail_upto" = some fPoolAvailUpto := by rfl

set_option maxHeartbeats 4000000 in
/-- `pool_avail_upto`: the current chunk's fresh rows, plus the free list's
length up to `k`. -/
theorem avail_upto_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p : PState} (hr : Rep st hid loc s) (hs : Inv s) (hp : PRep st pid hid loc cfg p)
    (hpi : PInv cfg p) (hl : ∀ c ∈ p.chunks, c ∈ s.live) {k : Nat} (hk : k < 2 ^ 64)
    (hcap : (p.fresh cfg).length + p.free.length < 2 ^ 64) :
    callStmt P X (n + 1) "pool_avail_upto" [.obj pid, .int .w64 k] st =
      .ok (.int .w64 ((p.fresh cfg).length + min k p.free.length), st) := by
  have hfl := fresh_length (cfg := cfg) (p := p)
  have hcu := hp.cur
  have hnx := hp.next
  have hrw := hp.rows
  have hfh := hp.free_head
  have hb2 := hp.bound
  have hrows : cfg.rows ≤ cfg.rows * cfg.rowSize := Nat.le_mul_of_pos_right _ cfg.rowSize_pos
  let F := (p.fresh cfg).length
  let L := p.free.length
  let I : Nat → Env → St → Prop := fun j env st' => st' = st ∧
    ∃ e : Env, env = (e.set "a" (.int .w64 (F + min j L))).set "q" (pto st loc (p.free.drop j).head?)
  have hstep : ∀ j env st', j < k → I j env st' →
      ∃ env' st'', exec P X n (env.set "i" (.int .w64 j)) st'
        (when (v "q" !=ᶜ .null) [.assign "a" (v "a" +ᶜ z 1), .assign "q" (.ldp (v "q") (z 0))]) =
        .ok (env', st'') ∧ I (j + 1) env' st'' := by
    rintro j env st' hj ⟨rfl, e, rfl⟩
    cases hd : p.free.drop j with
    | nil =>
      have hjL : L ≤ j := by simpa [L] using hd
      refine ⟨((e.set "a" (.int .w64 (F + min j L))).set "q" (pto st' loc (p.free.drop j).head?)).set "i"
        (.int .w64 j), st', ?_, rfl, e.set "i" (.int .w64 j), ?_⟩
      · rw [hd]
        simp only [when, seqs, List.head?_nil, pto]
        crun
        all_goals try cside
      · have h1 : min (j + 1) L = min j L := by omega
        have h2 : p.free.drop (j + 1) = [] := by simp [List.drop_eq_nil_iff] at hd ⊢; omega
        rw [h1, h2, hd, Env.set_comm (by decide), Env.set_comm (x := "a") (by decide)]
    | cons x rest =>
      have hjL : j < L := by
        have := congrArg List.length hd; simp only [List.length_drop, List.length_cons] at this
        simp only [L]; omega
      have hx : x ∈ p.free := List.mem_of_mem_drop (show x ∈ p.free.drop j by rw [hd]; simp)
      obtain ⟨c, hc, _, _, hpt, hloc, hb, _⟩ := row_facts hr hs hpi hl hp.size8 (a := x) (by simp [hx])
      have hw := (FL.drop j hp.free_words)
      rw [hd] at hw
      obtain ⟨hw0, _⟩ := hw
      have hk' := pto_kind (st := st') (loc := loc) rest.head?
      have hloc' : loc (x + 0) = loc x := rfl
      have hb' : st'.baseOf (loc x) ≤ x := by rw [hloc]; exact hb
      have hw0' : st'.word (x + 0) = pto st' loc rest.head? := hw0
      have hpa : pto st' loc (some x) = pt st' loc x := rfl
      have hF : F + min j L + 1 < 2 ^ 64 := by simp only [F, L] at hjL ⊢; omega
      refine ⟨(((((e.set "a" (.int .w64 (F + min j L))).set "q" (pto st' loc (p.free.drop j).head?)).set "i"
        (.int .w64 j)).set "a" (.int .w64 (F + min j L + 1))).set "q" (pto st' loc rest.head?)), st', ?_, rfl,
        ((e.set "a" (.int .w64 (F + min j L))).set "q" (pto st' loc (p.free.drop j).head?)).set "i"
          (.int .w64 j), ?_⟩
      · rw [hd]
        simp only [when, seqs, List.head?_cons, hpa]
        crun
        all_goals try cside
      · have h1 : min (j + 1) L = min j L + 1 := by omega
        have h2 : p.free.drop (j + 1) = rest := by
          rw [← List.drop_drop, hd]; rfl
        rw [h1, h2, ← Nat.add_assoc]
  have hA : ∃ A, F + min 0 L = A ∧ eval P n st ((Env.empty.set "k" (.int .w64 k)).set "p" (.obj pid))
      (.cond (fld (.var "p") .cur !=ᶜ .null) (fld (.var "p") .rows -ᶜ fld (.var "p") .next) (z 0)) = .ok (.int .w64 A) := by
    simp only [F, Nat.zero_min, Nat.add_zero]
    rw [hfl]
    cases hc : p.cur with
    | none =>
      rw [hc] at hcu; simp only [pto] at hcu
      refine ⟨0, rfl, ?_⟩
      simp only [fld]
      crun
      all_goals try cside
    | some c =>
      rw [hc] at hcu; simp only [pto] at hcu
      have hn2 := (hpi.cur_ok c hc).1
      refine ⟨cfg.rows - p.next, rfl, ?_⟩
      simp only [fld]
      crun
      all_goals try cside
  obtain ⟨A, hAe, hAv⟩ := hA
  have hinit : I 0 ((((Env.empty.set "k" (.int .w64 k)).set "p" (.obj pid)).set "a" (.int .w64 (F + min 0 L))).set "q" (pto st loc (p.free.drop 0).head?)) st :=
    ⟨rfl, ((Env.empty.set "k" (.int .w64 k)).set "p" (.obj pid)), rfl⟩
  obtain ⟨env', st', hloop, hst', e', henv⟩ := execLoop_inv I hstep k 0 _ st (by omega) hinit
  rw [hst'] at hloop
  apply callStmt_ok_res find_avail_upto rfl _ rfl
  · show eval P n st env' (v "a") = _
    rw [henv]
    simp only [F, L]
    crun
    all_goals try cside
  · show exec P X n ((Env.empty.set "k" (.int .w64 k)).set "p" (.obj pid)) st fPoolAvailUpto.body = _
    simp only [fPoolAvailUpto, seqs]
    apply exec_seq (exec_decl hAv)
    apply exec_seq (exec_decl (v := pto st loc p.free.head?) (by simp only [fld]; crun; all_goals try cside))
    apply exec_loop_eval (by crun; all_goals try cside)
    rw [← hAe]
    simpa using hloop

/-- `crun`, also reading variables of an abstract environment from hypotheses. -/
macro "crunv" : tactic =>
  `(tactic| iterate 24 (ceval; (all_goals try cside); (all_goals try (apply Valloc.C.eval_var <;> first | assumption | cside))))

theorem mem_slots_drop {cfg : PoolCfg} {c i x : Nat} (hx : x ∈ (cfg.slots c).drop i) :
    ∃ i', i ≤ i' ∧ i' < cfg.rows ∧ x = c + i' * cfg.rowSize := by
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hx
  simp only [PoolCfg.slots, List.length_map, List.length_range] at hj
  exact ⟨j + i, by omega, hj, by simp [PoolCfg.slots, Nat.add_comm]⟩

theorem slots_drop {cfg : PoolCfg} {c i : Nat} (hi : i < cfg.rows) :
    (cfg.slots c).drop i = (c + i * cfg.rowSize) :: (cfg.slots c).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [PoolCfg.slots]; omega)]
  simp [PoolCfg.slots]

/-- The body of `pool_reserve`'s inner loop. -/
def pushBody : Stmt := seqs [
  .decl .bytes "r" (v "c" +ₚ ((fld p .rows -ᶜ z 1 -ᶜ v "j") *ᶜ fld p .row_size)),
  .stp (v "r") (z 0) (fld p .free_head),
  .setf p .free_head (v "r")]

set_option maxHeartbeats 4000000 in
/-- `pool_reserve`'s inner loop: the rows of the new chunk at `c` go on the
free list, row 0 on top. -/
theorem push_spec {X : Ext} {n : Nat} {st₁ : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {b : Blk} {free : List Nat} {env : Env} (hr : Rep st₁ hid loc s) (hs : Inv s)
    (hb : b ∈ s.live) (hsz : cfg.chunkBytes ≤ b.size)
    (hfree : ∀ a ∈ free, a + 8 ≤ b.addr ∨ b.addr + cfg.rows * cfg.rowSize ≤ a)
    (hfw : FL st₁ loc free) (hfh : st₁.obj pid .free_head 0 = pto st₁ loc free.head?)
    (hrw : st₁.obj pid .rows 0 = .int .w64 cfg.rows) (hrs : st₁.obj pid .row_size 0 = .int .w64 cfg.rowSize)
    (h8 : cfg.rowSize % 8 = 0) (hbd : cfg.rows * cfg.rowSize ≤ 2 ^ 30) (hne : pid ≠ hid)
    (hep : env "p" = .obj pid) (hec : env "c" = pt st₁ loc b.addr) :
    ∃ env' st₂, exec P X n env st₁ (.loop "j" .w64 (fld p .rows) pushBody) = .ok (env', st₂) ∧
      (∀ x, x ≠ "j" → x ≠ "r" → env' x = env x) ∧ st₂.regions = st₁.regions ∧
      (∀ id f i, (id ≠ pid ∨ f ≠ .free_head) → st₂.obj id f i = st₁.obj id f i) ∧
      st₂.obj pid .free_head 0 = pto st₂ loc (cfg.slots b.addr ++ free).head? ∧
      FL st₂ loc (cfg.slots b.addr ++ free) ∧
      (∀ a, (a + 8 ≤ b.addr ∨ b.addr + cfg.rows * cfg.rowSize ≤ a) → st₂.word a = st₁.word a) ∧
      Rep st₂ hid loc s := by
  have hrp := cfg.rows_pos
  have hrsp := cfg.rowSize_pos
  have hrows : cfg.rows ≤ cfg.rows * cfg.rowSize := Nat.le_mul_of_pos_right _ hrsp
  simp only [PoolCfg.chunkBytes] at hsz
  obtain ⟨u, hu, huf, hbu⟩ := hs.live_used hb
  have hu8 := (hs.shape.facts hu).addr8
  have hb8 : b.addr % 8 = 0 := by rw [hbu]; simp [Block.payload, Model.hdr]; omega
  let L : Nat → List Nat := fun jj => (cfg.slots b.addr).drop (cfg.rows - jj) ++ free
  let J : Nat → Env → St → Prop := fun jj env' st' =>
    (∀ x, x ≠ "j" → x ≠ "r" → env' x = env x) ∧ st'.regions = st₁.regions ∧
    (∀ id f i, (id ≠ pid ∨ f ≠ .free_head) → st'.obj id f i = st₁.obj id f i) ∧
    st'.obj pid .free_head 0 = pto st₁ loc (L jj).head? ∧ FL st' loc (L jj) ∧
    (∀ a, (a + 8 ≤ b.addr ∨ b.addr + cfg.rows * cfg.rowSize ≤ a) → st'.word a = st₁.word a) ∧
    Rep st' hid loc s
  have hstep : ∀ jj env' st', jj < cfg.rows → J jj env' st' →
      ∃ env'' st'', exec P X n (env'.set "j" (.int .w64 jj)) st' pushBody = .ok (env'', st'') ∧
        J (jj + 1) env'' st'' := by
    rintro jj env' st' hjj ⟨hev, hreg, hobj, hfh', hfw', hwd, hr'⟩
    have hp' : env' "p" = .obj pid := by rw [hev _ (by decide) (by decide)]; exact hep
    have hc' : env' "c" = pt st₁ loc b.addr := by rw [hev _ (by decide) (by decide)]; exact hec
    have hrw' : st'.obj pid .rows 0 = .int .w64 cfg.rows := by rw [hobj _ _ _ (Or.inr (by decide))]; exact hrw
    have hrs' : st'.obj pid .row_size 0 = .int .w64 cfg.rowSize := by
      rw [hobj _ _ _ (Or.inr (by decide))]; exact hrs
    -- the row written: index rows - 1 - jj
    have hle : (cfg.rows - 1 - jj + 1) * cfg.rowSize ≤ cfg.rows * cfg.rowSize :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hi8 : ((cfg.rows - 1 - jj) * cfg.rowSize) % 8 = 0 := by rw [Nat.mul_mod, h8]; simp
    obtain ⟨hup, hpta, hla, hba, hbb⟩ := hr.live_word hs hb (a := b.addr + (cfg.rows - 1 - jj) * cfg.rowSize)
      (by omega) (by omega) (by omega)
    have hk := pto_kind (st := st₁) (loc := loc) (L jj).head?
    have hjr : jj ≤ cfg.rows - 1 := by omega
    apply Exists.intro; apply Exists.intro; constructor
    · simp only [pushBody, seqs]
      crunv
      all_goals try cside
    · have hL : L (jj + 1) = (b.addr + (cfg.rows - 1 - jj) * cfg.rowSize) :: L jj := by
        simp only [L]
        rw [show cfg.rows - (jj + 1) = cfg.rows - 1 - jj by omega, slots_drop (by omega),
          show cfg.rows - 1 - jj + 1 = cfg.rows - jj by omega]
        rfl
      have hnot : ∀ x ∈ L jj, x ≠ b.addr + (cfg.rows - 1 - jj) * cfg.rowSize := by
        intro x hx e
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨i', hi1, hi2, rfl⟩ := mem_slots_drop hx
          have : i' * cfg.rowSize = (cfg.rows - 1 - jj) * cfg.rowSize := by omega
          have := Nat.eq_of_mul_eq_mul_right hrsp this
          omega
        · have := hfree x hx; omega
      show (∀ x, _) ∧ _
      rw [hL]
      refine ⟨fun x h1 h2 => ?_, hreg, fun id f i hf => ?_, ?_, ⟨?_, ?_⟩, fun a ha => ?_, ?_⟩
      · simp only [Env.set, if_neg h1, if_neg h2]; exact hev x h1 h2
      · simp only [St.setObj_obj, St.write_obj]
        rw [if_neg (by rintro ⟨rfl, rfl, -⟩; simp at hf)]
        exact hobj id f i hf
      · simp [St.setObj, pto]
      · simp only [St.setObj, St.write_word, Nat.add_zero, if_true]
        exact (pto_congr hreg loc _).symm
      · refine FL.frame (st := st') (by rfl) hfw' (fun x hx => ?_)
        simp [St.setObj, hnot x hx]
      · have : a ≠ b.addr + (cfg.rows - 1 - jj) * cfg.rowSize := by omega
        simp only [St.setObj, St.write_word, Nat.add_zero, if_neg this]
        exact hwd a ha
      · rw [show b.addr + (cfg.rows - 1 - jj) * cfg.rowSize + 0 = b.addr + (cfg.rows - 1 - jj) * cfg.rowSize
          from rfl]
        exact (hr'.write_used hs.shape hup _).setObj_other hne _ _ _
  have hL0 : L 0 = free := by simp [L, PoolCfg.slots]
  have hinit : J 0 env st₁ := by
    refine ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, ?_, ?_, fun _ _ => rfl, hr⟩
    · rw [hL0]; exact hfh
    · rw [hL0]; exact hfw
  obtain ⟨env', st₂, hloop, hev, hreg, hobj, hfh₂, hfw₂, hwd, hr₂⟩ :=
    execLoop_inv J hstep cfg.rows 0 env st₁ (by omega) hinit
  have hLr : L cfg.rows = cfg.slots b.addr ++ free := by simp [L]
  rw [hLr] at hfh₂ hfw₂
  refine ⟨env', st₂, ?_, hev, hreg, hobj, by rw [hfh₂, pto_congr hreg], hfw₂, hwd, hr₂⟩
  apply exec_loop_eval _ hloop
  crunv
  all_goals try cside

/-! ## The model's reservation loop, one chunk at a time -/

theorem reserveLoop_succ {cfg : PoolCfg} {H : Type} [Heap H] :
    ∀ (j : Nat) (p : PState) (h : H), reserveLoop cfg p h (j + 1) =
      match reserveLoop cfg p h j with
      | (true, p', h') => reserveLoop cfg p' h' 1
      | (false, p', h') => (false, p', h')
  | 0, p, h => by simp [reserveLoop]
  | j + 1, p, h => by
    rw [reserveLoop, reserveLoop]
    cases takeChunk cfg p h with
    | mk ob h' =>
    cases ob with
    | none => rfl
    | some b => exact reserveLoop_succ j _ _

theorem takeChunk_snd {cfg : PoolCfg} {H : Type} [Heap H] (p : PState) (h : H) :
    (takeChunk cfg p h).2 = (Heap.grow h cfg.chunkBytes cfg.rowAlign).2 := by
  unfold takeChunk
  cases Heap.grow h cfg.chunkBytes cfg.rowAlign with
  | mk o h' => cases o with
    | none => rfl
    | some c => dsimp only; split <;> rfl

/-- On `Tlsf`, a chunk's outcome depends on the state, the growth size, and
the source's answer when the heap asks for one. -/
theorem takeChunk_congr {cfg : PoolCfg} {p : PState} {h₁ h₂ : Tlsf} (hst : h₁.st = h₂.st)
    (hg : h₁.growBytes = h₂.growBytes)
    (ho : h₁.asks cfg.chunkBytes cfg.rowAlign = true → h₁.source.headD none = h₂.source.headD none) :
    (takeChunk cfg p h₁).1 = (takeChunk cfg p h₂).1 ∧ (takeChunk cfg p h₁).2.st = (takeChunk cfg p h₂).2.st := by
  have hask : h₂.asks cfg.chunkBytes cfg.rowAlign = h₁.asks cfg.chunkBytes cfg.rowAlign := by
    simp only [Tlsf.asks, hst]
  have e₁ := tlsf_grow_eq (h := h₁) (o := h₂.source.headD none) cfg.chunkBytes cfg.rowAlign hst hg ho
  have e₂ := tlsf_grow_eq (h := h₂) (o := h₂.source.headD none) cfg.chunkBytes cfg.rowAlign rfl rfl
    (fun _ => rfl)
  have g1 : (Heap.grow h₁ cfg.chunkBytes cfg.rowAlign).1 = (Heap.grow h₂ cfg.chunkBytes cfg.rowAlign).1 :=
    e₁.1.trans e₂.1.symm
  have g2 : (Heap.grow h₁ cfg.chunkBytes cfg.rowAlign).2.st = (Heap.grow h₂ cfg.chunkBytes cfg.rowAlign).2.st :=
    e₁.2.trans e₂.2.symm
  rw [takeChunk_snd, takeChunk_snd]
  refine ⟨?_, g2⟩
  unfold takeChunk
  revert g1 g2
  cases Heap.grow h₁ cfg.chunkBytes cfg.rowAlign with
  | mk o₁ k₁ =>
  cases Heap.grow h₂ cfg.chunkBytes cfg.rowAlign with
  | mk o₂ k₂ =>
  intro g1 g2
  simp only at g1 g2
  subst g1
  cases o₁ with
  | none => rfl
  | some c =>
    have hv : Heap.view k₁ = Heap.view k₂ := by show k₁.st.view = k₂.st.view; rw [g2]
    simp only [hv]
    split <;> rfl

theorem tlsf_takeChunk_source {cfg : PoolCfg} {p : PState} (h : Tlsf) :
    (takeChunk cfg p h).2.source =
      if h.asks cfg.chunkBytes cfg.rowAlign then h.source.tail else h.source := by
  rw [takeChunk_snd]; rfl

theorem tlsf_takeChunk_growBytes {cfg : PoolCfg} {p : PState} (h : Tlsf) :
    (takeChunk cfg p h).2.growBytes = h.growBytes := by
  rw [takeChunk_snd]; rfl

/-- The regions of `s` are among those of `s'`. -/
def Covers (s s' : State) : Prop := ∀ R ∈ s.regions, ∃ R' ∈ s'.regions, R'.toBlk = R.toBlk

theorem Covers.refl {s : State} : Covers s s := fun R hR => ⟨R, hR, rfl⟩

theorem Covers.trans {s₁ s₂ s₃ : State} (h₁ : Covers s₁ s₂) (h₂ : Covers s₂ s₃) : Covers s₁ s₃ := by
  intro R hR
  obtain ⟨R₂, h2, e2⟩ := h₁ R hR
  obtain ⟨R₃, h3, e3⟩ := h₂ R₂ h2
  exact ⟨R₃, h3, e3.trans e2⟩

theorem Covers.of_map {s s' : State} (h : ∀ x ∈ s.regions.map Region.toBlk, x ∈ s'.regions.map Region.toBlk) :
    Covers s s' := by
  intro R hR
  obtain ⟨R', h1, h2⟩ := List.mem_map.1 (h _ (List.mem_map_of_mem hR))
  exact ⟨R', h1, h2⟩

theorem allocGrow_covers {s : State} (hs : Inv s) (n al g : Nat) (src : Nat → Option Nat) :
    Covers s (allocGrow s n al g src).2 := by
  apply Covers.of_map
  intro x hx
  cases he : allocGrow s n al g src with
  | mk o s' =>
  simp only
  cases o with
  | some a =>
    obtain ⟨_, _, rs, _, _, hv⟩ := allocGrow_some hs he
    have : s'.regions.map Region.toBlk = rs ++ s.regions.map Region.toBlk := congrArg View.regions hv
    rw [this]; exact List.mem_append_right _ hx
  | none =>
    obtain ⟨_, hv | ⟨r, _, hv⟩⟩ := allocGrow_none hs he
    · have : s'.regions.map Region.toBlk = s.regions.map Region.toBlk := congrArg View.regions hv
      rw [this]; exact hx
    · have : s'.regions.map Region.toBlk = r :: s.regions.map Region.toBlk := congrArg View.regions hv
      rw [this]; exact List.mem_cons_of_mem _ hx

theorem PtSame.mono {s s' : State} {st st' : St} {loc loc' : Nat → Nat} (h : PtSame s' st st' loc loc')
    (hc : Covers s s') : PtSame s st st' loc loc' := by
  rintro a ⟨R, hR, h1, h2⟩
  obtain ⟨R', hR', e⟩ := hc R hR
  have eb : R'.base = R.base := congrArg Blk.addr e
  have el : R'.len = R.len := congrArg Blk.size e
  exact h a ⟨R', hR', by omega, by omega⟩

/-! ## `pool_reserve`'s outer loop -/

/-- The body of `pool_reserve`'s outer loop. -/
def takeBody : Stmt :=
  when (v "ok" !=ᶜ u 0) [
    declCall .bytes "c" "pool_new_chunk" [p],
    ifelse (v "c" ==ᶜ .null) [.assign "ok" (u 0)] [.loop "j" .w64 (fld p .rows) pushBody]]

/-- After `j` iterations of the outer loop: the C state represents the
model's `reserveLoop` after `j` steps, for every heap whose source begins
with the answers `os` the C's source gave. -/
def RInv (st₀ : St) (s : State) (loc : Nat → Nat) (pid hid g : Nat) (ctx : Val) (cfg : PoolCfg)
    (p₀ : PState) (j : Nat) (env : Env) (st : St) : Prop :=
  env "p" = .obj pid ∧ ∃ (ok : Bool) (sj : State) (pj : PState) (lj : Nat → Nat) (os : List (Option Nat)),
    env "ok" = .int .w32 (if ok then 1 else 0) ∧ Rep st hid lj sj ∧ Inv sj ∧ HeapObj st hid g ctx ∧
    PtSame s st₀ st loc lj ∧ Covers s sj ∧ PRep st pid hid lj cfg pj ∧ PInv cfg pj ∧
    (∀ c ∈ pj.chunks, c ∈ sj.live) ∧ pj.chunks.length ≤ p₀.chunks.length + j ∧
    ∀ h : Tlsf, h.st = s → h.growBytes = g → os <+: h.source →
      ∃ hj : Tlsf, reserveLoop cfg p₀ h j = (ok, pj, hj) ∧ hj.st = sj ∧ hj.growBytes = g ∧
        hj.source = h.source.drop os.length

theorem prefix_headD {os : List (Option Nat)} {o : Option Nat} {l : List (Option Nat)} (h : os ++ [o] <+: l) :
    (l.drop os.length).headD none = o := by
  obtain ⟨t, rfl⟩ := h; simp

set_option maxHeartbeats 8000000 in
/-- One iteration of the outer loop. -/
theorem take_step {X : Ext} {n : Nat} {st₀ : St} {s : State} {loc : Nat → Nat} {pid hid g : Nat} {ctx : Val}
    {cfg : PoolCfg} {p₀ : PState} {j : Nat} {env : Env} {st : St} (hX : SourceOk X)
    (hI : RInv st₀ s loc pid hid g ctx cfg p₀ j env st) (hlen : p₀.chunks.length + j + 1 < 2 ^ 64) :
    ∃ env' st', exec P X (n + 9) (env.set "i" (.int .w64 j)) st takeBody = .ok (env', st') ∧
      RInv st₀ s loc pid hid g ctx cfg p₀ (j + 1) env' st' := by
  obtain ⟨hep, ok, sj, pj, lj, os, hok, hrj, hsj, hHj, hpsj, hcov, hpj, hpij, hlj, hlenj, hmod⟩ := hI
  have hep' : (env.set "i" (.int .w64 j)) "p" = .obj pid := by simp [Env.set, hep]
  have hok' : (env.set "i" (.int .w64 j)) "ok" = .int .w32 (if ok then 1 else 0) := by simp [Env.set, hok]
  cases ok with
  | false =>
    refine ⟨env.set "i" (.int .w64 j), st, ?_, hep', false, sj, pj, lj, os, hok', hrj, hsj, hHj, hpsj, hcov,
      hpj, hpij, hlj, by omega, fun h hst hgb hpre => ?_⟩
    · simp only [takeBody, when, seqs]
      simp only [Bool.false_eq_true, if_false] at hok'
      crunv
      all_goals try cside
    · obtain ⟨hj, hr, h1, h2, h3⟩ := hmod h hst hgb hpre
      exact ⟨hj, by rw [reserveLoop_succ, hr], h1, h2, h3⟩
  | true =>
    simp only [if_true] at hok'
    obtain ⟨v, st₁, l₁, o, hcall, hps, hH₁, hspec⟩ :=
      new_chunk_spec (X := X) (n := n + 1) hrj hsj hHj hpj hpij hlj hX (by omega)
    have hcall' : callStmt P X (n + 9) "pool_new_chunk" [.obj pid] st = .ok (v, st₁) := hcall
    let h₀ : Tlsf := { st := sj, inv := hsj, growBytes := g, source := [o] }
    have hns := hspec h₀ rfl rfl (fun _ => rfl)
    let os' := if h₀.asks cfg.chunkBytes cfg.rowAlign then os ++ [o] else os
    -- any heap with the answers `os'` takes the same chunk as `h₀`
    have hsame : ∀ h : Tlsf, h.st = s → h.growBytes = g → os' <+: h.source →
        ∃ hj : Tlsf, reserveLoop cfg p₀ h j = (true, pj, hj) ∧
          (takeChunk cfg pj hj).1 = (takeChunk cfg pj h₀).1 ∧
          (takeChunk cfg pj hj).2.st = (takeChunk cfg pj h₀).2.st ∧
          (takeChunk cfg pj hj).2.growBytes = g ∧
          (takeChunk cfg pj hj).2.source = h.source.drop os'.length := by
      intro h hst hgb hpre
      have hpre₀ : os <+: h.source := by
        refine List.IsPrefix.trans ?_ hpre
        simp only [os']; split
        · exact List.prefix_append _ _
        · exact List.prefix_refl _
      obtain ⟨hj, hr, h1, h2, h3⟩ := hmod h hst hgb hpre₀
      have hask : hj.asks cfg.chunkBytes cfg.rowAlign = h₀.asks cfg.chunkBytes cfg.rowAlign := by
        simp only [Tlsf.asks, h1, h₀]
      have hc := takeChunk_congr (cfg := cfg) (p := pj) (h₁ := hj) (h₂ := h₀) h1 h2 (fun ha => by
        rw [hask] at ha
        simp only [os', ha, if_true] at hpre
        rw [h3]; exact prefix_headD hpre)
      refine ⟨hj, hr, hc.1, hc.2, by rw [tlsf_takeChunk_growBytes, h2], ?_⟩
      rw [tlsf_takeChunk_source, hask, h3]
      simp only [os']
      split
      · simp [List.tail_drop]
      · rfl
    have hg₀ := tlsf_grow_eq (h := h₀) (o := o) cfg.chunkBytes cfg.rowAlign rfl rfl (fun _ => rfl)
    have hst₀ : ∀ ob h₀', takeChunk cfg pj h₀ = (ob, h₀') →
        h₀'.st = (allocGrow sj cfg.chunkBytes cfg.rowAlign g fun _ => o).2 := by
      intro ob h₀' ht
      have := congrArg (fun x => x.2.st) ht
      simp only at this
      rw [← this, takeChunk_snd]; exact hg₀.2
    cases ht₀ : takeChunk cfg pj h₀ with
    | mk ob h₀' =>
    have hcov' : Covers s h₀'.st := hcov.trans (by rw [hst₀ ob h₀' ht₀]; exact allocGrow_covers hsj _ _ _ _)
    cases ob with
    | none =>
      obtain ⟨hvn, hr₁, hs₁, hl₁, hp₁⟩ := hns.2 h₀' ht₀
      subst hvn
      refine ⟨((env.set "i" (.int .w64 j)).set "c" .null).set "ok" (.int .w32 0), st₁, ?_,
        by simp [Env.set, hep], false, h₀'.st, pj, l₁, os', by simp [Env.set], hr₁, hs₁, hH₁,
        hpsj.trans (hps.mono hcov), hcov', hp₁, hpij, hl₁, by omega, fun h hst hgb hpre => ?_⟩
      · simp only [takeBody, when, ifelse, seqs]
        crunv
        all_goals try cside
      · obtain ⟨hj, hr, hc1, hc2, hc3, hc4⟩ := hsame h hst hgb hpre
        rw [ht₀] at hc1 hc2
        refine ⟨(takeChunk cfg pj hj).2, ?_, hc2, hc3, hc4⟩
        rw [reserveLoop_succ, hr]
        simp only [reserveLoop]
        cases ht : takeChunk cfg pj hj with
        | mk ob' h' =>
        rw [ht] at hc1
        simp only at hc1
        subst hc1
        rfl
    | some b =>
      obtain ⟨hvb, hr₁, hs₁, hbl, hl₁, hpb⟩ := hns.1 b h₀' ht₀
      obtain ⟨_, hal, hsz, hdj, _⟩ := takeChunk_some ht₀
      have hbd := hpb.bound
      -- the old free rows lie outside the new chunk
      have hfree : ∀ a ∈ pj.free, a + 8 ≤ b.addr ∨ b.addr + cfg.rows * cfg.rowSize ≤ a := by
        intro a ha
        obtain ⟨c, hc, hac⟩ := hpij.mem_slots (a := a) (by simp [ha])
        have hw := (slot_within (hpij.chunk_ok c hc).2 hac).1
        have hd := hdj c hc
        have := cfg.rowSize_pos
        simp only [PoolCfg.chunkBytes, Blk.Within, Blk.Disjoint, Blk.stop] at hw hd hsz
        have h8 := hpb.size8
        omega
      have hfw := hpb.free_words
      have hfh := hpb.free_head
      have hep₁ : ((env.set "i" (.int .w64 j)).set "c" v) "p" = .obj pid := by simp [Env.set, hep]
      have hec₁ : ((env.set "i" (.int .w64 j)).set "c" v) "c" = pt st₁ l₁ b.addr := by simp [Env.set, hvb]
      obtain ⟨env₂, st₂, hloop, hev, hreg, hobj, hfh₂, hfw₂, hwd, hr₂⟩ :=
        push_spec (X := X) (n := n + 9) hr₁ hs₁ hbl hsz hfree hfw hfh hpb.rows hpb.row_size hpb.size8 hbd
          hpb.ne hep₁ hec₁
      let pj' : PState := { pj with chunks := b :: pj.chunks, free := cfg.slots b.addr ++ pj.free }
      have hpinv : PInv cfg pj' := by
        have := reserveLoop_pinv (cfg := cfg) (h := h₀) 1 hpij
        simp only [reserveLoop, ht₀] at this
        exact this
      have hvp : v ≠ .null := by rw [hvb]; simp [pt]
      refine ⟨env₂, st₂, ?_, ?_, true, h₀'.st, pj', l₁, os', ?_, hr₂, hs₁, ?_,
        hpsj.trans ((hps.trans (PtSame.of_regions hreg)).mono hcov), hcov', ?_, hpinv, ?_, ?_,
        fun h hst hgb hpre => ?_⟩
      · simp only [takeBody, when, ifelse, seqs]
        rw [hvb] at hcall' hloop
        crunv
        all_goals try cside
      · rw [hev _ (by decide) (by decide)]; exact hep₁
      · rw [hev _ (by decide) (by decide)]; simp [Env.set, hok]
      · refine ⟨?_, ?_, hH₁.ctxu, ?_, hH₁.glt⟩
        all_goals rw [hobj _ _ _ (Or.inl (Ne.symm hpb.ne))]
        · exact hH₁.src
        · exact hH₁.ctxv
        · exact hH₁.grow
      · have ho : ∀ f, f ≠ .free_head → st₂.obj pid f 0 = st₁.obj pid f 0 :=
          fun f hf => hobj _ _ _ (Or.inr hf)
        refine ⟨hpb.ne, ?_, ?_, ?_, ?_, ?_, ?_, hfh₂, hfw₂, ?_, ?_, ?_, ?_, ?_, hpb.size8, hpb.bound,
          hpb.align_le⟩
        all_goals (try rw [ho _ (by decide)])
        · exact hpb.src_alloc
        · exact hpb.src_free
        · exact hpb.ctx
        · exact hpb.row_size
        · exact hpb.row_align
        · exact hpb.rows
        · rw [hpb.cur, pto_congr hreg]
        · exact hpb.next
        · rw [hpb.chunks, pto_congr hreg]
        · refine CL.frame (st := st₁) hreg hpb.chunk_words (fun c hc => hwd _ ?_)
          rcases List.mem_cons.1 hc with rfl | hc
          · right; omega
          · have hd := hdj c hc
            have hcs := (hpij.chunk_ok c hc).2
            simp only [PoolCfg.chunkBytes, Blk.Disjoint, Blk.stop] at hd hcs hsz
            omega
        · exact hpb.nchunks
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hbl
        · exact hl₁ c hc
      · simp only [pj', List.length_cons]; omega
      · obtain ⟨hj, hr, hc1, hc2, hc3, hc4⟩ := hsame h hst hgb hpre
        rw [ht₀] at hc1 hc2
        refine ⟨(takeChunk cfg pj hj).2, ?_, hc2, hc3, hc4⟩
        rw [reserveLoop_succ, hr]
        simp only [reserveLoop]
        cases ht : takeChunk cfg pj hj with
        | mk ob' h' =>
        rw [ht] at hc1
        simp only at hc1
        subst hc1
        rfl

/-! ## `pool_reserve` -/

theorem slots_flatMap_length {cfg : PoolCfg} :
    ∀ cs : List Blk, (cs.flatMap fun c => cfg.slots c.addr).length = cs.length * cfg.rows
  | [] => by simp
  | c :: cs => by
    rw [List.flatMap_cons, List.length_append, slots_flatMap_length cs]
    simp [PoolCfg.slots, Nat.add_mul, Nat.add_comm]

theorem _root_.Valloc.Model.PInv.rows_le {cfg : PoolCfg} {p : PState} (hp : PInv cfg p) :
    (p.fresh cfg).length + p.free.length ≤ p.chunks.length * cfg.rows := by
  have := hp.perm.length_eq
  rw [slots_flatMap_length] at this
  simp only [List.length_append] at this
  omega

theorem find_reserve : P.find "pool_reserve" = some fPoolReserve := by rfl

set_option maxHeartbeats 8000000 in
/-- `pool_reserve` refines `preserve` over the heap, with the region source
as the oracle: `os` are the source's answers, in order. -/
theorem reserve_spec {X : Ext} {n : Nat} {st : St} {pid hid : Nat} {loc : Nat → Nat} {s : State}
    {cfg : PoolCfg} {p₀ : PState} {g : Nat} {ctx : Val} (hr : Rep st hid loc s) (hs : Inv s)
    (hH : HeapObj st hid g ctx) (hp : PRep st pid hid loc cfg p₀) (hpi : PInv cfg p₀)
    (hl : ∀ c ∈ p₀.chunks, c ∈ s.live) (hX : SourceOk X) {k : Nat}
    (hcap : (p₀.chunks.length + k + 1) * cfg.rows < 2 ^ 64) :
    ∃ v st' loc' os, callStmt P X (n + 10) "pool_reserve" [.obj pid, .int .w64 k] st = .ok (v, st') ∧
      PtSame s st st' loc loc' ∧ HeapObj st' hid g ctx ∧
      ∀ h : Tlsf, h.st = s → h.growBytes = g → os <+: h.source →
        v = .int .w32 (if (preserve cfg p₀ h k).1 then 1 else 0) ∧
        Rep st' hid loc' (preserve cfg p₀ h k).2.2.st ∧ Inv (preserve cfg p₀ h k).2.2.st ∧
        (∀ c ∈ (preserve cfg p₀ h k).2.1.chunks, c ∈ (preserve cfg p₀ h k).2.2.st.live) ∧
        PRep st' pid hid loc' cfg (preserve cfg p₀ h k).2.1 ∧
        (preserve cfg p₀ h k).2.2.source = h.source.drop os.length := by
  have hrp := cfg.rows_pos
  have hr0 : cfg.rows ≠ 0 := by omega
  have hkr : k + 1 ≤ (p₀.chunks.length + k + 1) * cfg.rows := by
    have := Nat.mul_le_mul_right cfg.rows (show k + 1 ≤ p₀.chunks.length + k + 1 by omega)
    have h2 : k + 1 ≤ (k + 1) * cfg.rows := Nat.le_mul_of_pos_right _ hrp
    omega
  have hck : p₀.chunks.length + k + 1 ≤ (p₀.chunks.length + k + 1) * cfg.rows :=
    Nat.le_mul_of_pos_right _ hrp
  have hkr2 : k + cfg.rows ≤ (p₀.chunks.length + k + 1) * cfg.rows := by
    have h1 := Nat.mul_le_mul_right cfg.rows (show k + 1 ≤ p₀.chunks.length + k + 1 by omega)
    have h2 : k ≤ k * cfg.rows := Nat.le_mul_of_pos_right _ hrp
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hrk : cfg.rows ≤ (p₀.chunks.length + k + 1) * cfg.rows := Nat.le_mul_of_pos_left _ (by omega)
  have hcr : p₀.chunks.length * cfg.rows ≤ (p₀.chunks.length + k + 1) * cfg.rows :=
    Nat.mul_le_mul_right _ (by omega)
  have hFL := hpi.rows_le
  have hk : k < 2 ^ 64 := by omega
  have hav := avail_upto_spec (X := X) (n := n + 8) hr hs hp hpi hl hk (by omega)
  have hrw := hp.rows
  have hpv : PState.avail cfg p₀ = p₀.free.length + (p₀.fresh cfg).length := rfl
  by_cases hka : k ≤ (p₀.fresh cfg).length + min k p₀.free.length
  · -- enough rows already
    have hpre : ∀ h : Tlsf, preserve cfg p₀ h k = (true, p₀, h) := by
      intro h; unfold preserve; rw [if_pos (by omega)]
    refine ⟨.int .w32 1, st, loc, [], ?_, fun _ _ => rfl, hH, fun h hst _ _ => ?_⟩
    · apply callStmt_ok_res find_reserve rfl _ rfl
      all_goals (try simp only [fPoolReserve])
      all_goals cunfold
      all_goals (try simp only [seqs, when, ifelse])
      crun
      all_goals try cside
    · rw [hpre h, hst]
      exact ⟨rfl, hr, hs, hl, hp, rfl⟩
  · have hmin : min k p₀.free.length = p₀.free.length := by omega
    rw [hmin] at hav hka
    let A := (p₀.fresh cfg).length + p₀.free.length
    let M := (k - A + (cfg.rows - 1)) / cfg.rows
    have hpre : ∀ h : Tlsf, preserve cfg p₀ h k = reserveLoop cfg p₀ h M := by
      intro h; unfold preserve; rw [if_neg (by omega)]
      congr 1; simp only [M, A]; congr 1; omega
    have hMk : M ≤ k := by
      have h1 : (k - A + (cfg.rows - 1)) / cfg.rows < k - A + 1 := by
        rw [Nat.div_lt_iff_lt_mul hrp]
        have := Nat.le_mul_of_pos_right (k - A) hrp
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hmask : mask W.w64 (k - ((PState.fresh cfg p₀).length + p₀.free.length) + (cfg.rows - 1)) =
        k - A + (cfg.rows - 1) := by
      simp only [mask, W.bits]; exact Nat.mod_eq_of_lt (by omega)
    have hinit : RInv st s loc pid hid g ctx cfg p₀ 0
        (((((Env.empty.set "k" (.int .w64 k)).set "p" (.obj pid)).set "ok" (.int .w32 1)).set "a"
          (.int .w64 A)).set "m" (.int .w64 M)) st :=
      ⟨by simp [Env.set], true, s, p₀, loc, [], by simp [Env.set], hr, hs, hH, fun _ _ => rfl, Covers.refl,
        hp, hpi, hl, by omega, fun h hst hgb _ => ⟨h, by simp [reserveLoop], hst, hgb, by simp⟩⟩
    obtain ⟨env', st', hloop, hI⟩ := execLoop_inv (P := P) (X := X) (fuel := n + 9) (i := "i") (w := .w64)
      (body := takeBody) (k := M) (RInv st s loc pid hid g ctx cfg p₀)
      (fun j env st' hj hI => take_step (n := n) hX hI (by omega)) M 0 _ st (by omega) hinit
    obtain ⟨hep, ok, sm, pm, lm, os, hok, hrm, hsm, hHm, hpsm, _, hpm, _, hlm, _, hmod⟩ := hI
    refine ⟨.int .w32 (if ok then 1 else 0), st', lm, os, ?_, hpsm, hHm, fun h hst hgb hpre' => ?_⟩
    · apply callStmt_ok_res find_reserve rfl _ rfl
      · show eval P (n + 9) st' env' (v "ok") = _
        crunv
        all_goals try cside
      · simp only [fPoolReserve, seqs, when, ifelse]
        crunv
        all_goals try cside
        all_goals (try (rw [hmask]; exact binop_div hr0))
        all_goals (try exact exec_loop_eval (by crunv) hloop)
        all_goals (try exact binop_div hr0)
    · obtain ⟨hj, hr', h1, h2, h3⟩ := hmod h hst hgb hpre'
      rw [hpre h, hr']
      subst h1
      exact ⟨rfl, hrm, hsm, hlm, hpm, h3⟩

end Valloc.Refine
