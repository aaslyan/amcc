import Amcc.Gen.ThashRemove
import Amcc.Gen.TpoolProof

/-!
# `Thash`: pushing on a chain, and growth

* `push`: a row put at the head of chain `kk` of a block — its link takes
  the old head, the slot takes the row. `InsertMaybe` does it once; the
  rehash inside `AbsReserve` does it for every row.
* `absReserve_spec`: `AbsReserve(n)` with `n ≤ 2^30`. If the buckets already
  number at least `n`, nothing changes. Otherwise it asks the allocator for
  the next power of two at least `n` (at least 4) of `NULL` slots: refused,
  the call traps (`amc`'s `FatalErrorExit`); granted, every row is pushed on
  its new chain by its stored hash, the old block is freed, and the memory
  holds the same set with the new buckets. It traps only when the buckets
  were too few, and with enough of them it returns the memory unchanged.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.ThashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)

/-- The block `N` holds the heads of the chains `chs`, each linked through `f`. -/
def ChainsAt (m : Mem) (f : Ident) (N : Nat) (chs : List (List Path)) : Prop :=
  readMem m ⟨.blk N, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?))) ∧
    ∀ i (h : i < chs.length), Chain m f chs[i].head? chs[i]

/-- The memory after pushing `r` on chain `kk`: link, then slot. -/
def pushM (m : Mem) (f : Ident) (N : Nat) (chs : List (List Path)) (kk : Nat) (r : Path) : Mem :=
  wrA (wrP m r f (encPtr (chs[kk]?.getD []).head?)) N (chs.map (fun ch => encPtr ch.head?)) kk (.ptr r)

/-- **Pushing a row on a chain.** A row on no chain, outside the block,
separate from every chained row, goes to the head of chain `kk`; nothing
else changes but its link and the block. -/
theorem push {m : Mem} {f : Ident} {N : Nat} {chs : List (List Path)} (hc : ChainsAt m f N chs)
    {kk : Nat} (hk : kk < chs.length) {r : Path} (hr : r ∉ chs.flatten) (hrs : (rdP m r f).isSome)
    (hrN : r.root ≠ .blk N) (hsep : ∀ x ∈ chs.flatten, Sep r x) (hxN : ∀ x ∈ chs.flatten, x.root ≠ .blk N) :
    ChainsAt (pushM m f N chs kk r) f N (chs.set kk (r :: chs[kk])) ∧
      ∀ P, P.root ≠ .blk N → (fldPath r f).overlaps P = false → readMem (pushM m f N chs kk r) P = readMem m P := by
  obtain ⟨hblk, hch⟩ := hc
  have hget : (chs[kk]?.getD []) = chs[kk] := by rw [List.getElem?_eq_getElem hk]; rfl
  -- a chained row's link is kept
  have hkeep : ∀ x ∈ chs.flatten, rdP (pushM m f N chs kk r) x f = rdP m x f := by
    intro x hx
    have hxr : x ≠ r := fun e => hr (e ▸ hx)
    simp only [pushM, rdP]
    rw [readMem_wrA_ne (by simpa [fldPath] using hxN x hx)]
    rcases hsep x hx with e | hs
    · exact absurd e.symm hxr
    · exact readMem_wrP_of (fldPath_disjoint hs)
  have hb1 : readMem (wrP m r f (encPtr (chs[kk]?.getD []).head?)) ⟨.blk N, []⟩ = readMem m ⟨.blk N, []⟩ :=
    readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hrN))
  refine ⟨⟨?_, fun i hi => ?_⟩, fun P hP hov => ?_⟩
  · have hb2 := hb1
    rw [hblk, readMem_root] at hb2
    simp only [pushM, readMem_root, wrA, Heap.get?_set_self, hb2, Option.map_some, List.map_set]
    rfl
  · rw [List.length_set] at hi
    rw [List.getElem_set]
    split
    · rename_i e; subst e
      refine ⟨rfl, chs[kk].head?, ?_, (hch kk hk).keep (fun x hx => hkeep x (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hx⟩))⟩
      simp only [pushM, rdP]
      rw [readMem_wrA_ne (by simpa [fldPath] using hrN), hget]
      exact rdP_wrP_self hrs _
    · exact (hch i hi).keep (fun x hx => hkeep x (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hx⟩))
  · simp only [pushM]
    rw [readMem_wrA_ne hP, readMem_wrP_of hov]

/-! ## Freeing and allocating a block -/

/-- The memory after freeing block `b`. -/
def freeM (m : Mem) (b : Nat) : Mem := { m with hp := m.hp.filter (fun kv => !(kv.1 == b)), ah := .free b :: m.ah }

/-- The memory after a granted request at the counter. -/
def allocM (m : Mem) (v : Value) (r : AllocReq) : Mem :=
  { m with hp := (m.next, v) :: m.hp, next := m.next + 1, ah := .alloc r m.next :: m.ah }

theorem get?_filter_ne' {h : Heap} {b a : Nat} (hab : a ≠ b) :
    Heap.get? (h.filter (fun kv => !(kv.1 == b))) a = Heap.get? h a := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    by_cases e : k = b
    · subst e
      rw [List.filter_cons_of_neg (by simp)]
      simp only [Heap.get?, Ne.symm hab, if_false]
      exact ih
    · rw [List.filter_cons_of_pos (by simp [e])]
      simp only [Heap.get?]
      split
      · rfl
      · exact ih

theorem readMem_free_ne {m : Mem} {b : Nat} {P : Path} (h : P.root ≠ .blk b) : readMem (freeM m b) P = readMem m P := by
  rcases P with ⟨r, st⟩
  cases r with
  | glob g => rfl
  | ro g => rfl
  | blk a =>
    have ha : a ≠ b := fun e => h (by rw [e])
    simp only [readMem, Root.isRo, Bool.false_eq_true, ↓reduceIte, Store.readPath, Mem.toStore, freeM, Store.rootVal, get?_filter_ne' ha]

theorem PWrites.free {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {b : Nat} (hb : W ⟨.blk b, []⟩) :
    PWrites W m (freeM m' b) := by
  refine ⟨by simpa [freeM] using h.1, fun r hr hs => ?_⟩
  have hroot : r.root ≠ .blk b := fun e => by
    have := hr _ hb; simp [Path.overlaps, e] at this
  rw [readMem_free_ne hroot]; exact h.2 r hr hs

theorem free_fresh {m : Mem} (hf : m.Fresh) (b : Nat) : (freeM m b).Fresh := fun x hx =>
  heap_free_none _ b x (hf x (by simpa [freeM] using hx))

theorem allocM_fresh {m : Mem} (hf : m.Fresh) (v : Value) (r : AllocReq) : (allocM m v r).Fresh := by
  intro x hx
  have hne : m.next ≠ x := by simp only [allocM] at hx; omega
  simp only [allocM, Heap.get?, hne, if_false]
  exact hf x (by simp only [allocM] at hx; omega)

theorem readMem_alloc_ne {m : Mem} {v : Value} {r : AllocReq} {P : Path} (h : P.root ≠ .blk m.next) :
    readMem (allocM m v r) P = readMem m P := Tpool.readMem_add h _

theorem readMem_alloc_root (m : Mem) (v : Value) (r : AllocReq) : readMem (allocM m v r) ⟨.blk m.next, []⟩ = some v :=
  Tpool.readMem_new _ []

/-! ## The rehash -/

namespace G

variable (t : G)

/-- The statements that move one row to its new chain. -/
def moveSS : List Stmt :=
  [ set (lv "_nx") (rf "_e" (Thash.nextF t.c))
  , set (lv "_idx") (.bin .band (rf "_e" (Thash.hashF t.c)) (sub (rv "_nb") (u32l 1)))
  , set (fx "_e" (Thash.nextF t.c)) (.rd (Thash.slot "_nbk" "_idx"))
  , set (Thash.slot "_nbk" "_idx") (rv "_e")
  , set (lv "_e") (rv "_nx") ]

/-- **The rehash's state.** Block `N` holds new chains `nchs` (`2^k` of
them, each row placed by its stored hash); they hold the rows already moved
— buckets before `i`, and `done` from bucket `i` — and only those rows'
links were written. -/
def RH (m : Mem) (chs : List (List Path)) (k N i : Nat) (done : List Path) (M : Mem) (nchs : List (List Path)) : Prop :=
  ChainsAt M t.nx N nchs ∧ nchs.length = 2 ^ k ∧
    (∀ kk (h : kk < nchs.length), ∀ r ∈ nchs[kk], t.Placed M (2 ^ k) kk r) ∧
    nchs.flatten.Perm ((chs.take i).flatten ++ done) ∧
    PWrites (fun w => ∃ x ∈ (chs.take i).flatten ++ done, w = fldPath x t.nx) m M ∧ M.next = N + 1 ∧ M.Fresh

/-- The rows the rehash moves: those of the old chains, with what `Rep` says of them. -/
structure Old (m : Mem) (rs : List Path) (nb : Nat) (chs : List (List Path)) (o : Path) : Prop where
  chain : ∀ i (h : i < chs.length), Chain m t.nx chs[i].head? chs[i]
  placed : ∀ i (h : i < chs.length), ∀ r ∈ chs[i], t.Placed m nb i r
  perm : chs.flatten.Perm rs
  nodup : rs.Nodup
  sep : SepOn o rs
  fresh : m.Fresh

theorem Old.mem {m : Mem} {rs : List Path} {nb : Nat} {chs : List (List Path)} {o : Path} (h : t.Old m rs nb chs o)
    {x : Path} (hx : x ∈ chs.flatten) : x ∈ rs := h.perm.mem_iff.mp hx

theorem Old.readable {m : Mem} {rs : List Path} {nb : Nat} {chs : List (List Path)} {o : Path}
    (h : t.Old m rs nb chs o) {x : Path} (hx : x ∈ chs.flatten) : (rdP m x t.nx).isSome := by
  obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch
  exact (h.chain i hi).readable x hxc

theorem Old.root {m : Mem} {rs : List Path} {nb : Nat} {chs : List (List Path)} {o : Path}
    (h : t.Old m rs nb chs o) {x : Path} (hx : x ∈ chs.flatten) : x.root ≠ .blk m.next := by
  have h1 := Tpool.root_ne_next h.fresh (P := fldPath x t.nx) (h.readable t hx)
  simpa [fldPath] using h1

/-- A row is pushed on one chain: the chains hold it and what they held. -/
theorem perm_flatten_set_cons {α : Type} {a : α} :
    ∀ {L : List (List α)} {i : Nat}, i < L.length → (L.set i (a :: L[i]!)).flatten.Perm (a :: L.flatten)
  | [], i, h => by simp at h
  | l :: L, 0, _ => by simp
  | l :: L, i + 1, h => by
    simp only [List.set_cons_succ, List.flatten_cons, getElem!_pos (l :: L) (i + 1) h, List.getElem_cons_succ]
    have ih := perm_flatten_set_cons (a := a) (L := L) (i := i) (by simpa using h)
    rw [getElem!_pos L i (by simpa using h)] at ih
    exact (List.Perm.append_left l ih).trans List.perm_middle

/-- **Moving one row.** The row `r` at the head of the rest of old chain
`i` is pushed on its new chain by its stored hash, and the rest's head is
the next row to move. -/
theorem move_step (hd : t.Distinct) {m : Mem} {rs : List Path} {nb : Nat} {chs : List (List Path)} {o : Path}
    (ho : t.Old m rs nb chs o) {k : Nat} (hk : k ≤ 30) {i : Nat} (hi : i < chs.length) {done suf : List Path}
    {r : Path} (hch : chs[i] = done ++ r :: suf) {M : Mem} {nchs : List (List Path)}
    (hrh : t.RH m chs k m.next i done M nchs) {loc : Env} (he : loc.get? "_e" = some (.ptr r))
    (hnbk : loc.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩)) (hnb : loc.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ k))))
    (hnx : (loc.get? "_nx").isSome) (hidx : (loc.get? "_idx").isSome) {p : Program} {c : Cl} :
    Ex p c t.moveSS (M.toStore loc) (fun σ o' => o' = .normal ∧ ∃ M' nchs' loc', σ = M'.toStore loc' ∧
      t.RH m chs k m.next i (done ++ [r]) M' nchs' ∧ M'.al = M.al ∧ M'.ah = M.ah ∧
      loc'.get? "_e" = some (encPtr suf.head?) ∧
      (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → loc'.get? y = loc.get? y) ∧
      (loc'.get? "_nx").isSome ∧ (loc'.get? "_idx").isSome) := by
  obtain ⟨hca, hlen, hpl, hperm, hpw, hnext, hfr⟩ := hrh
  have hrc : r ∈ chs[i] := by rw [hch]; simp
  have hrf : r ∈ chs.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hrc⟩
  have hrs : r ∈ rs := ho.mem t hrf
  have hndf : chs.flatten.Nodup := ho.perm.nodup_iff.mpr ho.nodup
  -- `r` is not moved yet
  have hrnm : r ∉ (chs.take i).flatten ++ done := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨ch, hch', hrc'⟩ := List.mem_flatten.mp hm
      obtain ⟨i', hi', e⟩ := List.getElem_of_mem hch'
      rw [List.length_take] at hi'
      have hi'' : i' < chs.length := by omega
      have : (chs.take i)[i'] = chs[i'] := List.getElem_take ..
      rw [← e, this] at hrc'
      have := chains_disj hi hi'' hndf hrc hrc'
      omega
    · have hndc : chs[i].Nodup := nodup_of_mem_flatten hndf (List.getElem_mem hi)
      rw [hch, List.nodup_append] at hndc
      exact hndc.2.2 r hm r (by simp) rfl
  -- what `r` reads, kept from `m`
  have hmoved : ∀ x ∈ (chs.take i).flatten ++ done, x ∈ rs := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
      exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩)
    · exact ho.mem t (List.mem_flatten.mpr ⟨_, List.getElem_mem hi, by rw [hch]; simp [hx]⟩)
  have hkeepr : ∀ f, (rdP m r f).isSome → rdP M r f = rdP m r f := by
    intro f hs'
    refine keep_fld hpw hs' (fun w ⟨x, hx, ew⟩ => ?_)
    subst ew
    have hxr : x ≠ r := fun e => hrnm (e ▸ hx)
    rcases ho.sep x r (Or.inr (hmoved x hx)) (Or.inr hrs) with e | hs
    · exact absurd e hxr
    · exact fldPath_disjoint hs
  have hrnx : rdP m r t.nx = some (encPtr suf.head?) := by
    have hc := ho.chain i hi
    rw [hch] at hc
    have := hc.get done.length (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at this
    rw [this, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ]; cases suf <;> rfl
  obtain ⟨kv, hkv, hhv, -⟩ := ho.placed i hi r hrc
  have hMnx : rdP M r t.nx = some (encPtr suf.head?) := by rw [hkeepr _ (by rw [hrnx]; rfl)]; exact hrnx
  have hMhv : rdP M r t.hv = some (.u32 (t.kr.hash kv)) := by rw [hkeepr _ (by rw [hhv]; rfl)]; exact hhv
  have hMkey : t.kr.get M r = some kv := by
    rw [t.kr.frame (fun f hf => hkeepr f (t.kr.readable hkv f hf))]; exact hkv
  let kk := (t.kr.hash kv).toNat % 2 ^ k
  have hkk : kk < nchs.length := by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hrN : r.root ≠ .blk m.next := ho.root t hrf
  have hnotin : r ∉ nchs.flatten := fun h' => hrnm (hperm.mem_iff.mp h')
  have hmf : ∀ x ∈ nchs.flatten, x ∈ chs.flatten := fun x hx => by
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with hx | hx
    · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩
    · exact List.mem_flatten.mpr ⟨_, List.getElem_mem hi, by rw [hch]; simp [hx]⟩
  obtain ⟨hca', hframe⟩ := push hca hkk hnotin (by rw [hMnx]; rfl) hrN
    (fun x hx => ho.sep r x (Or.inr hrs) (Or.inr (ho.mem t (hmf x hx))))
    (fun x hx => ho.root t (hmf x hx))
  -- the run
  simp only [moveSS]
  refine s_var (w := encPtr suf.head?) hnx (ev_pq he hMnx) ?_
  generalize hl1 : loc.set "_nx" (encPtr suf.head?) = loc1
  have h1 : ∀ y, y ≠ "_nx" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1nx : loc1.get? "_nx" = some (encPtr suf.head?) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hnx; rw [hw]; rfl
  let idx : UInt32 := t.kr.hash kv &&& (UInt32.ofNat (2 ^ k) - 1)
  have hidxN : idx.toNat = kk := band_mask _ hk
  refine s_var (w := .u32 idx) (by rw [h1 _ (by decide)]; exact hidx)
    (ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact he) hMhv)
      (ev_bin_ok (by decide) (by decide) (ev_var (by rw [h1 _ (by decide)]; exact hnb)) rfl rfl) rfl) ?_
  generalize hl2 : loc1.set "_idx" (.u32 idx) = loc2
  have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2idx : loc2.get? "_idx" = some (.u32 idx) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hidx; rw [hw]; rfl
  have h2e : loc2.get? "_e" = some (.ptr r) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact he
  have h2nbk : loc2.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hnbk
  have hblkM : M.hp.get? m.next = some (.arr (nchs.map (fun ch => encPtr ch.head?))) := by
    rw [← readMem_root]; exact hca.1
  have hslot : (nchs.map (fun ch => encPtr ch.head?))[idx.toNat]? = some (encPtr nchs[kk].head?) := by
    rw [hidxN, List.getElem?_map, List.getElem?_eq_getElem hkk]; rfl
  refine ex_cons (x_set_pq h2e hMnx (ev_idx h2nbk h2idx hblkM hslot)) ?_
  have hblkM1 : (wrP M r t.nx (encPtr nchs[kk].head?)).hp.get? m.next =
      some (.arr (nchs.map (fun ch => encPtr ch.head?))) := by
    rw [← readMem_root, readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hrN))]; exact hca.1
  refine ex_cons (x_set_idx h2nbk h2idx hblkM1 (by rw [hidxN]; simpa using hkk) (ev_var h2e)) ?_
  have hget : (nchs[kk]?.getD []) = nchs[kk] := by rw [List.getElem?_eq_getElem hkk]; rfl
  have hM' : wrA (wrP M r t.nx (encPtr nchs[kk].head?)) m.next (nchs.map (fun ch => encPtr ch.head?)) idx.toNat (.ptr r)
      = pushM M t.nx m.next nchs kk r := by
    rw [hidxN]; unfold pushM; rw [hget]
  rw [hM']
  refine s_var (by rw [h2e]; rfl) (ev_var (by rw [h2 _ (by decide)]; exact h1nx)) ?_
  refine ex_nil ⟨rfl, pushM M t.nx m.next nchs kk r, nchs.set kk (r :: nchs[kk]), _, rfl, ?_,
    (by simp only [pushM, wrA]; exact wrP_al_eq _ _ _ _),
    (by simp only [pushM, wrA]; exact wrP_ah_eq _ _ _ _), ?_, ?_, ?_, ?_⟩
  · -- the new state
    refine ⟨hca', by rw [List.length_set]; exact hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro kk' hkk' r' hr'
      rw [List.length_set] at hkk'
      have hkeepP : ∀ x f, x.root ≠ .blk m.next → (x = r → t.nx ≠ f) → Sep r x →
          rdP (pushM M t.nx m.next nchs kk r) x f = rdP M x f := fun x f hx hxr hs =>
        hframe _ (by simpa [fldPath] using hx) (fld_nov hs (fun e => hxr e.symm))
      rw [List.getElem_set] at hr'
      split at hr'
      · rename_i e
        rcases List.mem_cons.mp hr' with rfl | hr'
        · refine ⟨kv, ?_, ?_, by rw [← e]⟩
          · rw [t.kr.frame (fun f hf => hkeepP r' f hrN (fun _ e => hd.key_nx (e ▸ hf)) (Sep.refl _))]; exact hMkey
          · rw [hkeepP r' t.hv hrN (fun _ => hd.nx_hv) (Sep.refl _)]; exact hMhv
        · subst e
          obtain ⟨kv', h1', h3', h4'⟩ := hpl kk hkk r' hr'
          have hr'f : r' ∈ nchs.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hkk, hr'⟩
          have hs : Sep r r' := ho.sep r r' (Or.inr hrs) (Or.inr (ho.mem t (hmf r' hr'f)))
          have hne : r' ≠ r := fun e => hnotin (e ▸ hr'f)
          refine ⟨kv', ?_, ?_, h4'⟩
          · rw [t.kr.frame (fun f _ => hkeepP r' f (ho.root t (hmf r' hr'f)) (fun e => absurd e hne) hs)]; exact h1'
          · rw [hkeepP r' t.hv (ho.root t (hmf r' hr'f)) (fun e => absurd e hne) hs]; exact h3'
      · obtain ⟨kv', h1', h3', h4'⟩ := hpl kk' hkk' r' hr'
        have hr'f : r' ∈ nchs.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hkk', hr'⟩
        have hs : Sep r r' := ho.sep r r' (Or.inr hrs) (Or.inr (ho.mem t (hmf r' hr'f)))
        have hne : r' ≠ r := fun e => hnotin (e ▸ hr'f)
        refine ⟨kv', ?_, ?_, h4'⟩
        · rw [t.kr.frame (fun f _ => hkeepP r' f (ho.root t (hmf r' hr'f)) (fun e => absurd e hne) hs)]; exact h1'
        · rw [hkeepP r' t.hv (ho.root t (hmf r' hr'f)) (fun e => absurd e hne) hs]; exact h3'
    · have := perm_flatten_set_cons (a := r) hkk
      rw [getElem!_pos nchs kk hkk] at this
      refine this.trans ?_
      rw [← List.append_assoc]
      exact ((hperm.cons r).trans (List.perm_append_singleton _ _).symm)
    · refine ⟨?_, fun P hP hs' => ?_⟩
      · simp only [pushM, wrA_next, wrP_next]; exact hpw.1
      · have hPN : P.root ≠ .blk m.next := Tpool.root_ne_next ho.fresh hs'
        rw [hframe P hPN (hP _ ⟨r, by simp, rfl⟩)]
        exact hpw.2 P (fun w ⟨x, hx, ew⟩ => hP w ⟨x, by rw [← List.append_assoc]; exact List.mem_append_left _ hx, ew⟩) hs'
    · simp only [pushM, wrA_next, wrP_next]; exact hnext
    · exact wrA_fresh (wrP_fresh hfr _ _ _) (by rw [hget, hblkM1]; rfl) _ _ _
  · rw [Env.get?_set_self, h2 _ (by decide), h1 _ (by decide), he]; rfl
  · intro y hye hynx hyidx
    rw [Env.get?_set_ne _ hye, h2 _ hyidx, h1 _ hynx]
  · rw [Env.isSome_get?_set, h2 _ (by decide), h1nx]; rfl
  · rw [Env.isSome_get?_set, h2idx]; rfl

/-- The statements that move one old bucket. -/
def bucketSS : List Stmt :=
  [ set (lv "_e") (.rd (Thash.slot "_ob" "_i"))
  , loopW "_j" (.var "_bd") (notNull "_e" t.c.elem) t.moveSS ]

/-- After a whole bucket, the moved rows are the buckets before the next. -/
theorem take_succ_flatten {α : Type} : ∀ {L : List (List α)} {i : Nat} (hi : i < L.length),
    (L.take (i + 1)).flatten = (L.take i).flatten ++ L[i]
  | [], i, hi => by simp at hi
  | l :: L, 0, _ => by simp
  | l :: L, i + 1, hi => by
    simp only [List.take_succ_cons, List.flatten_cons, List.getElem_cons_succ, List.append_assoc]
    rw [take_succ_flatten (by simpa using hi)]

/-- **Moving one old bucket.** From the state after buckets before `i`, the
walk down old chain `i` moves every row on it. -/
theorem bucket_step (hd : t.Distinct) {m : Mem} {rs : List Path} {nb : Nat} {chs : List (List Path)} {o : Path}
    (ho : t.Old m rs nb chs o) {k : Nat} (hk : k ≤ 30) {b : Nat}
    (hob : readMem m ⟨.blk b, []⟩ = some (.arr (chs.map (fun ch => encPtr ch.head?)))) (hrb : ∀ x ∈ rs, x.root ≠ .blk b)
    {i : Nat} (hi : i < chs.length) {M : Mem} {nchs : List (List Path)} (hrh : t.RH m chs k m.next i [] M nchs)
    {loc : Env} (hlob : loc.get? "_ob" = some (.ptr ⟨.blk b, []⟩)) (hli : loc.get? "_i" = some (.u32 (UInt32.ofNat i)))
    (hi32 : i < 2 ^ 32) (hbd : loc.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1))) (hlen : rs.length + 1 < 2 ^ 32)
    (hnbk : loc.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩)) (hnb : loc.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ k))))
    (he : (loc.get? "_e").isSome) (hnx : (loc.get? "_nx").isSome) (hidx : (loc.get? "_idx").isSome)
    (hj : (loc.get? "_j").isSome) {p : Program} {c : Cl} :
    Ex p c t.bucketSS (M.toStore loc) (fun σ o' => o' = .normal ∧ ∃ M' nchs' loc', σ = M'.toStore loc' ∧
      t.RH m chs k m.next (i + 1) [] M' nchs' ∧ M'.al = M.al ∧ M'.ah = M.ah ∧
      (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → loc'.get? y = loc.get? y) ∧
      (loc'.get? "_e").isSome ∧ (loc'.get? "_nx").isSome ∧ (loc'.get? "_idx").isSome ∧ (loc'.get? "_j").isSome) := by
  have hpw := hrh.2.2.2.2.1
  -- the old block is as it was
  have hobM : M.hp.get? b = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
    rw [← readMem_root, ← hob]
    refine hpw.2 _ (fun w ⟨x, hx, ew⟩ => ?_) (by rw [hob]; rfl)
    subst ew
    have hxr : x ∈ rs := by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
        exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩)
      · simp at hx
    rw [overlaps_symm]; exact root_nov (hrb x hxr)
  have hslot : (chs.map (fun ch => encPtr ch.head?))[(UInt32.ofNat i).toNat]? = some (encPtr chs[i].head?) := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi32, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  simp only [bucketSS]
  refine s_var he (ev_idx hlob hli hobM hslot) ?_
  generalize hl1 : loc.set "_e" (encPtr chs[i].head?) = loc1
  have h1 : ∀ y, y ≠ "_e" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1e : loc1.get? "_e" = some (encPtr chs[i].head?) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he; rw [hw]; rfl
  have hlen1 : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; simp; omega
  have hchlen : chs[i].length ≤ rs.length := Th.chain_length ho.perm hi
  let J : Nat → CSubset.Store → Prop := fun j σ => ∃ done suf M1 nchs1 loc2, chs[i] = done ++ suf ∧ done.length = j ∧
    t.RH m chs k m.next i done M1 nchs1 ∧ M1.al = M.al ∧ M1.ah = M.ah ∧
    σ = M1.toStore loc2 ∧ loc2.get? "_e" = some (encPtr suf.head?) ∧
    (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → loc2.get? y = loc.get? y) ∧
    (loc2.get? "_nx").isSome ∧ (loc2.get? "_idx").isSome ∧ (loc2.get? "_j").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ M1 nchs1 loc2, t.RH m chs k m.next i chs[i] M1 nchs1 ∧
    M1.al = M.al ∧ M1.ah = M.ah ∧ σ = M1.toStore loc2 ∧
    (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → loc2.get? y = loc.get? y) ∧
    (loc2.get? "_e").isSome ∧ (loc2.get? "_nx").isSome ∧ (loc2.get? "_idx").isSome ∧ (loc2.get? "_j").isSome
  refine ex_forW_inv (n := rs.length + 1) (by rw [evalIndex_var (by rw [h1 _ (by decide)]; exact hbd), hlen1]) J E ?_ ?_
    ⟨[], chs[i], M, nchs, loc1, rfl, rfl, hrh, rfl, rfl, rfl, h1e, fun y hy _ _ _ => h1 y hy,
      by rw [h1 _ (by decide)]; exact hnx, by rw [h1 _ (by decide)]; exact hidx, by rw [h1 _ (by decide)]; exact hj⟩ ?_
  · rintro n σ hn ⟨done, suf, M1, nchs1, loc2, hch, hdl, hrh1, hMal1, hMah1, rfl, he1, hfr1, hnx1, hidx1, hj1⟩
    rw [toStore_setLocal]
    have he2 : (loc2.set "_j" (.u32 (UInt32.ofNat n))).get? "_e" = some (encPtr suf.head?) := by
      rw [Env.get?_set_ne _ (by decide)]; exact he1
    have hloc_get : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" →
        (loc2.set "_j" (.u32 (UInt32.ofNat n))).get? y = loc.get? y := fun y g1 g2 g3 g4 => by
      rw [Env.get?_set_ne _ g4]; exact hfr1 y g1 g2 g3 g4
    cases suf with
    | nil =>
      refine Or.inl ⟨RbtreeC.ev_ne_null_ptr he2 _, M1, nchs1, _, by rw [hch, List.append_nil]; exact hrh1, hMal1, hMah1, rfl,
        hloc_get, by rw [Env.isSome_get?_set, he1]; rfl, by rw [Env.isSome_get?_set]; exact hnx1,
        by rw [Env.isSome_get?_set]; exact hidx1, by rw [Env.isSome_get?_set]; exact hj1⟩
    | cons r suf' =>
      refine Or.inr ⟨RbtreeC.ev_ne_null_ptr he2 _, ?_⟩
      have hms := t.move_step hd ho hk hi hch hrh1 he2
        (by rw [hloc_get _ (by decide) (by decide) (by decide) (by decide)]; exact hnbk)
        (by rw [hloc_get _ (by decide) (by decide) (by decide) (by decide)]; exact hnb)
        (by rw [Env.isSome_get?_set]; exact hnx1) (by rw [Env.isSome_get?_set]; exact hidx1) (p := p) (c := c)
      obtain ⟨σ₁, o₁, hx₁, ho₁, M2, nchs2, loc3, hσ, hrh2, hMal2, hMah2, he3, hfr2, hnx2, hidx2⟩ := hms
      subst hσ
      refine ⟨_, _, hx₁, ⟨ho₁, done ++ [r], suf', M2, nchs2, loc3, by rw [hch]; simp, by simp [hdl], hrh2,
        hMal2.trans hMal1, hMah2.trans hMah1, rfl, he3,
        fun y g1 g2 g3 g4 => by rw [hfr2 y g1 g2 g3]; exact hloc_get y g1 g2 g3 g4, hnx2, hidx2, ?_⟩⟩
      rw [hfr2 _ (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hj1
  · rintro σ ⟨done, suf, -, -, -, hch, hdl, -⟩
    exfalso
    have : done.length ≤ chs[i].length := by rw [hch]; simp
    omega
  · rintro σ' ⟨M1, nchs1, loc2, hrh1, hMal1, hMah1, rfl, hfr1, he1, hnx1, hidx1, hj1⟩
    refine ex_nil ⟨rfl, M1, nchs1, loc2, rfl, ?_, hMal1, hMah1, hfr1, he1, hnx1, hidx1, hj1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hrh1
    refine ⟨g1, g2, g3, ?_, ?_, g6, g7⟩
    · rw [take_succ_flatten hi, List.append_nil]; exact g4
    · rw [take_succ_flatten hi, List.append_nil]; exact g5

/-- `AbsReserve`'s statements. -/
def absSS : List Stmt :=
  [ set (lv "_old") (t.c.rpf "buckets_n")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nb") (u32l 4)
    , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
    , .alloc "_nbk" (Thash.arrTy t.c) (some (.var "_nb"))
    , when (eq (rv "_nbk") (.null (Thash.arrTy t.c))) [.trap trapNoMem]
    , set (lv "_ob") (t.c.rpf "buckets_elems")
    , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
    , .forN "_i" (.var "_old") (Stmt.block t.bucketSS)
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Thash.arrTy t.c)]
    , set (t.c.pf "buckets_elems") (rv "_nbk")
    , set (t.c.pf "buckets_n") (rv "_nb") ] ]

theorem absReserve_body : (Thash.absReserveDef t.c).body = Stmt.block t.absSS := rfl

/-- The locals of `AbsReserve`. -/
def absLs : List LocalDef :=
  [u32L "_old", u32L "_nb", u32L "_i", u32L "_j", u32L "_idx", u32L "_it", u32L "_bd",
   Thash.bucketsL t.c "_ob", Thash.bucketsL t.c "_nbk", ptrL "_e" t.c.elem, ptrL "_nx" t.c.elem]

/-- The doubling loop: from 4, doubled while under `n`. -/
theorem _root_.Amcc.Gen.ThashC.Th.double_loop {p : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt} {M : Mem}
    {loc : Env} {n : UInt32} (hn : n.toNat ≤ 2 ^ 30) (hnb : loc.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))))
    (hnl : loc.get? "n" = some (.u32 n)) (hit : (loc.get? "_it").isSome)
    (k : ∀ (kk : Nat) loc', 2 ≤ kk → kk ≤ 30 → n.toNat ≤ 2 ^ kk → loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) →
      (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) → (loc'.get? "_it").isSome →
      Ex p c as (M.toStore loc') Q) :
    Ex p c (loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))] :: as)
      (M.toStore loc) Q := by
  let I : Nat → CSubset.Store → Prop := fun j σ => ∃ loc', σ = M.toStore loc' ∧ 2 + j ≤ 30 ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ kk loc', σ = M.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  refine ex_forW_inv (n := 32) rfl I E ?_ ?_ ⟨loc, rfl, by omega, hnb, fun _ _ _ => rfl, hit⟩
    (fun σ' ⟨kk, loc', h1, h2, h3, h4, h5, h6, h7⟩ => h1 ▸ k kk loc' h2 h3 h4 h5 h6 h7)
  · rintro j σ hj ⟨loc', rfl, hj30, hnb', hfr, hit'⟩
    rw [toStore_setLocal]
    have hnb'' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hnb'
    have hnl' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "n" = some (.u32 n) := by
      rw [Env.get?_set_ne _ (by decide), hfr _ (by decide) (by decide)]; exact hnl
    have hp2 : 2 ^ (2 + j) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
    have hofn : (UInt32.ofNat (2 ^ (2 + j))).toNat = 2 ^ (2 + j) := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hg : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat j)))) (lt (rv "_nb") (rv "n")) =
        .ok (.bool (decide (2 ^ (2 + j) < n.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnl') rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofn]
    by_cases hlt : 2 ^ (2 + j) < n.toNat
    · have hj' : 2 + (j + 1) ≤ 30 := by
        rcases Nat.lt_or_ge (2 + j) 30 with h | h
        · omega
        · have : 2 + j = 30 := by omega
          rw [this] at hlt; omega
      refine Or.inr ⟨by rw [hg]; simp [hlt], ?_⟩
      have hsum : UInt32.ofNat (2 ^ (2 + j)) + UInt32.ofNat (2 ^ (2 + j)) = UInt32.ofNat (2 ^ (2 + (j + 1))) := by
        apply UInt32.toNat_inj.mp
        have hp3 : 2 ^ (2 + (j + 1)) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj'
        rw [UInt32.toNat_add, hofn, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ]
        rw [Nat.mod_eq_of_lt (by rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ] at hp3; omega)]
        omega
      refine s_var (by rw [hnb'']; rfl) (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnb'') rfl) (ex_nil ⟨rfl, ?_⟩)
      refine ⟨_, rfl, hj', by rw [Env.get?_set_self, hnb'']; simp [hsum], fun y h1 h2 => ?_, ?_⟩
      · rw [Env.get?_set_ne _ h1, Env.get?_set_ne _ h2]; exact hfr y h1 h2
      · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
    · refine Or.inl ⟨by rw [hg]; simp [hlt], 2 + j, _, rfl, by omega, hj30, by omega, hnb'',
        fun y h1 h2 => by rw [Env.get?_set_ne _ h2]; exact hfr y h1 h2, by rw [Env.isSome_get?_set]; exact hit'⟩
  · rintro σ ⟨loc', -, h, -⟩
    omega

/-- **After the rehash.** With every row moved to block `N`, the old block
freed (if there was one) and the owner pointed at `N` with `2^kk` buckets,
the memory holds the same set. -/
theorem grow_final (hd : t.Distinct) {m : Mem} {o : Path} {rs : List Path} {nb : Nat} {chs : List (List Path)}
    (ho : t.Old m rs nb chs o) (hchl : chs.length = nb) {kk : Nat} (hk2 : 2 ≤ kk) (hk30 : kk ≤ 30)
    (hoN : o.root ≠ .blk m.next) {M : Mem} {nchs : List (List Path)} (hrh : t.RH m chs kk m.next nb [] M nchs)
    (hbN : rdP m o t.bN = some (.u32 (UInt32.ofNat nb))) (hcnt : rdP m o t.cnt = some (.u32 (UInt32.ofNat rs.length)))
    (hbE : (rdP m o t.bE).isSome)
    (hfl : ∀ r ∈ rs, rdP m r t.inl = some (.bool true)) (hkeys : t.uniq = true → rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b))
    (hlen : rs.length + 2 < 2 ^ 29) {MF : Mem}
    (hMF : MF = M ∨ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
      (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) :
    t.Rep (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o rs ∧
      rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bN =
        some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
      PWrites (t.opW m o (· ∈ rs))
        m (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) := by
  obtain ⟨hca, hlenN, hpl, hperm, hpw, hnext, hfr⟩ := hrh
  have hflat : (chs.take nb).flatten = chs.flatten := by rw [← hchl, List.take_length]
  rw [hflat, List.append_nil] at hperm hpw
  -- what the rehash kept: everything but the rows' links
  have hkeepM : ∀ x f, (rdP m x f).isSome → (x ∈ rs → f ≠ t.nx) → (x = o ∨ x ∈ rs) → rdP M x f = rdP m x f := by
    intro x f hs hxf hx
    refine keep_fld hpw hs (fun w ⟨y, hy, ew⟩ => ?_)
    subst ew
    have hyr := ho.mem t hy
    exact fld_nov (ho.sep y x (Or.inr hyr) hx) (fun e h' => hxf (e ▸ hyr) h'.symm)
  -- what the free kept
  have hkeepF : ∀ P, (P = ⟨.blk m.next, []⟩ ∨ ∃ x f, (x = o ∨ x ∈ rs) ∧ P = fldPath x f) → readMem MF P = readMem M P := by
    intro P hP
    rcases hMF with rfl | ⟨b, -, hob, hrb, hbN', rfl⟩
    · rfl
    · refine readMem_free_ne ?_
      rcases hP with rfl | ⟨x, f, hx, rfl⟩
      · intro e; simp at e; exact hbN' e.symm
      · rcases hx with rfl | hx
        · simpa [fldPath] using hob
        · simpa [fldPath] using hrb x hx
  -- reads of the final memory
  have hsox : ∀ x, (x = o ∨ x ∈ rs) → Sep o x := fun x hx => ho.sep o x (Or.inl rfl) hx
  have hfinal : ∀ x f, (x = o ∨ x ∈ rs) → (x = o → f ≠ t.bE ∧ f ≠ t.bN) → (rdP m x f).isSome → (x ∈ rs → f ≠ t.nx) →
      rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) x f = rdP m x f := by
    intro x f hx hxo hs hxf
    simp only [rdP]
    rw [readMem_wrP_of (fld_nov (hsox x hx) (fun e => (hxo e.symm).2.symm)),
      readMem_wrP_of (fld_nov (hsox x hx) (fun e => (hxo e.symm).1.symm)), hkeepF _ (Or.inr ⟨x, f, hx, rfl⟩)]
    exact hkeepM x f hs hxf hx
  have hbEF : (rdP MF o t.bE).isSome := by
    rw [show rdP MF o t.bE = readMem MF (fldPath o t.bE) from rfl, hkeepF _ (Or.inr ⟨o, _, Or.inl rfl, rfl⟩),
      show readMem M (fldPath o t.bE) = rdP M o t.bE from rfl, hkeepM o t.bE hbE (fun _ => hd.bE_nx) (Or.inl rfl)]
    exact hbE
  have hbNF : rdP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN = rdP m o t.bN := by
    rw [rdP_wrP_fld _ _ hd.bE_bN.symm, show rdP MF o t.bN = readMem MF (fldPath o t.bN) from rfl,
      hkeepF _ (Or.inr ⟨o, _, Or.inl rfl, rfl⟩), show readMem M (fldPath o t.bN) = rdP M o t.bN from rfl,
      hkeepM o t.bN (by rw [hbN]; rfl) (fun _ => hd.bN_nx) (Or.inl rfl)]
  have hbNfin : rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bN =
      some (.u32 (UInt32.ofNat (2 ^ kk))) := rdP_wrP_self (by rw [hbNF, hbN]; rfl) _
  have hbEfin : rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bE =
      some (.ptr ⟨.blk m.next, []⟩) := by
    rw [rdP_wrP_fld _ _ hd.bE_bN]; exact rdP_wrP_self hbEF _
  -- the new block, read off the final memory
  have hblk : readMem (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk))))
      ⟨.blk m.next, []⟩ = readMem M ⟨.blk m.next, []⟩ := by
    rw [readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hoN)),
      readMem_wrP_of (overlaps_root_ne (by simpa [fldPath] using hoN)), hkeepF _ (Or.inl rfl)]
  have hrowN : ∀ x ∈ rs, x.root ≠ .blk m.next := fun x hx => ho.root t (ho.perm.mem_iff.mpr hx)
  -- a row's field, kept from the rehash's memory
  have hrowM : ∀ x ∈ rs, ∀ f, f ≠ t.bE → f ≠ t.bN →
      rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) x f = rdP M x f := by
    intro x hx f hfE hfN
    simp only [rdP]
    rw [readMem_wrP_of (fld_nov (hsox x (Or.inr hx)) (fun _ e => hfN e.symm)),
      readMem_wrP_of (fld_nov (hsox x (Or.inr hx)) (fun _ e => hfE e.symm)), hkeepF _ (Or.inr ⟨x, f, Or.inr hx, rfl⟩)]
  have hmemrs : ∀ i (h : i < nchs.length), ∀ x ∈ nchs[i], x ∈ rs := fun i h x hx =>
    ho.mem t (hperm.mem_iff.mp (List.mem_flatten.mpr ⟨_, List.getElem_mem h, hx⟩))
  have hkeyr : ∀ x ∈ rs, ∀ f ∈ t.kr.flds, (rdP m x f).isSome := fun x hx f hf => by
    obtain ⟨i, hi, hxi⟩ := Th.mem_chain ho.perm hx
    obtain ⟨kv, hk, -⟩ := ho.placed i hi x hxi
    exact t.kr.readable hk f hf
  refine ⟨⟨2 ^ kk, nchs, hbNfin, ?_, Or.inr ⟨⟨kk, hk2, hk30, rfl⟩, m.next, hbEfin, ⟨by rw [hblk]; exact hca.1, hlenN, ?_⟩,
      hoN, hrowN⟩, hperm.trans ho.perm, ho.nodup, ?_, ?_, ho.sep, hlen⟩, hbNfin, ?_⟩
  · rw [hfinal o t.cnt (Or.inl rfl) (fun _ => ⟨hd.cnt_bE, hd.cnt_bN⟩) (by rw [hcnt]; rfl) (fun _ => hd.cnt_nx)]
    exact hcnt
  · intro i h
    refine ⟨(hca.2 i h).keep (fun x hx => hrowM x (hmemrs i h x hx) t.nx hd.bE_nx.symm hd.bN_nx.symm), fun r hr => ?_⟩
    obtain ⟨kv, h1, h3, h4⟩ := hpl i h r hr
    have hrr := hmemrs i h r hr
    exact ⟨kv, by
        rw [t.kr.frame (fun f hf => hrowM r hrr f (fun e => hd.bE_key (e ▸ hf)) (fun e => hd.bN_key (e ▸ hf)))]
        exact h1,
      by rw [hrowM r hrr t.hv hd.bE_hv.symm hd.bN_hv.symm]; exact h3, h4⟩
  · intro r hr
    rw [hfinal r t.inl (Or.inr hr) (fun _ => ⟨hd.bE_in.symm, hd.bN_in.symm⟩) (by rw [hfl r hr]; rfl)
      (fun _ => hd.nx_in.symm)]
    exact hfl r hr
  · intro hu
    refine (hkeys hu).imp_of_mem (fun {a b'} ha hb' hne => ?_)
    have e1 : t.keyN (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) a =
        t.keyN m a := by
      unfold keyN
      exact t.kr.frame (fun f hf => hfinal a f (Or.inr ha) (fun _ => ⟨fun e => hd.bE_key (e ▸ hf),
        fun e => hd.bN_key (e ▸ hf)⟩) (hkeyr a ha f hf) (fun _ e => hd.key_nx (e ▸ hf)))
    have e2 : t.keyN (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) b' =
        t.keyN m b' := by
      unfold keyN
      exact t.kr.frame (fun f hf => hfinal b' f (Or.inr hb') (fun _ => ⟨fun e => hd.bE_key (e ▸ hf),
        fun e => hd.bN_key (e ▸ hf)⟩) (hkeyr b' hb' f hf) (fun _ e => hd.key_nx (e ▸ hf)))
    rw [e1, e2]; exact hne
  · have h0 : PWrites (t.opW m o (· ∈ rs)) m M :=
      hpw.mono (fun w ⟨x, hx, ew⟩ => Or.inr (Or.inl ⟨x, t.nx, ho.mem t hx, by simp [wFields], ew⟩))
    have h1 : PWrites (t.opW m o (· ∈ rs)) m MF := by
      rcases hMF with rfl | ⟨b, hb, -, -, -, rfl⟩
      · exact h0
      · exact ThashC.PWrites.free h0 (Or.inr (Or.inr ⟨b, hb, rfl⟩))
    exact (h1.wrP (Or.inl ⟨t.bE, by simp [parFields], rfl⟩) _).wrP (Or.inl ⟨t.bN, by simp [parFields], rfl⟩) _

theorem _root_.Amcc.Gen.ThashC.Th.ex_single {p : Program} {c : Cl} {a : Stmt} {σ : CSubset.Store} {Q : CSubset.Store → Outcome → Prop}
    (h : Ex p c [a] σ Q) : ∃ σ' o, execAt p c a σ = .ok (σ', o) ∧ Q σ' o := h

/-- **`AbsReserve(o, n)`**, `n ≤ 2^30`: it traps when it must grow and the
allocator refuses the bucket array; otherwise the memory holds the same set
with at least `n` buckets, and only the owner's fields, the rows' links and
the old block are written (the new block is fresh). -/
theorem absReserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ kt nb', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → n.toNat ≤ nb0.toNat → m' = m := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  have hr0 := hr
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  -- what both cases share
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hchl : chs.length = nb := by
    rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, ⟨-, h, -⟩, -⟩
    · rfl
    · exact h
  have ho : t.Old m rs nb chs o := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, hperm, hnd, hsep, hfresh⟩
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).1
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).2
  have hoN : o.root ≠ .blk m.next :=
    Tpool.root_ne_next hfresh (P := fldPath o t.bN) (by rw [show readMem m (fldPath o t.bN) = rdP m o t.bN from rfl, hbN]; rfl)
      |> fun h => by simpa [fldPath] using h
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "AbsReserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := t.absLs) (body := t.absSS) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 n] t.absLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs]; th_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs]; th_get hown
  have hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"],
      (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> th_get hown
  have hofnb : (UInt32.ofNat nb).toNat = nb := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hnb0 : ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat = nb := fun nb0 h0 => by
    rw [hbN] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, hofnb]
  -- `_old = buckets_n`, and the test
  have hx1 := x_set_var (p := p) (c := cl p d) (hsome "_old" (by simp) |> Option.isSome_iff_exists.mp |>.choose_spec)
    (ev_pq hpar hbN)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat nb)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (nb < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var (by rw [h1 _ (by decide)]; exact hnl)) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofnb]
  by_cases hgrow : nb < n.toNat
  rotate_left
  · -- enough buckets: nothing changes
    right
    obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr t.absReserve_body (by
      simp only [absSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    exact ⟨_, hc, hr0, ⟨nb, hbN, by omega, hnb30⟩, PWrites.refl _ _, fun b' hb' => Or.inl ⟨b', hb', rfl⟩,
      fun _ _ _ => rfl⟩
  -- growth: `_nb` from 4, doubled
  have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"], (loc1.get? y).isSome := by
    intro y hy
    have hy' : y ≠ "_old" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
  have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nb")
    (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec (rfl : evalExpr _ (u32l 4) = .ok (.u32 (Nat.toUInt32 4)))
  generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
  have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
    rw [← hl2, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
  have hdl := Th.double_loop (p := p) (c := cl p d) (M := m) (loc := loc2) (as := [])
    (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
      loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
      (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
    hn h2nb (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hnl)
    (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
    (fun kk loc' a b c' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', e, f, g⟩)
  obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, h3nb, h3fr, h3it⟩ := Th.ex_single hdl
  subst ho3
  have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b c' => by
    rw [h3fr y a b, h2 y a, h1 y c']
  have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
  have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  -- the allocation
  have hreq : allocReq p (m.toStore loc3) (Thash.arrTy t.c) (some (.var "_nb")) =
      .ok (⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) .null) := by
    have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Thash.arrTy, hle, if_true,
      zeroOfTy, bind, Except.bind]
  have hnbk3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nbk").isSome by
    rw [h3 _ (by decide) (by decide) (by decide)]; exact hsome "_nbk" (by simp))).choose_spec
  cases hgr : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩
  · -- refused: the trap
    left
    have hx4 := x_alloc_none (p := p) (c := cl p d) hnbk3 hreq hgr
    have h4nbk : (loc3.set "_nbk" .null).get? "_nbk" = some .null := by
      rw [Env.get?_set_self, hnbk3]; rfl
    obtain ⟨kt, hc⟩ := callAt_tp hlk hfr t.absReserve_body (by
      simp only [absSS]
      refine tp_cons hx1 (tp_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine tp_cons hx2 (tp_cons hx3 (tp_cons hx4 (tp_when (β := true) ?_ ?_)))
      · exact (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl)
      · simp only [if_true, List.cons_append, List.nil_append]
        exact tp_head (k := trapNoMem) rfl)
    exact ⟨kt, 2 ^ kk, hc, hgr, fun nb0 h0 => by rw [hnb0 nb0 h0]; exact hgrow⟩
  · -- granted: rehash into the new block
    right
    have hx4 := x_alloc_some (p := p) (c := cl p d) hnbk3 hreq hgr
    change execAt p (cl p d) _ (m.toStore loc3) =
      .ok ((allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩).toStore
        (loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
    generalize hmA : allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = mA at hx4
    generalize hl4 : loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
    have h4 : ∀ y, y ≠ "_nbk" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4nbk : loc4.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnbk3]; rfl
    have h4 : ∀ y, y ≠ "_nbk" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc4.get? y = loc0.get? y := fun y a b c' e =>
      by rw [h4 y a, h3 y b c' e]
    have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs => by
      rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs)
    obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.bE).isSome by
      rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
    have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
      rw [show rdP mA o t.cnt = readMem mA (fldPath o t.cnt) from rfl, hkeepA _ (by
        rw [show readMem m (fldPath o t.cnt) = rdP m o t.cnt from rfl, hcnt]; rfl)]; exact hcnt
    have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => t.Rep m' o rs ∧
        (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
        ∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')
      hlk hfr t.absReserve_body (by
      simp only [absSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
      refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      -- `_ob`, `_bd`
      refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
        (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar)
          (by rw [show rdP mA o t.bE = readMem mA (fldPath o t.bE) from rfl, hkeepA _ (by
            rw [show readMem m (fldPath o t.bE) = rdP m o t.bE from rfl, hvE]; rfl)]; exact hvE)) ?_
      generalize hl5 : loc4.set "_ob" vE = loc5
      have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
      have h5ob : loc5.get? "_ob" = some vE := by
        rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
      refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
        (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_bd" (by simp))
        (ev_bin_ok (by decide) (by decide)
          (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar) hcntA)
          rfl rfl) ?_
      generalize hl6 : loc5.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc6
      have h6 : ∀ y, y ≠ "_bd" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
      have h6bd : loc6.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
        rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
      have h6old : loc6.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
        rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide), h3fr _ (by decide) (by decide),
          h2 _ (by decide)]; exact h1old
      have h6nb : loc6.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
        rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
      have h6nbk : loc6.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by
        rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nbk
      have h6par : loc6.get? "parent" = some (.ptr o) := by
        rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar
      have h6s : ∀ y ∈ ["_e", "_nx", "_idx", "_j", "_i"], (loc6.get? y).isSome := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        · rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
          exact hsome _ (by simp)
      have hRH0 : t.RH m chs kk m.next 0 [] mA (List.replicate (2 ^ kk) []) := by
        refine ⟨⟨?_, fun i h => ?_⟩, by simp, fun kk' h r hr => by simp at hr, by simp,
          ⟨by rw [← hmA]; simp [allocM], fun P _ hs => hkeepA P hs⟩, by rw [← hmA]; rfl,
          by rw [← hmA]; exact allocM_fresh hfresh _ _⟩
        · rw [← hmA, readMem_alloc_root]; simp [Value.arrOf, List.map_replicate]; rfl
        · simp only [List.getElem_replicate]; rfl
      -- a field of the owner other than the links, through the rehash
      have hkO : ∀ M nchs i, t.RH m chs kk m.next i [] M nchs → ∀ f, f ≠ t.nx → (rdP m o f).isSome →
          rdP M o f = rdP m o f := by
        intro M nchs i hrh f hf hs
        refine keep_fld hrh.2.2.2.2.1 hs (fun w ⟨y, hy, ew⟩ => ?_)
        subst ew
        have hyr : y ∈ rs := by
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨ch, hch', hyc⟩ := List.mem_flatten.mp hy
            exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hyc⟩)
          · simp at hy
        exact fld_nov (hsep y o (Or.inr hyr) (Or.inl rfl)) (fun _ e => hf e.symm)
      let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M nchs loc', σ = M.toStore loc' ∧
        t.RH m chs kk m.next i [] M nchs ∧
        (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" → loc'.get? y = loc6.get? y) ∧
        (loc'.get? "_e").isSome ∧ (loc'.get? "_nx").isSome ∧ (loc'.get? "_idx").isSome ∧ (loc'.get? "_j").isSome ∧
        (loc'.get? "_i").isSome
      refine ex_forN_inv (n := nb) (by rw [evalIndex_var h6old, hofnb]) I ?_
        ⟨mA, _, loc6, rfl, hRH0, fun _ _ _ _ _ _ => rfl, h6s "_e" (by simp), h6s "_nx" (by simp),
          h6s "_idx" (by simp), h6s "_j" (by simp), h6s "_i" (by simp)⟩ ?_
      · -- one old bucket
        rintro i σ hi ⟨M, nchs, loc', rfl, hrh, hfr', he', hnx', hidx', hj', hi'⟩
        rw [toStore_setLocal]
        rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hbEb, ⟨hblk, -, -⟩, -, hrb⟩
        · omega
        have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
        have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc6.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hbs := t.bucket_step hd ho hk30 hblk hrb (by rw [hchl]; exact hi) hrh
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h6 _ (by decide), h5ob, hvb])
          (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
          (by omega) (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6bd) hlen32
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nbk)
          (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nb)
          (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hnx')
          (by rw [Env.get?_set_ne _ (by decide)]; exact hidx') (by rw [Env.get?_set_ne _ (by decide)]; exact hj')
          (p := p) (c := cl p d)
        obtain ⟨σ₁, o₁, hx₁, ho₁, M', nchs', loc'', hσ, hrh', -, -, hfr'', he'', hnx'', hidx'', hj''⟩ := hbs
        refine ⟨σ₁, o₁, hx₁, ho₁, M', nchs', loc'', hσ, hrh', fun y a b' c' e f => ?_, he'', hnx'', hidx'', hj'', ?_⟩
        · rw [hfr'' y a b' c' e]; exact hl y a b' c' e f
        · rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi'
      · -- the old block freed, the owner pointed at the new one
        rintro σ' ⟨M, nchs, loc', rfl, hrh, hfr', -, -, -, -, -⟩
        rw [toStore_setLocal]
        have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
            (loc'.set "_i" (.u32 (UInt32.ofNat nb))).get? y = loc6.get? y := fun y a b' c' e f => by
          rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
        have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlnbk := hl "_nbk" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlob := hl "_ob" (by decide) (by decide) (by decide) (by decide) (by decide)
        have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb)))) (lt (u32l 0) (rv "_old")) =
            .ok (.bool (decide (0 < nb))) := by
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h6old)) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hofnb]
        -- the owner's fields still read as in `m`
        have hbEM : rdP M o t.bE = some vE := by rw [hkO M nchs nb hrh t.bE hd.bE_nx (by rw [hvE]; rfl)]; exact hvE
        have hbNM : rdP M o t.bN = some (.u32 (UInt32.ofNat nb)) := by
          rw [hkO M nchs nb hrh t.bN hd.bN_nx (by rw [hbN]; rfl)]; exact hbN
        -- the rest, from the memory after the free
        have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
            (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
            rdP MF o t.bE = some vE → rdP MF o t.bN = some (.u32 (UInt32.ofNat nb)) →
            Ex p (cl p d) [set (t.c.pf "buckets_elems") (rv "_nbk"), set (t.c.pf "buckets_n") (rv "_nb")]
              (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb))))
              (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o rs ∧
                (∃ nb, rdP σ.toMem o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧
                PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                ∀ b', rdP σ.toMem o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')) := by
          intro MF hMF hbEF hbNF
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par) hbEF (ev_var (by rw [hlnbk]; exact h6nbk))) ?_
          refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par) (by rw [rdP_wrP_fld _ _ hd.bE_bN.symm]; exact hbNF)
            (ev_var (by rw [hlnb]; exact h6nb))) ?_
          obtain ⟨hrep, hbNf, hpwf⟩ := t.grow_final hd ho hchl hk2 hk30 hoN hrh hbN hcnt (by rw [hvE]; rfl) hfl hkeys hlen hMF
          refine ex_nil ⟨rfl, hrep, ⟨2 ^ kk, hbNf, hnk, hpk⟩, hpwf, fun b' hb' => Or.inr ?_⟩
          have : rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bE =
              some (.ptr ⟨.blk m.next, []⟩) := by
            rw [rdP_wrP_fld _ _ hd.bE_bN]; exact rdP_wrP_self (by rw [hbEF]; rfl) _
          simp only [Store.toMem, Mem.toStore] at hb'
          rw [this] at hb'; cases hb'; exact Nat.le_refl _
        rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, -, hj⟩, b, hbEb, ⟨hblk, -, -⟩, hob, hrb⟩
        · refine ex_when hlt0 ?_
          simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          exact hfin M (Or.inl rfl) hbEM hbNM
        · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
          have hpos : 0 < nb := by rw [hj]; exact Nat.two_pow_pos j
          refine ex_when hlt0 ?_
          simp only [hpos, decide_true, if_true, List.cons_append, List.nil_append]
          -- the old block, as it was
          have hbm : (readMem m ⟨.blk b, []⟩).isSome := by rw [hblk]; rfl
          have hbM : readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩ := by
            refine hrh.2.2.2.2.1.2 _ (fun w ⟨x, hx, ew⟩ => ?_) hbm
            subst ew
            have hxr : x ∈ rs := by
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
                exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩)
              · simp at hx
            rw [overlaps_symm]; exact root_nov (hrb x hxr)
          have hbget : M.hp.get? b = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
            rw [← readMem_root, hbM]; exact hblk
          have hbne : b ≠ m.next := by
            have := hfresh.lt (show (m.hp.get? b).isSome by rw [← readMem_root]; exact hbm); omega
          refine ex_cons (x_free (by rw [hlob, h6 _ (by decide), h5ob, hvb]) hbget) ?_
          have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
          exact hfin (freeM M b) (Or.inr ⟨b, hbEb, hob, hrb, hbne, rfl⟩) (by rw [hkF]; exact hbEM)
            (by rw [hkF]; exact hbNM))

    exact ⟨m', hc, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, fun nb0 h0 hle => absurd hgrow (by rw [← hnb0 nb0 h0]; omega)⟩

end G

/-! ## Non-trapping growth arithmetic and `AbsReserveMaybe` -/

/-- Fuel-bounded doubling from `cur` until `cur ≥ n`, matching `loopW "_it" (.lit 32)`. -/
def nextPow2From : Nat → Nat → Nat → Nat
  | 0, cur, _ => cur
  | fuel + 1, cur, n => if cur < n then nextPow2From fuel (cur + cur) n else cur

/-- Smallest power of two `≥ max 4 n` (for `n ≤ 2^30`). -/
def nextPow2Ge4 (n : Nat) : Nat := nextPow2From 32 4 n

private theorem nextPow2From_spec :
    ∀ (fuel j n : Nat), 2 ≤ j → j ≤ 30 → 30 - j < fuel → n ≤ 2 ^ 30 →
      ∃ kk, j ≤ kk ∧ kk ≤ 30 ∧ n ≤ 2 ^ kk ∧ (j < kk → 2 ^ (kk - 1) < n) ∧
        nextPow2From fuel (2 ^ j) n = 2 ^ kk
  | 0, _, _, _, _, hfuel, _ => by omega
  | fuel + 1, j, n, hj2, hj30, hfuel, hn30 => by
    unfold nextPow2From
    by_cases hlt : 2 ^ j < n
    · rw [if_pos hlt]
      have hj1 : j + 1 ≤ 30 := by
        rcases Nat.lt_or_ge j 30 with h | h
        · omega
        · have : j = 30 := by omega
          subst this; omega
      have heq : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      rw [heq]
      obtain ⟨kk, hjk, hk30, hnk, hmin, hres⟩ :=
        nextPow2From_spec fuel (j + 1) n (by omega) hj1 (by omega) hn30
      refine ⟨kk, by omega, hk30, hnk, fun hgt => ?_, hres⟩
      by_cases h1 : j + 1 < kk
      · exact hmin h1
      · have : kk = j + 1 := by omega
        subst this; simpa using hlt
    · rw [if_neg hlt]
      exact ⟨j, Nat.le_refl _, hj30, by omega, fun h => by omega, rfl⟩

theorem nextPow2Ge4_spec {n : Nat} (hn : n ≤ 2 ^ 30) :
    ∃ kk, 2 ≤ kk ∧ kk ≤ 30 ∧ n ≤ 2 ^ kk ∧ (2 < kk → 2 ^ (kk - 1) < n) ∧
      nextPow2Ge4 n = 2 ^ kk :=
  nextPow2From_spec 32 2 n (Nat.le_refl _) (by decide) (by decide) hn

theorem nextPow2Ge4_ge {n : Nat} (hn : n ≤ 2 ^ 30) : n ≤ nextPow2Ge4 n := by
  obtain ⟨_, _, _, hle, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]; exact hle

theorem nextPow2Ge4_ge_4 {n : Nat} (hn : n ≤ 2 ^ 30) : 4 ≤ nextPow2Ge4 n := by
  obtain ⟨kk, hk2, _, _, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]
  exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)

theorem nextPow2Ge4_le_30 {n : Nat} (hn : n ≤ 2 ^ 30) : nextPow2Ge4 n ≤ 2 ^ 30 := by
  obtain ⟨kk, _, hk30, _, _, heq⟩ := nextPow2Ge4_spec hn
  rw [heq]
  exact Nat.pow_le_pow_right (by decide) hk30

private theorem nextPow2From_double_step {fuel j n : Nat}
    (hlt : 2 ^ j < n) :
    nextPow2From (fuel + 1) (2 ^ j) n = nextPow2From fuel (2 ^ (j + 1)) n := by
  rw [nextPow2From, if_pos hlt, show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]

/-- Exact doubling loop lemma: running `loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) ...`
from `_nb = 4` computes the exact power of two `2^kk = nextPow2Ge4 n.toNat`. -/
theorem double_loop_exact {p : Program} {c : Cl} {Q : CSubset.Store → Outcome → Prop}
    {as : List Stmt} {M : Mem} {loc : Env} {n : UInt32}
    (hn : n.toNat ≤ 2 ^ 30)
    (hnb : loc.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))))
    (hnl : loc.get? "n" = some (.u32 n))
    (hit : (loc.get? "_it").isSome)
    (k : ∀ (kk : Nat) loc', 2 ≤ kk → kk ≤ 30 → n.toNat ≤ 2 ^ kk →
      nextPow2Ge4 n.toNat = 2 ^ kk →
      loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) →
      (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) →
      (loc'.get? "_it").isSome →
      Ex p c as (M.toStore loc') Q) :
    Ex p c (loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))] :: as)
      (M.toStore loc) Q := by
  let I : Nat → CSubset.Store → Prop := fun j σ => ∃ loc', σ = M.toStore loc' ∧ 2 + j ≤ 30 ∧
    nextPow2Ge4 n.toNat = nextPow2From (32 - j) (2 ^ (2 + j)) n.toNat ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  let E : CSubset.Store → Prop := fun σ => ∃ kk loc', σ = M.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
    nextPow2Ge4 n.toNat = 2 ^ kk ∧
    loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
    (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc.get? y) ∧ (loc'.get? "_it").isSome
  refine ex_forW_inv (n := 32) rfl I E ?_ ?_ ⟨loc, rfl, by omega, rfl, hnb, fun _ _ _ => rfl, hit⟩
    (fun σ' ⟨kk, loc', h1, h2, h3, h4, h5, h6, h7, h8⟩ => h1 ▸ k kk loc' h2 h3 h4 h5 h6 h7 h8)
  · rintro j σ hj ⟨loc', rfl, hj30, hnp, hnb', hfr, hit'⟩
    rw [toStore_setLocal]
    have hnb'' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "_nb" =
        some (.u32 (UInt32.ofNat (2 ^ (2 + j)))) := by
      rw [Env.get?_set_ne _ (by decide)]; exact hnb'
    have hnl' : (loc'.set "_it" (.u32 (UInt32.ofNat j))).get? "n" = some (.u32 n) := by
      rw [Env.get?_set_ne _ (by decide), hfr _ (by decide) (by decide)]; exact hnl
    have hp2 : 2 ^ (2 + j) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
    have hofn : (UInt32.ofNat (2 ^ (2 + j))).toNat = 2 ^ (2 + j) := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hg : evalExpr (M.toStore (loc'.set "_it" (.u32 (UInt32.ofNat j)))) (lt (rv "_nb") (rv "n")) =
        .ok (.bool (decide (2 ^ (2 + j) < n.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnl') rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofn]
    have hfuel : 32 - j = (32 - (j + 1)) + 1 := by omega
    by_cases hlt : 2 ^ (2 + j) < n.toNat
    · have hj' : 2 + (j + 1) ≤ 30 := by
        rcases Nat.lt_or_ge (2 + j) 30 with h | h
        · omega
        · have : 2 + j = 30 := by omega
          rw [this] at hlt; omega
      have hnp' : nextPow2Ge4 n.toNat = nextPow2From (32 - (j + 1)) (2 ^ (2 + (j + 1))) n.toNat := by
        rw [hnp, hfuel, nextPow2From_double_step hlt, show 2 + j + 1 = 2 + (j + 1) by omega]
      refine Or.inr ⟨by rw [hg]; simp [hlt], ?_⟩
      have hsum : UInt32.ofNat (2 ^ (2 + j)) + UInt32.ofNat (2 ^ (2 + j)) =
          UInt32.ofNat (2 ^ (2 + (j + 1))) := by
        apply UInt32.toNat_inj.mp
        have hp3 : 2 ^ (2 + (j + 1)) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj'
        rw [UInt32.toNat_add, hofn, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ]
        rw [Nat.mod_eq_of_lt (by rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Nat.pow_succ] at hp3; omega)]
        omega
      refine s_var (by rw [hnb'']; rfl)
        (ev_bin_ok (by decide) (by decide) (ev_var hnb'') (ev_var hnb'') rfl) (ex_nil ⟨rfl, ?_⟩)
      refine ⟨_, rfl, hj', hnp', by rw [Env.get?_set_self, hnb'']; simp [hsum], fun y h1 h2 => ?_, ?_⟩
      · rw [Env.get?_set_ne _ h1, Env.get?_set_ne _ h2]; exact hfr y h1 h2
      · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hit'
    · have hnp' : nextPow2Ge4 n.toNat = 2 ^ (2 + j) := by
        rw [hnp, hfuel]; unfold nextPow2From; rw [if_neg hlt]
      refine Or.inl ⟨by rw [hg]; simp [hlt], 2 + j, _, rfl, by omega, hj30, by omega, hnp', hnb'',
        fun y h1 h2 => by rw [Env.get?_set_ne _ h2]; exact hfr y h1 h2,
        by rw [Env.isSome_get?_set]; exact hit'⟩
  · rintro σ ⟨loc', -, h, -⟩
    omega

/-- Exact allocator-history update on a granted reserve growth: allocate `next`
and, if an old backing block `ob` existed, free it. -/
def rsvGrowthAh (req : AllocReq) (B : Option Nat) (next : Nat) (ah : List AllocEv) : List AllocEv :=
  match B with
  | some ob => .free ob :: .alloc req next :: ah
  | none    => .alloc req next :: ah

namespace G

variable (t : G)

/-- `AbsReserveMaybe`'s statements. -/
def absMSS : List Stmt :=
  [ set (lv "_old") (t.c.rpf "buckets_n")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nb") (u32l 4)
    , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
    , .alloc "_nbk" (Thash.arrTy t.c) (some (.var "_nb"))
    , when (eq (rv "_nbk") (.null (Thash.arrTy t.c))) [ret (bl false)]
    , set (lv "_ob") (t.c.rpf "buckets_elems")
    , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
    , .forN "_i" (.var "_old") (Stmt.block t.bucketSS)
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Thash.arrTy t.c)]
    , set (t.c.pf "buckets_elems") (rv "_nbk")
    , set (t.c.pf "buckets_n") (rv "_nb") ]
  , ret (bl true) ]

theorem absReserveMaybe_body : (Thash.absReserveMaybeDef t.c).body = Stmt.block t.absMSS := rfl

/-- Exact non-trapping `AbsReserveMaybe(o, n)` execution (`n ≤ 2^30`), tracking
exact `nextPow2Ge4`, `(al, ah, next)`, `Rep`, `PWrites`, `Fresh`, and backing block. -/
theorem absReserveMaybe_exact (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    let old := match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0
    let obOpt := match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let req : AllocReq := ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
    (n.toNat ≤ old →
      callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m, some (.bool true))) ∧
    (old < n.toNat →
      (m.al.grant m.ah req = false →
        callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
          .ok ({ m with ah := .refuse req :: m.ah }, some (.bool false))) ∧
      (m.al.grant m.ah req = true →
        ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
          t.Rep m' o rs ∧
          rdP m' o t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n.toNat))) ∧
          rdP m' o t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧ m'.ah = rsvGrowthAh req obOpt m.next m.ah ∧ m'.next = m.next + 1)) := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs, hbN, hcnt, hcase, hperm, hnd, hfl, hkeys, hsep, hlen⟩ := hr
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hofnb : (UInt32.ofNat nb).toNat = nb := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have holdEq : (match rdP m o t.bN with | some (.u32 x) => x.toNat | _ => 0) = nb := by
    simp [hbN, hofnb]
  have hchl : chs.length = nb := by
    rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, ⟨-, h, -⟩, -⟩
    · rfl
    · exact h
  have ho : t.Old m rs nb chs o := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, hperm, hnd, hsep, hfresh⟩
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).1
    · rcases hcase with ⟨-, -, rfl⟩ | ⟨-, b, -, ⟨-, -, h⟩, -⟩
      · simp at hi
      · exact (h i hi).2
  have hoN : o.root ≠ .blk m.next :=
    Tpool.root_ne_next hfresh (P := fldPath o t.bN) (by rw [show readMem m (fldPath o t.bN) = rdP m o t.bN from rfl, hbN]; rfl)
      |> fun h => by simpa [fldPath] using h
  have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "AbsReserveMaybe") (ps := [("n", .scalar .u32)])
    (r := some (.scalar .bool)) (ls := t.absLs) (body := t.absMSS) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 n] t.absLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs]; th_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs]; th_get hown
  have hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"],
      (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> th_get hown
  -- `_old = buckets_n`, and the test
  have hx1 := x_set_var (p := p) (c := cl p d) (hsome "_old" (by simp) |> Option.isSome_iff_exists.mp |>.choose_spec)
    (ev_pq hpar hbN)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat nb)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 n) := by rw [h1 _ (by decide)]; exact hnl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (nb < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofnb]
  dsimp only
  rw [holdEq]
  refine ⟨fun hle => ?_, fun hgrow => ?_⟩
  · -- room suffices (`n ≤ nb`)
    have hng : ¬ nb < n.toNat := by omega
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .bool true) hlk hfr t.absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
    exact hc
  · -- growth needed (`nb < n`): compute `_nb = nextPow2Ge4 n.toNat`
    have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_idx", "_it", "_bd", "_ob", "_nbk", "_e", "_nx"], (loc1.get? y).isSome := by
      intro y hy
      have hy' : y ≠ "_old" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nb")
      (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec (rfl : evalExpr _ (u32l 4) = .ok (.u32 (Nat.toUInt32 4)))
    generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
    have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
      rw [← hl2, Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
    have hdl := double_loop_exact (p := p) (c := cl p d) (M := m) (loc := loc2) (as := [])
      (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ n.toNat ≤ 2 ^ kk ∧
        nextPow2Ge4 n.toNat = 2 ^ kk ∧
        loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
        (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
      hn h2nb (by rw [h2 _ (by decide)]; exact h1n)
      (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
      (fun kk loc' a b c' d' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', d', e, f, g⟩)
    obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, hnpEq, h3nb, h3fr, -⟩ := Th.ex_single hdl
    subst ho3
    have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b c' => by
      rw [h3fr y a b, h2 y a, h1 y c']
    have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hreq : allocReq p (m.toStore loc3) (Thash.arrTy t.c) (some (.var "_nb")) =
        .ok (⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) .null) := by
      have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Thash.arrTy, hle, if_true,
        zeroOfTy, bind, Except.bind]
    have hnbk3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nbk").isSome by
      rw [h3 _ (by decide) (by decide) (by decide)]; exact hsome "_nbk" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- refused -> return `false`
      have hgrk : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = false := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_none (p := p) (c := cl p d) hnbk3 hreq hgrk
      have h4nbk : (loc3.set "_nbk" .null).get? "_nbk" = some .null := by
        rw [Env.get?_set_self, hnbk3]; rfl
      obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some
        (P := fun m' v => m' = { m with ah := .refuse ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩ :: m.ah } ∧ v = .bool false)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
          (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl) ?_)))
        simp only [if_true, List.cons_append]
        exact ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [Store.toMem, Mem.toStore, hnpEq], rfl⟩)
      exact hc
    · -- granted -> rehash, free old, update owner, return `true`
      have hgrk : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = true := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_some (p := p) (c := cl p d) hnbk3 hreq hgrk
      change execAt p (cl p d) _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩).toStore
          (loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf (2 ^ kk) .null) ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ = mA at hx4
      generalize hl4 : loc3.set "_nbk" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4nbk : loc4.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnbk3]; rfl
      have h4 : ∀ y, y ≠ "_nbk" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → loc4.get? y = loc0.get? y :=
        fun y a b c' d' => by rw [← hl4, Env.get?_set_ne _ a, h3 y b c' d']
      have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs => by
        rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs)
      have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
        rw [show rdP mA o t.cnt = readMem mA (fldPath o t.cnt) from rfl, hkeepA _ (by
          rw [show readMem m (fldPath o t.cnt) = rdP m o t.cnt from rfl, hcnt]; rfl)]
        exact hcnt
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.bE).isSome by
        rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.ptr (.strct t.c.elem), some (2 ^ kk)⟩ m.next :: m.ah := by rw [← hmA]; rfl
      obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some
        (P := fun m' v => v = .bool true ∧
          t.Rep m' o rs ∧
          rdP m' o t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n.toNat))) ∧
          rdP m' o t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧
          m'.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
            (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
          m'.next = m.next + 1)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
        refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nbk) rfl rfl) ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        -- `_ob = buckets_elems`, `_bd = n + 1`
        refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
          (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar)
            (by rw [show rdP mA o t.bE = readMem mA (fldPath o t.bE) from rfl, hkeepA _ (by
              rw [show readMem m (fldPath o t.bE) = rdP m o t.bE from rfl, hvE]; rfl)]; exact hvE)) ?_
        generalize hl5 : loc4.set "_ob" vE = loc5
        have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
        have h5ob : loc5.get? "_ob" = some vE := by
          rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
        refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
          (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_bd" (by simp))
          (ev_bin_ok (by decide) (by decide)
            (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar) hcntA)
            rfl rfl) ?_
        generalize hl6 : loc5.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc6
        have h6 : ∀ y, y ≠ "_bd" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
        have h6bd : loc6.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
          rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
        have h6old : loc6.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
          rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide),
            h3fr _ (by decide) (by decide), h2 _ (by decide)]; exact h1old
        have h6nb : loc6.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
          rw [h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
        have h6nbk : loc6.get? "_nbk" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nbk
        have h6par : loc6.get? "parent" = some (.ptr o) := by
          rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]; exact hpar
        have h6s : ∀ y ∈ ["_e", "_nx", "_idx", "_j", "_i"], (loc6.get? y).isSome := by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;>
          · rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide)]
            exact hsome _ (by simp)
        have hRH0 : t.RH m chs kk m.next 0 [] mA (List.replicate (2 ^ kk) []) := by
          refine ⟨⟨?_, fun i h => ?_⟩, by simp, fun kk' h r hr => by simp at hr, by simp,
            ⟨by rw [← hmA]; simp [allocM], fun P _ hs => hkeepA P hs⟩, by rw [← hmA]; rfl,
            by rw [← hmA]; exact allocM_fresh hfresh _ _⟩
          · rw [← hmA, readMem_alloc_root]; simp [Value.arrOf, List.map_replicate]; rfl
          · simp only [List.getElem_replicate]; rfl
        have hkO : ∀ M nchs i, t.RH m chs kk m.next i [] M nchs → ∀ f, f ≠ t.nx → (rdP m o f).isSome →
            rdP M o f = rdP m o f := by
          intro M nchs i hrh f hf hs
          refine keep_fld hrh.2.2.2.2.1 hs (fun w ⟨y, hy, ew⟩ => ?_)
          subst ew
          have hyr : y ∈ rs := by
            rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨ch, hch', hyc⟩ := List.mem_flatten.mp hy
              exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hyc⟩)
            · simp at hy
          exact fld_nov (hsep y o (Or.inr hyr) (Or.inl rfl)) (fun _ e => hf e.symm)
        let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M nchs loc', σ = M.toStore loc' ∧
          t.RH m chs kk m.next i [] M nchs ∧
          M.al = mA.al ∧ M.ah = mA.ah ∧
          (∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" → loc'.get? y = loc6.get? y) ∧
          (loc'.get? "_e").isSome ∧ (loc'.get? "_nx").isSome ∧ (loc'.get? "_idx").isSome ∧ (loc'.get? "_j").isSome ∧
          (loc'.get? "_i").isSome
        refine ex_forN_inv (n := nb) (by rw [evalIndex_var h6old, hofnb]) I ?_
          ⟨mA, _, loc6, rfl, hRH0, rfl, rfl, fun _ _ _ _ _ _ => rfl, h6s "_e" (by simp), h6s "_nx" (by simp),
            h6s "_idx" (by simp), h6s "_j" (by simp), h6s "_i" (by simp)⟩ ?_
        · -- one old bucket
          rintro i σ hi ⟨M, nchs, loc', rfl, hrh, hMal, hMah, hfr', he', hnx', hidx', hj', hi'⟩
          rw [toStore_setLocal]
          rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hbEb, ⟨hblk, -, -⟩, -, hrb⟩
          · omega
          have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
          have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
              (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc6.get? y := fun y a b' c' e f => by
            rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
          have hbs := t.bucket_step hd ho hk30 hblk hrb (by rw [hchl]; exact hi) hrh
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h6 _ (by decide), h5ob, hvb])
            (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
            (by omega) (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6bd) hlen32
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nbk)
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6nb)
            (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hnx')
            (by rw [Env.get?_set_ne _ (by decide)]; exact hidx') (by rw [Env.get?_set_ne _ (by decide)]; exact hj')
            (p := p) (c := cl p d)
          obtain ⟨σ₁, o₁, hx₁, ho₁, M', nchs', loc'', hσ, hrh', hMal', hMah', hfr'', he'', hnx'', hidx'', hj''⟩ := hbs
          refine ⟨σ₁, o₁, hx₁, ho₁, M', nchs', loc'', hσ, hrh', hMal'.trans hMal, hMah'.trans hMah,
            fun y a b' c' e f => by rw [hfr'' y a b' c' e]; exact hl y a b' c' e f,
            he'', hnx'', hidx'', hj'',
            by rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi'⟩
        · -- free old block if allocated, update owner fields, return `true`
          rintro σ' ⟨M, nchs, loc', rfl, hrh, hMal, hMah, hfr', -, -, -, -, -⟩
          rw [toStore_setLocal]
          have hl : ∀ y, y ≠ "_e" → y ≠ "_nx" → y ≠ "_idx" → y ≠ "_j" → y ≠ "_i" →
              (loc'.set "_i" (.u32 (UInt32.ofNat nb))).get? y = loc6.get? y := fun y a b' c' e f => by
            rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
          have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlnbk := hl "_nbk" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlob := hl "_ob" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb)))) (lt (u32l 0) (rv "_old")) =
              .ok (.bool (decide (0 < nb))) := by
            refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h6old)) rfl).trans ?_
            simp [UInt32.lt_iff_toNat_lt, hofnb]
          have hbEM : rdP M o t.bE = some vE := by rw [hkO M nchs nb hrh t.bE hd.bE_nx (by rw [hvE]; rfl)]; exact hvE
          have hbNM : rdP M o t.bN = some (.u32 (UInt32.ofNat nb)) := by
            rw [hkO M nchs nb hrh t.bN hd.bN_nx (by rw [hbN]; rfl)]; exact hbN
          have hMfr : M.Fresh := hrh.2.2.2.2.2.2
          have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.bE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
              (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
              rdP MF o t.bE = some vE → rdP MF o t.bN = some (.u32 (UInt32.ofNat nb)) →
              MF.Fresh → MF.al = m.al →
              MF.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
                (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
              MF.next = m.next + 1 →
              Ex p (cl p d) [set (t.c.pf "buckets_elems") (rv "_nbk"), set (t.c.pf "buckets_n") (rv "_nb"), ret (bl true)]
                (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat nb))))
                (fun σ out => ∃ v, outV out = some v ∧ v = .bool true ∧
                  t.Rep σ.toMem o rs ∧
                  rdP σ.toMem o t.bN = some (.u32 (UInt32.ofNat (nextPow2Ge4 n.toNat))) ∧
                  rdP σ.toMem o t.bE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                  σ.toMem.Fresh ∧
                  (∀ b', rdP σ.toMem o t.bE = some (.ptr ⟨.blk b', []⟩) →
                    t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  σ.toMem.al = m.al ∧
                  σ.toMem.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
                    (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                  σ.toMem.next = m.next + 1) := by
            intro MF hMF hbEF hbNF hMFf hMFal hMFah hMFnx
            refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par) hbEF (ev_var (by rw [hlnbk]; exact h6nbk))) ?_
            refine ex_cons (x_set_pq (by rw [hlpar]; exact h6par)
              (by rw [rdP_wrP_fld _ _ hd.bE_bN.symm]; exact hbNF) (ev_var (by rw [hlnb]; exact h6nb))) ?_
            obtain ⟨hrep, hbNf, hpwf⟩ := t.grow_final hd ho hchl hk2 hk30 hoN hrh hbN hcnt (by rw [hvE]; rfl)
              hfl hkeys hlen hMF
            have hbEf : rdP (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))) o t.bE =
                some (.ptr ⟨.blk m.next, []⟩) := by
              rw [rdP_wrP_fld _ _ hd.bE_bN]; exact rdP_wrP_self (by rw [hbEF]; rfl) _
            have hfrf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).Fresh :=
              wrP_fresh (wrP_fresh hMFf _ _ _) _ _ _
            have half : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).al = m.al := by
              rw [wrP_al_eq, wrP_al_eq]; exact hMFal
            have hahf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).ah =
                rsvGrowthAh ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩
                  (match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
              rw [wrP_ah_eq, wrP_ah_eq]; exact hMFah
            have hnxf : (wrP (wrP MF o t.bE (.ptr ⟨.blk m.next, []⟩)) o t.bN (.u32 (UInt32.ofNat (2 ^ kk)))).next = m.next + 1 := by
              rw [wrP_next, wrP_next]; exact hMFnx
            refine ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hrep, ?_, hbEf, hpwf, hfrf, fun b' hb' => ?_, half, hahf, hnxf⟩
            · rw [hnpEq]; exact hbNf
            · simp only [Store.toMem, Mem.toStore] at hb'
              rw [hbEf] at hb'; cases hb'; exact Or.inr (Nat.le_refl _)
          rcases hcase with ⟨rfl, hbEnull, -⟩ | ⟨⟨j, -, -, hj⟩, b, hbEb, ⟨hblk, -, -⟩, hob, hrb⟩
          · refine ex_when hlt0 ?_
            simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
            refine hfin M (Or.inl rfl) hbEM hbNM hMfr (hMal.trans hmA_al) ?_ hrh.2.2.2.2.2.1
            rw [hMah, hmA_ah, hbEnull, hnpEq]; rfl
          · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hbEb] at hvE; exact (Option.some.inj hvE).symm
            have hpos : 0 < nb := by rw [hj]; exact Nat.two_pow_pos j
            refine ex_when hlt0 ?_
            simp only [hpos, decide_true, if_true, List.cons_append]
            have hbm : (readMem m ⟨.blk b, []⟩).isSome := by rw [hblk]; rfl
            have hbM : readMem M ⟨.blk b, []⟩ = readMem m ⟨.blk b, []⟩ := by
              refine hrh.2.2.2.2.1.2 _ (fun w ⟨x, hx, ew⟩ => ?_) hbm
              subst ew
              have hxr : x ∈ rs := by
                rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨ch, hch', hxc⟩ := List.mem_flatten.mp hx
                  exact ho.mem t (List.mem_flatten.mpr ⟨ch, List.mem_of_mem_take hch', hxc⟩)
                · simp at hx
              rw [overlaps_symm]; exact root_nov (hrb x hxr)
            have hbget : M.hp.get? b = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
              rw [← readMem_root, hbM]; exact hblk
            have hbne : b ≠ m.next := by
              have := hfresh.lt (show (m.hp.get? b).isSome by rw [← readMem_root]; exact hbm); omega
            refine ex_cons (x_free (by rw [hlob, h6 _ (by decide), h5ob, hvb]) hbget) ?_
            have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
            refine hfin (freeM M b) (Or.inr ⟨b, hbEb, hob, hrb, hbne, rfl⟩)
              (by rw [hkF]; exact hbEM) (by rw [hkF]; exact hbNM)
              (free_fresh hMfr b) (hMal.trans hmA_al) ?_ hrh.2.2.2.2.2.1
            simp only [freeM, hMah, hmA_ah, hbEb, hnpEq, rsvGrowthAh])
      exact ⟨m', hc, hP⟩

/-- **`AbsReserveMaybe(o, n)`**, `n ≤ 2^30`: non-trapping `AbsReserve(o, n)`.
When `buckets_n < n` and the allocator refuses the bucket array, it returns
`false` with the index and memory unchanged (and the refusal recorded in `ah`).
Otherwise it returns `true`, the memory holds the same set with at least `n`
buckets (and never fewer than before), unchanged when there were already enough
buckets, and only the owner's fields, the rows' links, and the old block are
written. -/
theorem absReserveMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ nb', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
        .ok ({ m with ah := .refuse ⟨.ptr (.strct t.c.elem), some nb'⟩ :: m.ah }, some (.bool false)) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30 ∧
        ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat ≤ nb) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → n.toNat ≤ nb0.toNat → m' = m := by
  have hr0 := hr
  obtain ⟨nb, _, hbN, _, hcase, -⟩ := hr
  have hnb30 : nb ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hofnb : (UInt32.ofNat nb).toNat = nb := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hnb0 : ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat = nb := fun nb0 h0 => by
    rw [hbN] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, hofnb]
  have hex := t.absReserveMaybe_exact hv hlk hown hr0 hfresh n hn d
  dsimp only at hex
  rw [show (match rdP m o t.bN with | some (.u32 x) => x.toNat | _ => 0) = nb by simp [hbN, hofnb]] at hex
  by_cases hle : n.toNat ≤ nb
  · right
    refine ⟨m, hex.1 hle, hr0, ⟨nb, hbN, hle, hnb30, fun nb0 h0 => by rw [hnb0 nb0 h0]; exact Nat.le_refl _⟩,
      PWrites.refl _ _, hfresh, fun b' hb' => Or.inl ⟨b', hb', rfl⟩, fun _ _ _ => rfl⟩
  · have hgrow : nb < n.toNat := by omega
    cases hgr : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some (nextPow2Ge4 n.toNat)⟩ with
    | false =>
      left
      exact ⟨nextPow2Ge4 n.toNat, (hex.2 hgrow).1 hgr, hgr, fun nb0 h0 => by rw [hnb0 nb0 h0]; exact hgrow⟩
    | true =>
      right
      obtain ⟨m', hc, hrep', hbN', _, hpw', hfr', hblk', -⟩ := (hex.2 hgrow).2 hgr
      have hge := nextPow2Ge4_ge hn
      have hle30 := nextPow2Ge4_le_30 hn
      exact ⟨m', hc, hrep', ⟨nextPow2Ge4 n.toNat, hbN', hge, hle30,
        fun nb0 h0 => by rw [hnb0 nb0 h0]; omega⟩, hpw', hfr', hblk',
        fun nb0 h0 hle0 => absurd hgrow (by rw [← hnb0 nb0 h0]; omega)⟩

/-- **`Release(o)`** on an empty `Thash` (`rs = []`): frees the bucket array if
allocated (`buckets_n > 0`) and resets `buckets_elems = NULL`, `buckets_n = 0`
(leaving `n = 0`, identical to start). A no-op when unallocated. Preserves
`m.al`, `m.next`, and `m.Fresh`; records `.free ob` on `m.ah` iff allocated. -/
theorem release_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o []) (hfresh : m.Fresh) (d : Nat) :
    let obOpt := match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o) = .ok (m', none) ∧
      t.Rep m' o [] ∧
      rdP m' o t.bE = some .null ∧ rdP m' o t.bN = some (.u32 (UInt32.ofNat 0)) ∧
      rdP m' o t.cnt = some (.u32 (UInt32.ofNat 0)) ∧
      PWrites (t.opW m o (· ∈ [])) m m' ∧ m'.Fresh ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = obOpt.elim m.ah (fun ob => .free ob :: m.ah) := by
  have hd := hv.distinct
  have hg := t.rep_glob hr hown
  obtain ⟨nb, chs, hbN, hcnt, hcase, -, -, -, -, hsep, hlen⟩ := id hr
  let relLs : List LocalDef := [u32L "_old", Thash.bucketsL t.c "_ob"]
  let relSS : List Stmt :=
    [ set (lv "_old") (t.c.rpf "buckets_n")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (t.c.rpf "buckets_elems")
      , .free "_ob" (Thash.arrTy t.c)
      , set (t.c.pf "buckets_elems") (.null (Thash.arrTy t.c))
      , set (t.c.pf "buckets_n") (u32l 0) ] ]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Release") (ps := []) (r := none)
    (ls := relLs) (body := relSS) rfl (by
      intro ld hld
      simp only [relLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] relLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [relLs, Thash.bucketsL]; th_get hown
  have hold0 : (loc0.get? "_old").isSome := by
    rw [← hloc]; simp only [relLs, Thash.bucketsL]; th_get hown
  have hob0 : (loc0.get? "_ob").isSome := by
    rw [← hloc]; simp only [relLs, Thash.bucketsL]; th_get hown
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hold0
  have hx1 := x_set_var (p := p) (c := cl p d) (m := m) hw0 (ev_pq hpar hbN)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat nb)) = loc1 at hx1
  have h1par : loc1.get? "parent" = some (.ptr o) := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat nb)) := by
    rw [← hl1, Env.get?_set_self, hw0]; rfl
  have h1ob : (loc1.get? "_ob").isSome := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hob0
  rcases hcase with ⟨rfl, hbEnull, -⟩ | ⟨⟨j, -, hj30, rfl⟩, b, hbEb, hbk, hob, -⟩
  · -- unallocated (`nb = 0`): no-op
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool false) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    subst hm'
    exact ⟨m', hc, hr, hbEnull, hbN, hcnt, PWrites.refl _ _, hfresh, rfl, rfl, by simp [hbEnull]⟩
  · -- allocated (`nb = 2^j > 0`): free `b`, set `buckets_elems = NULL`, `buckets_n = 0`
    have hpowLe : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hofNb : (UInt32.ofNat (2 ^ j)).toNat = 2 ^ j := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofNb, hpos]
    obtain ⟨wob, hwob⟩ := Option.isSome_iff_exists.mp h1ob
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hwob (ev_pq h1par hbEb)
    generalize hl2 : loc1.set "_ob" (.ptr ⟨.blk b, []⟩) = loc2 at hx2
    have h2par : loc2.get? "parent" = some (.ptr o) := by
      rw [← hl2, Env.get?_set_ne _ (by decide)]; exact h1par
    have h2ob : loc2.get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl2, Env.get?_set_self, hwob]; rfl
    have hbget : m.hp.get? b = some (.arr (chs.map (fun ch => encPtr ch.head?))) := by
      rw [← readMem_root]; exact hbk.1
    have hfree : execAt p (cl p d) (.free "_ob" (Thash.arrTy t.c)) (m.toStore loc2) =
        .ok ((freeM m b).toStore loc2, .normal) := x_free h2ob hbget
    have hkF : ∀ f, rdP (freeM m b) o f = rdP m o f := fun f =>
      readMem_free_ne (by simpa [fldPath] using hob)
    let m1 := freeM m b
    let m2 := wrP m1 o t.bE .null
    let m3 := wrP m2 o t.bN (.u32 (UInt32.ofNat 0))
    have hbE1 : rdP m1 o t.bE = some (.ptr ⟨.blk b, []⟩) := by rw [hkF]; exact hbEb
    have hbN1 : rdP m1 o t.bN = some (.u32 (UInt32.ofNat (2 ^ j))) := by rw [hkF]; exact hbN
    have hcnt1 : rdP m1 o t.cnt = some (.u32 (UInt32.ofNat 0)) := by rw [hkF]; exact hcnt
    have hbN2 : rdP m2 o t.bN = some (.u32 (UInt32.ofNat (2 ^ j))) := by
      rw [rdP_wrP_fld _ _ hd.bE_bN.symm]; exact hbN1
    have hbE3 : rdP m3 o t.bE = some .null := by
      rw [rdP_wrP_fld _ _ hd.bE_bN]; exact rdP_wrP_self (by rw [hbE1]; rfl) _
    have hbN3 : rdP m3 o t.bN = some (.u32 (UInt32.ofNat 0)) :=
      rdP_wrP_self (by rw [hbN2]; rfl) _
    have hcnt3 : rdP m3 o t.cnt = some (.u32 (UInt32.ofNat 0)) := by
      rw [rdP_wrP_fld _ _ hd.cnt_bN, rdP_wrP_fld _ _ hd.cnt_bE]; exact hcnt1
    have hRep3 : t.Rep m3 o [] :=
      ⟨0, [], hbN3, hcnt3, Or.inl ⟨rfl, hbE3, rfl⟩, List.Perm.refl [], List.nodup_nil,
        (fun _ h => by cases h), (fun _ => List.Pairwise.nil), hsep, hlen⟩
    have hpw1 : PWrites (t.opW m o (· ∈ [])) m m1 :=
      PWrites.free (PWrites.refl _ _) (Or.inr (Or.inr ⟨b, hbEb, rfl⟩))
    have hpw2 : PWrites (t.opW m o (· ∈ [])) m m2 :=
      hpw1.wrP (Or.inl ⟨t.bE, by simp [parFields], rfl⟩) _
    have hpw3 : PWrites (t.opW m o (· ∈ [])) m m3 :=
      hpw2.wrP (Or.inl ⟨t.bN, by simp [parFields], rfl⟩) _
    have hfr3 : m3.Fresh := wrP_fresh (wrP_fresh (free_fresh hfresh b) _ _ _) _ _ _
    have hal3 : m3.al = m.al := by
      change (wrP (wrP (freeM m b) _ _ _) _ _ _).al = m.al
      rw [wrP_al_eq, wrP_al_eq]; rfl
    have hnx3 : m3.next = m.next := by
      change (wrP (wrP (freeM m b) _ _ _) _ _ _).next = m.next
      rw [wrP_next, wrP_next]; rfl
    have hah3 : m3.ah = .free b :: m.ah := by
      change (wrP (wrP (freeM m b) _ _ _) _ _ _).ah = .free b :: m.ah
      rw [wrP_ah_eq, wrP_ah_eq]; rfl
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m3) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_cons hx2 (ex_cons hfree (ex_cons (x_set_pq h2par hbE1 rfl)
        (ex_cons (x_set_pq h2par hbN2 rfl) (ex_nil ⟨rfl, rfl⟩)))))
    rw [hm'] at hc
    exact ⟨m3, hc, hRep3, hbE3, hbN3, hcnt3, hpw3, hfr3, hal3, hnx3, by simp [hbEb, hah3]⟩

end G

/-! ## The scalar key -/

namespace Th

variable (t : Th)

/-- **`AbsReserve(o, n)`**, `n ≤ 2^30`: it traps when it must grow and the
allocator refuses the bucket array; otherwise the memory holds the same set
with at least `n` buckets, and only the owner's fields, the rows' links and
the old block are written (the new block is fresh). -/
theorem absReserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ kt nb', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30) ∧ PWrites (t.opW m o (· ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → n.toNat ≤ nb0.toNat → m' = m := by
  rcases t.toG.absReserve_spec hv hlk hown ((t.rep_iff).mp hr) hfresh n hn d with h | ⟨m', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨m', h1, (t.rep_iff).mpr h2, h3⟩

/-- **`AbsReserveMaybe(o, n)`**, `n ≤ 2^30`: non-trapping `AbsReserve(o, n)` for a scalar-keyed `Thash`. -/
theorem absReserveMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 30) (d : Nat) :
    (∃ nb', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
        .ok ({ m with ah := .refuse ⟨.ptr (.strct t.c.elem), some nb'⟩ :: m.ah }, some (.bool false)) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb'⟩ = false ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat < n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o rs ∧
      (∃ nb, rdP m' o t.bN = some (.u32 (UInt32.ofNat nb)) ∧ n.toNat ≤ nb ∧ nb ≤ 2 ^ 30 ∧
        ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → nb0.toNat ≤ nb) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.bE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ nb0 : UInt32, rdP m o t.bN = some (.u32 nb0) → n.toNat ≤ nb0.toNat → m' = m := by
  rcases t.toG.absReserveMaybe_spec hv hlk hown ((t.rep_iff).mp hr) hfresh n hn d with h | ⟨m', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨m', h1, (t.rep_iff).mpr h2, h3⟩

/-- **`Release(o)`** on an empty scalar-keyed `Thash` (`rs = []`): frees the
bucket array if allocated and resets owner fields to start state. -/
theorem release_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o []) (hfresh : m.Fresh) (d : Nat) :
    let obOpt := match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o) = .ok (m', none) ∧
      t.Rep m' o [] ∧
      rdP m' o t.bE = some .null ∧ rdP m' o t.bN = some (.u32 (UInt32.ofNat 0)) ∧
      rdP m' o t.cnt = some (.u32 (UInt32.ofNat 0)) ∧
      PWrites (t.opW m o (· ∈ [])) m m' ∧ m'.Fresh ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = obOpt.elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨m', h1, h2, h3⟩ := t.toG.release_spec hv hlk hown ((t.rep_iff).mp hr) hfresh d
  exact ⟨m', h1, (t.rep_iff).mpr h2, h3⟩

end Th

end Amcc.Gen.ThashC