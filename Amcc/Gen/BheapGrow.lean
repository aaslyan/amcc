import Amcc.Gen.BheapDown

/-!
# `Bheap`: what the representation reads, and `Reserve`

* `rep_frame`: `Rep` reads only the owner's three fields, the rows' key,
  `idx` and flag, and the block the owner points at; a memory agreeing on
  those holds the same set.
* `reserve_spec`: `Reserve(o, r)` grows the array when `n + r` passes `max`,
  to `max(2·max, 4)` (`amc`'s rule: one doubling), by allocate, copy, free.
  A refused allocation traps (`amc`: `FatalErrorExit`). Otherwise the set is
  unchanged, there is room for one more when `r > 0`, and only the owner's
  fields and the old block are written; a new block is fresh.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (freeM allocM readMem_alloc_ne readMem_alloc_root readMem_free_ne allocM_fresh free_fresh rsvGrowthAh)

namespace Bh

variable (t : Bh)

/-- What `Rep` reads: the owner's fields, the rows' fields, the block. -/
def repFp (m : Mem) (o : Path) (rs : List Path) (r : Path) : Prop :=
  (∃ f ∈ t.parFields, r = fldPath o f) ∨ (∃ x f, x ∈ rs ∧ f ∈ t.rowFields ∧ r = fldPath x f) ∨ t.blkW m o r

theorem rdP_keep {m m' : Mem} {o : Path} {rs : List Path} {x : Path} {f : Ident}
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) (hx : x ∈ rs) (hf : f ∈ t.rowFields) :
    rdP m' x f = rdP m x f := hag _ (Or.inr (Or.inl ⟨x, f, hx, hf, rfl⟩))

theorem rdO_keep {m m' : Mem} {o : Path} {rs : List Path} {f : Ident}
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) (hf : f ∈ t.parFields) :
    rdP m' o f = rdP m o f := hag _ (Or.inl ⟨f, hf, rfl⟩)

/-- **`Rep` reads only `repFp`.** -/
theorem rep_frame {m m' : Mem} {o : Path} {rs : List Path} (hr : t.Rep m o rs)
    (hag : ∀ r, t.repFp m o rs r → readMem m' r = readMem m r) : t.Rep m' o rs := by
  obtain ⟨hs, mx, hn, hmx, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hmem : ∀ x ∈ hs, x ∈ rs := fun x hx => hperm.mem_iff.mp hx
  have hkN : ∀ x ∈ hs, t.keyN m' x = t.keyN m x := fun x hx => by
    unfold keyN; rw [t.rdP_keep hag (hmem x hx) (by simp [rowFields])]
  refine ⟨hs, mx, by rw [t.rdO_keep hag (by simp [parFields])]; exact hn,
    by rw [t.rdO_keep hag (by simp [parFields])]; exact hmx, ?_, hle, hmx30, hperm, hnd,
    fun x hx => by rw [t.rdP_keep hag (hmem x hx) (by simp [rowFields])]; exact hfl x hx,
    fun x hx => by rw [hkN x hx]; exact hkey x hx,
    BheapModel.heap_congr _ hheap (fun x hx => by unfold kf; rw [hkN x hx]), hsep, hlen⟩
  have hE : rdP m' o t.eE = rdP m o t.eE := t.rdO_keep hag (by simp [parFields])
  rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hb, ⟨vs, hvs, hvl, hvp, hAL, hcs⟩, hob⟩
  · exact Or.inl ⟨h0, by rw [hE]; exact h1⟩
  · refine Or.inr ⟨hpos, b, by rw [hE]; exact hb, ⟨vs, ?_, hvl, hvp, hAL, fun i hi hne => ?_⟩, hob⟩
    · rw [hag _ (Or.inr (Or.inr ⟨b, hb, rfl⟩))]; exact hvs
    · rw [t.rdP_keep hag (hmem _ (List.getElem_mem hi)) (by simp [rowFields])]; exact hcs i hi hne

/-! ## The array copied into a new block -/

/-- The new block after copying `k` of the old block's entries. -/
def vsC (vs : List Value) (nm k : Nat) : List Value :=
  (List.range nm).map (fun i => if i < k then vs.getD i .null else .null)

theorem vsC_length (vs : List Value) (nm k : Nat) : (vsC vs nm k).length = nm := by simp [vsC]

theorem vsC_zero (vs : List Value) (nm : Nat) : vsC vs nm 0 = List.replicate nm .null := by
  simp [vsC, List.map_const']

theorem vsC_succ {vs : List Value} {nm k : Nat} (hk : k < vs.length) (hkn : k < nm) :
    (vsC vs nm k).set k vs[k] = vsC vs nm (k + 1) := by
  apply List.ext_getElem (by simp [vsC_length])
  intro i h1 h2
  simp only [vsC, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hi : k = i
  · subst hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · rw [if_neg hi]
    by_cases h : i < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem vsC_get {vs : List Value} {nm k i : Nat} (hi : i < k) (hin : i < nm) (hv : i < vs.length) :
    (vsC vs nm k)[i]? = some vs[i] := by
  simp [vsC, List.getElem?_map, hin, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]

theorem vsC_ptr {vs : List Value} (hvp : ∀ v ∈ vs, IsPtrV v) (nm k : Nat) : ∀ v ∈ vsC vs nm k, IsPtrV v := by
  intro v hv
  simp only [vsC, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, rfl⟩ := hv
  split
  · rw [List.getD_eq_getElem?_getD]
    cases h : vs[i]? with
    | none => trivial
    | some w => exact hvp w (List.mem_of_getElem? h)
  · trivial

/-! ## `Reserve` -/

/-- `Reserve`'s growth. -/
def growSS : List Stmt :=
  [ set (lv "_nm") (add (rv "_old") (rv "_old"))
  , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
  , .alloc "_nb" (Bheap.arrTy t.c) (some (.var "_nm"))
  , when (eq (rv "_nb") (.null (Bheap.arrTy t.c))) [.trap trapNoMem]
  , set (lv "_ob") (t.c.rpf "elems")
  , set (lv "_cnt") (t.c.rpf "n")
  , .forN "_i" (.var "_cnt") (set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i")))
  , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Bheap.arrTy t.c)]
  , set (t.c.pf "elems") (rv "_nb")
  , set (t.c.pf "max") (rv "_nm") ]

/-- `Reserve`'s statements. -/
def resSS : List Stmt :=
  [ set (lv "_old") (t.c.rpf "max"), when (lt (rv "_old") (add (t.c.rpf "n") (rv "n"))) t.growSS ]

theorem res_body : (Bheap.reserveDef t.c).body = Stmt.block t.resSS := rfl

/-- `Reserve`'s locals. -/
def resLs : List LocalDef :=
  [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", Bheap.arrL t.c "_ob", Bheap.arrL t.c "_nb"]

theorem Valid.eE_nN (hv : t.Valid) : t.eE ≠ t.nN := by
  intro e
  have h := (List.nodup_append.mp hv).2.1
  simp only [parFields, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  simp_all

theorem Valid.eE_mX (hv : t.Valid) : t.eE ≠ t.mX := by
  intro e
  have h := (List.nodup_append.mp hv).2.1
  simp only [parFields, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  simp_all

theorem Valid.nN_mX (hv : t.Valid) : t.nN ≠ t.mX := by
  intro e
  have h := (List.nodup_append.mp hv).2.1
  simp only [parFields, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  simp_all

/-- A row of the set is readable through its `idx`, so not in a block of pointers. -/
theorem rep_root {m : Mem} {b mx : Nat} {hs : List Path} (hc : t.Cons m b mx hs hs.length)
    {x : Path} (hx : x ∈ hs) : x.root ≠ .blk b := by
  obtain ⟨vs, hvs, -, hvp, -, hcs⟩ := hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact fld_not_ptrarr hvs hvp (f := t.ix) (by
    show (rdP m hs[i] t.ix).isSome; rw [(hcs i hi (by omega)).2]; rfl)

/-- **`Reserve(o, r)`**, `|rs| + r ≤ 2^29`: it traps when it must grow and
the allocator refuses the array; otherwise the memory holds the same set,
with room for one more row when `r > 0`; only the owner's fields and the
old block are written, and the block the owner points at is the old one or
fresh. -/
theorem reserve_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (r : Nat)
    (hrb : rs.length + r ≤ 2 ^ 29) (d : Nat) :
    (∃ k nb, callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb⟩ = false ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < rs.length + r) ∨
    ∃ m', callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ mx, rdP m' o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → rs.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → rs.length + r ≤ mx0.toNat → m' = m := by
  have hr0 := hr
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hlrs : hs.length = rs.length := hperm.length_eq
  have hmx0 : ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat = mx := fun mx0 h0 => by
    rw [hmX] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, toNat_ofNat (by omega)]
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Reserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := t.resLs) (body := t.resSS) rfl (by
      intro ld hld
      simp only [resLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 (UInt32.ofNat r)]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 (UInt32.ofNat r)] t.resLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [resLs]; bh_get hown
  have hnl : loc0.get? "n" = some (.u32 (UInt32.ofNat r)) := by rw [← hloc]; simp only [resLs]; bh_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [resLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> bh_get hown
  -- `_old = max`, and the test
  have hx1 := x_set_var (p := p) (c := cl p d) (hsome "_old" (by simp) |> Option.isSome_iff_exists.mp |>.choose_spec)
    (ev_pq hpar hmX)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have hsum : evalExpr (m.toStore loc1) (add (t.c.rpf "n") (rv "n")) = .ok (.u32 (UInt32.ofNat (hs.length + r))) := by
    refine ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hnN)
      (ev_var (by rw [h1 _ (by decide)]; exact hnl)) ?_
    rw [bin_add_u32]; congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, toNat_ofNat (by omega), toNat_ofNat (by omega), toNat_ofNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt := ev_lt_u32 (ev_var h1old) hsum (by omega) (by omega)
  by_cases hgrow : mx < hs.length + r
  rotate_left
  · -- room enough: nothing changes
    right
    obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr t.res_body (by
      simp only [resSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hgrow, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    exact ⟨_, hc, hr0, ⟨mx, hmX, (fun h => by omega), hmx30⟩, PWrites.refl _ _, hfresh, fun b' hb' => Or.inl ⟨b', hb', rfl⟩,
      fun _ _ _ => rfl⟩
  -- growth: `_nm = max(2 max, 4)`
  have hmx29 : mx < 2 ^ 29 := by omega
  let nm := max (2 * mx) 4
  have hnm30 : nm ≤ 2 ^ 30 := by omega
  obtain ⟨wnm, hwnm⟩ := Option.isSome_iff_exists.mp (hsome "_nm" (by simp))
  have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nm") (v := wnm)
    (e := add (rv "_old") (rv "_old")) (w := .u32 (UInt32.ofNat mx + UInt32.ofNat mx))
    (by rw [h1 _ (by decide)]; exact hwnm)
    (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl)
  generalize hl2 : loc1.set "_nm" (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)) = loc2 at hx2
  have h2nm : loc2.get? "_nm" = some (.u32 (UInt32.ofNat (2 * mx))) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_nm" (by simp)); rw [hw]
    simp only [Option.map_some, Option.some.injEq, Value.u32.injEq]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, toNat_ofNat (by omega), toNat_ofNat (by omega)]; omega
  have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  obtain ⟨loc3, hx3, h3nm, h3⟩ : ∃ loc3, execAt p (cl p d) (when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)])
      (m.toStore loc2) = .ok (m.toStore loc3, .normal) ∧ loc3.get? "_nm" = some (.u32 (UInt32.ofNat nm)) ∧
      ∀ y, y ≠ "_nm" → loc3.get? y = loc2.get? y := by
    have he := ev_lt_u32 (m := m) (ev_var h2nm) (rfl : evalExpr (m.toStore loc2) (u32l 4) = .ok (.u32 (UInt32.ofNat 4)))
      (by omega) (by decide)
    by_cases h4 : 2 * mx < 4
    · rw [show decide (2 * mx < 4) = true by simpa using h4] at he
      have hn4 : nm = 4 := by simp only [nm]; omega
      refine ⟨loc2.set "_nm" (.u32 (UInt32.ofNat 4)), (x_when_true (p := p) (c := cl p d) he).trans (x_set_var h2nm rfl),
        by rw [Env.get?_set_self, h2nm, hn4]; rfl, fun y hy => Env.get?_set_ne _ hy _⟩
    · rw [show decide (2 * mx < 4) = false by simpa using h4] at he
      have hn2 : nm = 2 * mx := by simp only [nm]; omega
      exact ⟨loc2, x_when_false (p := p) (c := cl p d) he, by rw [h2nm, hn2], fun _ _ => rfl⟩
  have h3l : ∀ y, y ≠ "_nm" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b => by rw [h3 y a, h2 y a, h1 y b]
  -- the allocation
  have hreq : allocReq p (m.toStore loc3) (Bheap.arrTy t.c) (some (.var "_nm")) =
      .ok (⟨.ptr (.strct t.c.elem), some nm⟩, Value.arrOf nm .null) := by
    have hle' : nm ≤ heapBound := by unfold heapBound; omega
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nm, toNat_ofNat (show nm < 2 ^ 32 by omega),
      Bheap.arrTy, hle', if_true, zeroOfTy, bind, Except.bind]
  have hnb3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nb").isSome by
    rw [h3l _ (by decide) (by decide)]; exact hsome "_nb" (by simp))).choose_spec
  cases hgr : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nm⟩
  · -- refused: the trap
    left
    have hx4 := x_alloc_none (p := p) (c := cl p d) hnb3 hreq hgr
    have h4nb : (loc3.set "_nb" .null).get? "_nb" = some .null := by rw [Env.get?_set_self, hnb3]; rfl
    obtain ⟨kt, hc⟩ := callAt_tp hlk hfr t.res_body (by
      simp only [resSS]
      refine tp_cons hx1 (tp_when hlt ?_)
      simp only [hgrow, decide_true, if_true, growSS, List.cons_append, List.nil_append]
      refine tp_cons hx2 (tp_cons hx3 (tp_cons hx4 (tp_when (β := true) ?_ ?_)))
      · exact ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl
      · simp only [if_true, List.cons_append, List.nil_append]
        exact tp_head (k := trapNoMem) rfl)
    exact ⟨kt, nm, hc, hgr, fun mx0 h0 => by rw [hmx0 mx0 h0, ← hlrs]; exact hgrow⟩
  -- granted
  right
  have hx4 := x_alloc_some (p := p) (c := cl p d) hnb3 hreq hgr
  change execAt p (cl p d) _ (m.toStore loc3) =
    .ok ((allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩).toStore
      (loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
  generalize hmA : allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩ = mA at hx4
  generalize hl4 : loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
  have h4nb : loc4.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnb3]; rfl
  have h4 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → y ≠ "_old" → loc4.get? y = loc0.get? y := fun y a b c =>
    by rw [← hl4, Env.get?_set_ne _ a, h3l y b c]
  have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs => by
    rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs)
  have hfA : mA.Fresh := by rw [← hmA]; exact allocM_fresh hfresh _ _
  have hnA : mA.next = m.next + 1 := by rw [← hmA]; rfl
  have hblkA : readMem mA ⟨.blk m.next, []⟩ = some (.arr (List.replicate nm .null)) := by
    rw [← hmA, readMem_alloc_root]; rfl
  have hoN : o.root ≠ .blk m.next := by
    have := Tpool.root_ne_next hfresh (P := fldPath o t.nN) (by
      rw [show readMem m (fldPath o t.nN) = rdP m o t.nN from rfl, hnN]; rfl)
    simpa [fldPath] using this
  have rdA : ∀ f, (rdP m o f).isSome → rdP mA o f = rdP m o f := fun f h => hkeepA _ h
  obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
    rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
  -- the old array: entries and block
  obtain ⟨vs, hold⟩ : ∃ vs : List Value, hs.length ≤ vs.length ∧ (∀ v ∈ vs, IsPtrV v) ∧
      (∀ i (h : i < hs.length), vs[i]? = some (.ptr hs[i])) ∧
      ((mx = 0 ∧ vE = .null ∧ hs = []) ∨ (0 < mx ∧ ∃ b, vE = .ptr ⟨.blk b, []⟩ ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧
        o.root ≠ .blk b ∧ (∀ x ∈ hs, x.root ≠ .blk b) ∧ t.Cons m b mx hs hs.length)) := by
    rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hb, hc, hob⟩
    · have : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨[], Nat.le_refl _, (fun _ h => by cases h), (fun i h => by simp at h),
        Or.inl ⟨h0, by rw [h1] at hvE; exact (Option.some.inj hvE).symm, rfl⟩⟩
    · obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := id hc
      exact ⟨vs, by omega, hvp, fun i h => (hcs i h (by omega)).1,
        Or.inr ⟨hpos, b, by rw [hb] at hvE; exact (Option.some.inj hvE).symm, hvs, hob, fun x hx => t.rep_root hc hx, hc⟩⟩
  obtain ⟨hvl, hvp, hvget, hold⟩ := hold
  -- the copy loop and the rest
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => t.Rep m' o rs ∧
      (∃ mx, rdP m' o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → rs.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      ∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')
    hlk hfr t.res_body (by
    simp only [resSS]
    refine ex_cons hx1 (ex_when hlt ?_)
    simp only [hgrow, decide_true, if_true, growSS, List.cons_append, List.nil_append]
    refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
    refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
      (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hpar) (by rw [rdA _ (by rw [hvE]; rfl)]; exact hvE)) ?_
    generalize hl5 : loc4.set "_ob" vE = loc5
    have h5ob : loc5.get? "_ob" = some vE := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
    have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    refine s_var (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_cnt" (by simp))
      (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar)
        (by rw [rdA _ (by rw [hnN]; rfl)]; exact hnN)) ?_
    generalize hl6 : loc5.set "_cnt" (.u32 (UInt32.ofNat hs.length)) = loc6
    have h6cnt : loc6.get? "_cnt" = some (.u32 (UInt32.ofNat hs.length)) := by
      rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_cnt" (by simp)); rw [hw]; rfl
    have h6 : ∀ y, y ≠ "_cnt" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
    have h6nb : loc6.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nb
    have h6ob : loc6.get? "_ob" = some vE := by rw [h6 _ (by decide)]; exact h5ob
    -- the copy: block `m.next` holds `vsC vs nm k`; nothing else changes
    let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc, σ = M.toStore loc ∧
      readMem M ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm k)) ∧
      (∀ P, P.root ≠ .blk m.next → readMem M P = readMem mA P) ∧ M.next = mA.next ∧ M.Fresh ∧
      (∀ y, y ≠ "_i" → loc.get? y = loc6.get? y) ∧ (loc.get? "_i").isSome
    refine ex_forN_inv (ss := [set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i"))]) (n := hs.length)
      (by rw [evalIndex_var h6cnt, toNat_ofNat (by omega)]) I ?_
      ⟨mA, loc6, rfl, by rw [hblkA, vsC_zero], fun _ _ => rfl, rfl, hfA, fun _ _ => rfl,
        by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_i" (by simp)⟩ ?_
    · rintro k σ hk ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hloc', hli⟩
      rw [toStore_setLocal]
      rcases hold with ⟨-, -, rfl⟩ | ⟨-, b, rfl, hbm, -, -, -⟩
      · simp at hk
      have hbne : b ≠ m.next := by
        have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
      have hbM : M.hp.get? b = some (.arr vs) := by
        rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
      have hkv : k < vs.length := by omega
      have hli' : (loc.set "_i" (.u32 (UInt32.ofNat k))).get? "_i" = some (.u32 (UInt32.ofNat k)) := by
        rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [hw]; rfl
      have hkN : (UInt32.ofNat k).toNat = k := toNat_ofNat (by omega)
      have hx := x_set_idx (p := p) (c := cl p d) (m := M) (loc := loc.set "_i" (.u32 (UInt32.ofNat k))) (t := "_nb") (i := "_i")
        (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6nb) hli'
        (by rw [← ThashC.readMem_root]; exact hMb) (by rw [hkN, vsC_length]; omega)
        (ev_idx (t := "_ob") (i := "_i") (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6ob) hli' hbM
          (by rw [hkN]; exact List.getElem?_eq_getElem hkv))
      rw [hkN] at hx
      refine ex_cons hx (ex_nil ⟨rfl, _, _, rfl, ?_, fun P hP => ?_, by rw [wrA_next, hMn], ?_,
        fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy, by rw [hli']; rfl⟩)
      · rw [readMem_wrA_self hMb, vsC_succ hkv (by omega)]
      · rw [ThashC.readMem_wrA_ne hP]; exact hMk P hP
      · exact ThashC.wrA_fresh hMf (by rw [← ThashC.readMem_root, hMb]; rfl) _ _ _
    · rintro σ' ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hloc', hli⟩
      rw [toStore_setLocal]
      have gl : ∀ y, y ≠ "_i" → (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? y = loc6.get? y :=
        fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy
      have glpar : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "parent" = some (.ptr o) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar
      have glold : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide), h3 _ (by decide),
          h2 _ (by decide)]; exact h1old
      have glnm : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nm
      have glnb : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
        rw [gl _ (by decide)]; exact h6nb
      have hlt0 := ev_lt_u32 (m := M) (a := u32l 0) (b := rv "_old") (i := 0) rfl (ev_var glold) (by decide) (by omega)
      -- the owner's fields and the rows, as in `m`
      have hMo : ∀ f, (rdP m o f).isSome → rdP M o f = rdP m o f := fun f h => by
        rw [show rdP M o f = readMem M (fldPath o f) from rfl, hMk _ (by simpa [fldPath] using hoN)]; exact rdA f h
      -- after the free (if any): the old block gone, the rest as in `M`
      have hfin : ∀ MF, (∀ P, (readMem m P).isSome → P.root ≠ .blk m.next →
            (∀ b, vE = .ptr ⟨.blk b, []⟩ → P.root ≠ .blk b) → readMem MF P = readMem M P) →
          readMem MF ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm hs.length)) →
          MF.next = M.next → MF.Fresh → PWrites (t.opW m o (· ∈ rs)) m MF →
          Ex p (cl p d) [set (t.c.pf "elems") (rv "_nb"), set (t.c.pf "max") (rv "_nm")]
            (MF.toStore (loc.set "_i" (.u32 (UInt32.ofNat hs.length))))
            (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o rs ∧
              (∃ mx, rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → rs.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
              PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧ σ.toMem.Fresh ∧
              ∀ b', rdP σ.toMem o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')) := by
          intro MF hMF hMFb hMFn hMFf hpwF
          have hroots : ∀ x ∈ hs, x.root ≠ .blk m.next ∧ ∀ b, vE = .ptr ⟨.blk b, []⟩ → x.root ≠ .blk b := by
            intro x hx
            refine ⟨?_, fun b hb => ?_⟩
            · have := Tpool.root_ne_next hfresh (P := fldPath x t.inl) (by
                rw [show readMem m (fldPath x t.inl) = rdP m x t.inl from rfl, hfl x hx]; rfl)
              simpa [fldPath] using this
            · rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, -, hrb, -⟩
              · rw [h] at hb; cases hb
              · rw [h] at hb; cases hb; exact hrb x hx
          have hob : ∀ b, vE = .ptr ⟨.blk b, []⟩ → o.root ≠ .blk b := by
            intro b hb
            rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, hob', -⟩
            · rw [h] at hb; cases hb
            · rw [h] at hb; cases hb; exact hob'
          have hFo : ∀ f, (rdP m o f).isSome → rdP MF o f = rdP m o f := fun f h => by
            rw [show rdP MF o f = readMem MF (fldPath o f) from rfl,
              hMF _ h (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hob b hb)]
            exact hMo f h
          have hFr : ∀ x ∈ hs, ∀ f, (rdP m x f).isSome → rdP MF x f = rdP m x f := fun x hx f h => by
            rw [show rdP MF x f = readMem MF (fldPath x f) from rfl,
              hMF _ h (by simpa [fldPath] using (hroots x hx).1) (fun b hb => by simpa [fldPath] using (hroots x hx).2 b hb),
              show readMem M (fldPath x f) = rdP M x f from rfl, show rdP M x f = readMem M (fldPath x f) from rfl,
              hMk _ (by simpa [fldPath] using (hroots x hx).1)]
            exact hkeepA _ h
          refine ex_cons (x_set_pq (w0 := vE) glpar (by rw [hFo _ (by rw [hvE]; rfl)]; exact hvE) (ev_var glnb)) ?_
          refine ex_cons (x_set_pq (w0 := .u32 (UInt32.ofNat mx)) glpar
            (by rw [rdP_wrP_fld _ _ (hv.eE_mX).symm, hFo _ (by rw [hmX]; rfl)]; exact hmX)
            (ev_var glnm)) ?_
          generalize hM' : wrP (wrP MF o t.eE (.ptr ⟨.blk m.next, []⟩)) o t.mX (.u32 (UInt32.ofNat nm)) = M'
          have hM'o : ∀ f, f ≠ t.eE → f ≠ t.mX → rdP M' o f = rdP MF o f := fun f a b => by
            rw [← hM', rdP_wrP_fld _ _ b, rdP_wrP_fld _ _ a]
          have hM'x : ∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP M' x f = rdP MF x f := fun x hx f hf => by
            have hs' : Sep o x := hsep o x (Or.inl rfl) (Or.inr (hperm.mem_iff.mp hx))
            rw [← hM', rdP_wrP_other hs' (Or.inr (Valid.row_par t hv hf (by simp [parFields]))),
              rdP_wrP_other hs' (Or.inr (Valid.row_par t hv hf (by simp [parFields])))]
          have hM'b : readMem M' ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm hs.length)) := by
            rw [← hM', readMem_blk_wrP hoN, readMem_blk_wrP hoN]; exact hMFb
          have hE' : rdP M' o t.eE = some (.ptr ⟨.blk m.next, []⟩) := by
            rw [← hM', rdP_wrP_fld _ _ hv.eE_mX]; exact rdP_wrP_self (by rw [hFo _ (by rw [hvE]; rfl), hvE]; rfl) _
          have hX' : rdP M' o t.mX = some (.u32 (UInt32.ofNat nm)) := by
            rw [← hM']; exact rdP_wrP_self (by rw [rdP_wrP_fld _ _ hv.eE_mX.symm, hFo _ (by rw [hmX]; rfl), hmX]; rfl) _
          have hkeyX : ∀ x ∈ hs, t.keyN M' x = t.keyN m x := fun x hx => by
            unfold keyN; rw [hM'x x hx t.key (by simp [rowFields]), hFr x hx t.key (by have := hkey x hx; unfold keyN at this; cases h : rdP m x t.key <;> simp_all [decKey])]
          refine ex_nil ⟨rfl, ?_⟩
          simp only [Mem.toStore_toMem]
          refine ⟨⟨hs, nm, ?_, hX', Or.inr ⟨by omega, m.next, hE', ⟨vsC vs nm hs.length, hM'b, vsC_length _ _ _,
              vsC_ptr hvp _ _, by omega, fun i hi _ => ⟨(vsC_get hi (by omega) (by omega)).trans ((List.getElem?_eq_getElem (by omega)).symm.trans (hvget i hi)), ?_⟩⟩, hoN⟩,
            by omega, hnm30, hperm, hnd, fun x hx => ?_, fun x hx => by rw [hkeyX x hx]; exact hkey x hx,
            BheapModel.heap_congr _ hheap (fun x hx => by unfold kf; rw [hkeyX x hx]), hsep, hlen⟩,
            ⟨nm, hX', (fun _ => by omega), hnm30⟩, ?_, ?_, fun b' hb' => Or.inr ?_⟩
          · rw [hM'o _ hv.eE_nN.symm hv.nN_mX, hFo _ (by rw [hnN]; rfl)]; exact hnN
          · rw [hM'x _ (List.getElem_mem hi) _ (by simp [rowFields]), hFr _ (List.getElem_mem hi) _ (by
              rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
              · subst h; simp at hi
              · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; rw [(hcs' i hi (by omega)).2]; rfl)]
            rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
            · subst h; simp at hi
            · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; exact (hcs' i hi (by omega)).2
          · rw [hM'x x hx _ (by simp [rowFields]), hFr x hx _ (by rw [hfl x hx]; rfl)]; exact hfl x hx
          · rw [← hM']
            exact (hpwF.wrP (Or.inl ⟨t.eE, by simp [parFields], rfl⟩) _).wrP (Or.inl ⟨t.mX, by simp [parFields], rfl⟩) _
          · rw [← hM']; exact ThashC.wrP_fresh (ThashC.wrP_fresh hMFf _ _ _) _ _ _
          · rw [hE'] at hb'; cases hb'; exact Nat.le_refl _
      -- PWrites for `M`: the copy writes only the fresh block
      have hpwM : PWrites (t.opW m o (· ∈ rs)) m M := by
        refine ⟨by rw [hMn, hnA]; omega, fun P _ hs => ?_⟩
        rw [hMk _ (Tpool.root_ne_next hfresh hs)]; exact hkeepA P hs
      rcases hold with ⟨h0, rfl, rfl⟩ | ⟨hpos, b, rfl, hbm, hob, hrb, -⟩
      · refine ex_when hlt0 ?_
        simp only [h0, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
        exact hfin M (fun _ _ _ _ => rfl) hMb rfl hMf hpwM
      · refine ex_when hlt0 ?_
        simp only [hpos, decide_true, if_true, List.cons_append, List.nil_append]
        have hbne : b ≠ m.next := by
          have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
        have hbM : M.hp.get? b = some (.arr vs) := by
          rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
        have glob : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
          rw [gl _ (by decide)]; exact h6ob
        refine ex_cons (x_free glob hbM) ?_
        refine hfin (freeM M b) (fun P _ _ hPb => readMem_free_ne (hPb b rfl))
          (by rw [readMem_free_ne (by simpa using Ne.symm hbne)]; exact hMb) rfl
          (free_fresh hMf b) (ThashC.PWrites.free hpwM (Or.inr (Or.inr ⟨b, hvE, rfl⟩))))
  exact ⟨m', hc, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2,
    fun mx0 h0 hle => absurd hgrow (by rw [← hmx0 mx0 h0, hlrs]; omega)⟩

/-- `AbsReserveMaybe`'s statements. -/
def absMSS : List Stmt :=
  [ set (lv "_old") (t.c.rpf "max")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nm") (add (rv "_old") (rv "_old"))
    , when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]
    , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
    , .alloc "_nb" (Bheap.arrTy t.c) (some (.var "_nm"))
    , when (eq (rv "_nb") (.null (Bheap.arrTy t.c))) [ret (bl false)]
    , set (lv "_ob") (t.c.rpf "elems")
    , set (lv "_cnt") (t.c.rpf "n")
    , .forN "_i" (.var "_cnt") (set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i")))
    , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Bheap.arrTy t.c)]
    , set (t.c.pf "elems") (rv "_nb")
    , set (t.c.pf "max") (rv "_nm") ]
  , ret (bl true) ]

theorem absReserveMaybe_body : (Bheap.absReserveMaybeDef t.c).body = Stmt.block t.absMSS := rfl

/-- Exact non-trapping `AbsReserveMaybe(o, n)` execution (`n ≤ 2^29`), tracking
exact `max (max (2 * old) n) 4`, `(al, ah, next)`, `Rep`, `PWrites`, `Fresh`, and backing block. -/
theorem absReserveMaybe_exact (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    let old := match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0
    let obOpt := match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let nm := max (max (2 * old) n.toNat) 4
    let req : AllocReq := ⟨.ptr (.strct t.c.elem), some nm⟩
    (n.toNat ≤ old →
      callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m, some (.bool true))) ∧
    (old < n.toNat →
      (m.al.grant m.ah req = false →
        callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
          .ok ({ m with ah := .refuse req :: m.ah }, some (.bool false))) ∧
      (m.al.grant m.ah req = true →
        ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
          t.Rep m' o rs ∧
          rdP m' o t.mX = some (.u32 (UInt32.ofNat nm)) ∧
          rdP m' o t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧ m'.ah = rsvGrowthAh req obOpt m.next m.ah ∧ m'.next = m.next + 1)) := by
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep, hlen⟩ := hr
  have hlrs : hs.length = rs.length := hperm.length_eq
  have hofmx : (UInt32.ofNat mx).toNat = mx := toNat_ofNat (by omega)
  have holdEq : (match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0) = mx := by
    simp [hmX, hofmx]
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "AbsReserveMaybe") (ps := [("n", .scalar .u32)])
    (r := some (.scalar .bool)) (ls := t.resLs) (body := t.absMSS) rfl (by
      intro ld hld
      simp only [resLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 n] t.resLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [resLs]; bh_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [resLs]; bh_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [resLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> bh_get hown
  -- `_old = max`
  have hx1 := x_set_var (p := p) (c := cl p d) (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec
    (ev_pq hpar hmX)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 n) := by rw [h1 _ (by decide)]; exact hnl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (mx < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofmx]
  dsimp only
  rw [holdEq]
  refine ⟨fun hle0 => ?_, fun hgrow => ?_⟩
  · have hng : ¬ mx < n.toNat := by omega
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .bool true) hlk hfr t.absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
    exact hc
  · have hmx29 : mx < 2 ^ 29 := by omega
    let nm1 := max (2 * mx) n.toNat
    let nm := max nm1 4
    have hnm30 : nm ≤ 2 ^ 30 := by omega
    have hofnm : (UInt32.ofNat nm).toNat = nm := toNat_ofNat (by omega)
    -- `_nm = _old + _old`
    obtain ⟨wnm, hwnm⟩ := Option.isSome_iff_exists.mp (hsome "_nm" (by simp))
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nm") (v := wnm)
      (e := add (rv "_old") (rv "_old")) (w := .u32 (UInt32.ofNat mx + UInt32.ofNat mx))
      (by rw [h1 _ (by decide)]; exact hwnm) (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl)
    generalize hl2 : loc1.set "_nm" (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)) = loc2 at hx2
    have h2nm : loc2.get? "_nm" = some (.u32 (UInt32.ofNat (2 * mx))) := by
      rw [← hl2, Env.get?_set_self, h1 _ (by decide), hwnm]
      simp only [Option.map_some, Option.some.injEq, Value.u32.injEq]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hofmx, toNat_ofNat (by omega)]; omega
    have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    -- `when (_nm < n) [_nm = n]`
    obtain ⟨loc2b, hx2b, h2bnm, h2b⟩ : ∃ loc2b,
        execAt p (cl p d) (when (lt (rv "_nm") (rv "n")) [set (lv "_nm") (rv "n")]) (m.toStore loc2) =
          .ok (m.toStore loc2b, .normal) ∧
        loc2b.get? "_nm" = some (.u32 (UInt32.ofNat nm1)) ∧
        ∀ y, y ≠ "_nm" → loc2b.get? y = loc2.get? y := by
      have he : evalExpr (m.toStore loc2) (lt (rv "_nm") (rv "n")) = .ok (.bool (decide (2 * mx < n.toNat))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_var h2nm) (ev_var (by rw [h2 _ (by decide)]; exact h1n)) rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show 2 * mx < 2 ^ 32 by omega)]
      by_cases hltN : 2 * mx < n.toNat
      · rw [show decide (2 * mx < n.toNat) = true by simpa using hltN] at he
        have heqN : nm1 = n.toNat := by simp only [nm1]; omega
        refine ⟨loc2.set "_nm" (.u32 n),
          (x_when_true he).trans (x_set_var h2nm (ev_var (by rw [h2 _ (by decide)]; exact h1n))),
          by rw [Env.get?_set_self, h2nm, heqN, UInt32.ofNat_toNat]; rfl,
          fun y hy => Env.get?_set_ne _ hy _⟩
      · rw [show decide (2 * mx < n.toNat) = false by simpa using hltN] at he
        have heqN : nm1 = 2 * mx := by simp only [nm1]; omega
        exact ⟨loc2, x_when_false he, by rw [h2nm, heqN], fun _ _ => rfl⟩
    -- `when (_nm < 4) [_nm = 4]`
    obtain ⟨loc3, hx3, h3nm, h3⟩ : ∃ loc3,
        execAt p (cl p d) (when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]) (m.toStore loc2b) =
          .ok (m.toStore loc3, .normal) ∧
        loc3.get? "_nm" = some (.u32 (UInt32.ofNat nm)) ∧
        ∀ y, y ≠ "_nm" → loc3.get? y = loc2b.get? y := by
      have he : evalExpr (m.toStore loc2b) (lt (rv "_nm") (u32l 4)) = .ok (.bool (decide (nm1 < 4))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_var h2bnm) rfl rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show nm1 < 2 ^ 32 by omega)]
      by_cases h4 : nm1 < 4
      · rw [show decide (nm1 < 4) = true by simpa using h4] at he
        have hn4 : nm = 4 := by simp only [nm]; omega
        refine ⟨loc2b.set "_nm" (.u32 (UInt32.ofNat 4)),
          (x_when_true he).trans (x_set_var h2bnm rfl),
          by rw [Env.get?_set_self, h2bnm, hn4]; rfl,
          fun y hy => Env.get?_set_ne _ hy _⟩
      · rw [show decide (nm1 < 4) = false by simpa using h4] at he
        have hn2 : nm = nm1 := by simp only [nm]; omega
        exact ⟨loc2b, x_when_false he, by rw [h2bnm, hn2], fun _ _ => rfl⟩
    have h3l : ∀ y, y ≠ "_nm" → y ≠ "_old" → loc3.get? y = loc0.get? y := fun y a b => by
      rw [h3 y a, h2b y a, h2 y a, h1 y b]
    have hreq : allocReq p (m.toStore loc3) (Bheap.arrTy t.c) (some (.var "_nm")) =
        .ok (⟨.ptr (.strct t.c.elem), some nm⟩, Value.arrOf nm .null) := by
      have hle' : nm ≤ heapBound := by unfold heapBound; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nm, hofnm,
        Bheap.arrTy, hle', if_true, zeroOfTy, bind, Except.bind]
    have hnb3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_nb").isSome by
      rw [h3l _ (by decide) (by decide)]; exact hsome "_nb" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- refused -> return `false`
      have hx4 := x_alloc_none (p := p) (c := cl p d) hnb3 hreq hgr
      have h4nb : (loc3.set "_nb" .null).get? "_nb" = some .null := by
        rw [Env.get?_set_self, hnb3]; rfl
      obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some
        (P := fun m' v => m' = { m with ah := .refuse ⟨.ptr (.strct t.c.elem), some nm⟩ :: m.ah } ∧ v = .bool false)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx2b (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
          (ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl) ?_))))
        simp only [if_true, List.cons_append]
        exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
      exact hc
    · -- granted -> copy, free old, update owner, return `true`
      have hx4 := x_alloc_some (p := p) (c := cl p d) hnb3 hreq hgr
      change execAt p (cl p d) _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩).toStore
          (loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf nm .null) ⟨.ptr (.strct t.c.elem), some nm⟩ = mA at hx4
      generalize hl4 : loc3.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4nb : loc4.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hnb3]; rfl
      have h4 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → y ≠ "_old" → loc4.get? y = loc0.get? y := fun y a b c' => by
        rw [← hl4, Env.get?_set_ne _ a, h3l y b c']
      have hkeepA : ∀ P, (readMem m P).isSome → readMem mA P = readMem m P := fun P hs' => by
        rw [← hmA]; exact readMem_alloc_ne (Tpool.root_ne_next hfresh hs')
      have hfA : mA.Fresh := by rw [← hmA]; exact allocM_fresh hfresh _ _
      have hnA : mA.next = m.next + 1 := by rw [← hmA]; rfl
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.ptr (.strct t.c.elem), some nm⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have hblkA : readMem mA ⟨.blk m.next, []⟩ = some (.arr (List.replicate nm .null)) := by
        rw [← hmA, readMem_alloc_root]; rfl
      have hoN : o.root ≠ .blk m.next := by
        have := Tpool.root_ne_next hfresh (P := fldPath o t.nN) (by
          rw [show readMem m (fldPath o t.nN) = rdP m o t.nN from rfl, hnN]; rfl)
        simpa [fldPath] using this
      have rdA : ∀ f, (rdP m o f).isSome → rdP mA o f = rdP m o f := fun f h => hkeepA _ h
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp (show (rdP m o t.eE).isSome by
        rcases hcase with ⟨-, h⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl)
      obtain ⟨vs, hold⟩ : ∃ vs : List Value, hs.length ≤ vs.length ∧ (∀ v ∈ vs, IsPtrV v) ∧
          (∀ i (h : i < hs.length), vs[i]? = some (.ptr hs[i])) ∧
          ((mx = 0 ∧ vE = .null ∧ hs = []) ∨
           (0 < mx ∧ ∃ b, vE = .ptr ⟨.blk b, []⟩ ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧
            o.root ≠ .blk b ∧ (∀ x ∈ hs, x.root ≠ .blk b) ∧ t.Cons m b mx hs hs.length)) := by
        rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hb, hc, hob⟩
        · have : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          exact ⟨[], Nat.le_refl _, (fun _ h => by cases h), (fun i h => by simp at h),
            Or.inl ⟨h0, by rw [h1] at hvE; exact (Option.some.inj hvE).symm, rfl⟩⟩
        · obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := id hc
          exact ⟨vs, by omega, hvp, fun i h => (hcs i h (by omega)).1,
            Or.inr ⟨hpos, b, by rw [hb] at hvE; exact (Option.some.inj hvE).symm, hvs, hob,
              fun x hx => t.rep_root hc hx, hc⟩⟩
      obtain ⟨hvl, hvp, hvget, hold⟩ := hold
      obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some
        (P := fun m' v => v = .bool true ∧
          t.Rep m' o rs ∧
          rdP m' o t.mX = some (.u32 (UInt32.ofNat nm)) ∧
          rdP m' o t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧
          m'.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
            (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
          m'.next = m.next + 1)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx2b (ex_cons hx3 (ex_cons hx4 ?_)))
        refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4nb) rfl rfl) ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hsome "_ob" (by simp))
          (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide)]; exact hpar)
            (by rw [rdA _ (by rw [hvE]; rfl)]; exact hvE)) ?_
        generalize hl5 : loc4.set "_ob" vE = loc5
        have h5ob : loc5.get? "_ob" = some vE := by
          rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ob" (by simp)); rw [hw]; rfl
        have h5 : ∀ y, y ≠ "_ob" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
        refine s_var (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_cnt" (by simp))
          (ev_pq (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar)
            (by rw [rdA _ (by rw [hnN]; rfl)]; exact hnN)) ?_
        generalize hl6 : loc5.set "_cnt" (.u32 (UInt32.ofNat hs.length)) = loc6
        have h6cnt : loc6.get? "_cnt" = some (.u32 (UInt32.ofNat hs.length)) := by
          rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_cnt" (by simp)); rw [hw]; rfl
        have h6 : ∀ y, y ≠ "_cnt" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
        have h6nb : loc6.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [h6 _ (by decide), h5 _ (by decide)]; exact h4nb
        have h6ob : loc6.get? "_ob" = some vE := by rw [h6 _ (by decide)]; exact h5ob
        let I : Nat → CSubset.Store → Prop := fun k σ => ∃ M loc, σ = M.toStore loc ∧
          readMem M ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm k)) ∧
          (∀ P, P.root ≠ .blk m.next → readMem M P = readMem mA P) ∧ M.next = mA.next ∧ M.Fresh ∧
          M.al = mA.al ∧ M.ah = mA.ah ∧
          (∀ y, y ≠ "_i" → loc.get? y = loc6.get? y) ∧ (loc.get? "_i").isSome
        refine ex_forN_inv (ss := [set (Bheap.at_ "_nb" "_i") (.rd (Bheap.at_ "_ob" "_i"))]) (n := hs.length)
          (by rw [evalIndex_var h6cnt, toNat_ofNat (by omega)]) I ?_
          ⟨mA, loc6, rfl, by rw [hblkA, vsC_zero], fun _ _ => rfl, rfl, hfA, rfl, rfl, fun _ _ => rfl,
            by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_i" (by simp)⟩ ?_
        · rintro k σ hk ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hMal, hMah, hloc', hli⟩
          rw [toStore_setLocal]
          rcases hold with ⟨-, -, rfl⟩ | ⟨-, b, rfl, hbm, -, -, -⟩
          · simp at hk
          have hbne : b ≠ m.next := by
            have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
          have hbM : M.hp.get? b = some (.arr vs) := by
            rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
          have hkv : k < vs.length := by omega
          have hli' : (loc.set "_i" (.u32 (UInt32.ofNat k))).get? "_i" = some (.u32 (UInt32.ofNat k)) := by
            rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [hw]; rfl
          have hkN : (UInt32.ofNat k).toNat = k := toNat_ofNat (by omega)
          have hx := x_set_idx (p := p) (c := cl p d) (m := M) (loc := loc.set "_i" (.u32 (UInt32.ofNat k))) (t := "_nb") (i := "_i")
            (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6nb) hli'
            (by rw [← ThashC.readMem_root]; exact hMb) (by rw [hkN, vsC_length]; omega)
            (ev_idx (t := "_ob") (i := "_i") (by rw [Env.get?_set_ne _ (by decide), hloc' _ (by decide)]; exact h6ob) hli' hbM
              (by rw [hkN]; exact List.getElem?_eq_getElem hkv))
          rw [hkN] at hx
          refine ex_cons hx (ex_nil ⟨rfl, _, _, rfl, ?_, fun P hP => ?_, by rw [wrA_next, hMn], ?_,
            hMal, hMah, fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy, by rw [hli']; rfl⟩)
          · rw [readMem_wrA_self hMb, vsC_succ hkv (by omega)]
          · rw [ThashC.readMem_wrA_ne hP]; exact hMk P hP
          · exact ThashC.wrA_fresh hMf (by rw [← ThashC.readMem_root, hMb]; rfl) _ _ _
        · rintro σ' ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hMal, hMah, hloc', -⟩
          rw [toStore_setLocal]
          have gl : ∀ y, y ≠ "_i" → (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? y = loc6.get? y :=
            fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy
          have glpar : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "parent" = some (.ptr o) := by
            rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar
          have glold : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
            rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide),
              h3 _ (by decide), h2b _ (by decide), h2 _ (by decide)]; exact h1old
          have glnm : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
            rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nm
          have glnb : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
            rw [gl _ (by decide)]; exact h6nb
          have hlt0 : evalExpr (M.toStore (loc.set "_i" (.u32 (UInt32.ofNat hs.length)))) (lt (u32l 0) (rv "_old")) =
              .ok (.bool (decide (0 < mx))) := by
            refine (ev_bin_ok (by decide) (by decide) rfl (ev_var glold) rfl).trans ?_
            simp [UInt32.lt_iff_toNat_lt, hofmx]
          have hMo : ∀ f, (rdP m o f).isSome → rdP M o f = rdP m o f := fun f h => by
            rw [show rdP M o f = readMem M (fldPath o f) from rfl, hMk _ (by simpa [fldPath] using hoN)]; exact rdA f h
          have hfin : ∀ MF, (∀ P, (readMem m P).isSome → P.root ≠ .blk m.next →
                (∀ b, vE = .ptr ⟨.blk b, []⟩ → P.root ≠ .blk b) → readMem MF P = readMem M P) →
              readMem MF ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm hs.length)) →
              MF.next = m.next + 1 → MF.Fresh → PWrites (t.opW m o (· ∈ rs)) m MF →
              MF.al = m.al →
              MF.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
                (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
              Ex p (cl p d) [set (t.c.pf "elems") (rv "_nb"), set (t.c.pf "max") (rv "_nm"), ret (bl true)]
                (MF.toStore (loc.set "_i" (.u32 (UInt32.ofNat hs.length))))
                (fun σ out => ∃ v, outV out = some v ∧ v = .bool true ∧
                  t.Rep σ.toMem o rs ∧
                  rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat nm)) ∧
                  rdP σ.toMem o t.eE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                  σ.toMem.Fresh ∧
                  (∀ b', rdP σ.toMem o t.eE = some (.ptr ⟨.blk b', []⟩) →
                    t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  σ.toMem.al = m.al ∧
                  σ.toMem.ah = rsvGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
                    (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                  σ.toMem.next = m.next + 1) := by
            intro MF hMF hMFb hMFn hMFf hpwF hMFal hMFah
            have hroots : ∀ x ∈ hs, x.root ≠ .blk m.next ∧ ∀ b, vE = .ptr ⟨.blk b, []⟩ → x.root ≠ .blk b := by
              intro x hx
              refine ⟨?_, fun b hb => ?_⟩
              · have := Tpool.root_ne_next hfresh (P := fldPath x t.inl) (by
                  rw [show readMem m (fldPath x t.inl) = rdP m x t.inl from rfl, hfl x hx]; rfl)
                simpa [fldPath] using this
              · rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, -, hrb, -⟩
                · rw [h] at hb; cases hb
                · rw [h] at hb; cases hb; exact hrb x hx
            have hob : ∀ b, vE = .ptr ⟨.blk b, []⟩ → o.root ≠ .blk b := by
              intro b hb
              rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, hob', -⟩
              · rw [h] at hb; cases hb
              · rw [h] at hb; cases hb; exact hob'
            have hFo : ∀ f, (rdP m o f).isSome → rdP MF o f = rdP m o f := fun f h => by
              rw [show rdP MF o f = readMem MF (fldPath o f) from rfl,
                hMF _ h (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hob b hb)]
              exact hMo f h
            have hFr : ∀ x ∈ hs, ∀ f, (rdP m x f).isSome → rdP MF x f = rdP m x f := fun x hx f h => by
              rw [show rdP MF x f = readMem MF (fldPath x f) from rfl,
                hMF _ h (by simpa [fldPath] using (hroots x hx).1) (fun b hb => by simpa [fldPath] using (hroots x hx).2 b hb),
                show readMem M (fldPath x f) = rdP M x f from rfl, show rdP M x f = readMem M (fldPath x f) from rfl,
                hMk _ (by simpa [fldPath] using (hroots x hx).1)]
              exact hkeepA _ h
            refine ex_cons (x_set_pq (w0 := vE) glpar (by rw [hFo _ (by rw [hvE]; rfl)]; exact hvE) (ev_var glnb)) ?_
            refine ex_cons (x_set_pq (w0 := .u32 (UInt32.ofNat mx)) glpar
              (by rw [rdP_wrP_fld _ _ (hv.eE_mX).symm, hFo _ (by rw [hmX]; rfl)]; exact hmX)
              (ev_var glnm)) ?_
            let M' : Mem := wrP (wrP MF o t.eE (.ptr ⟨.blk m.next, []⟩)) o t.mX (.u32 (UInt32.ofNat nm))
            have hM'o : ∀ f, f ≠ t.eE → f ≠ t.mX → rdP M' o f = rdP MF o f := fun f a b => by
              dsimp only [M']; rw [rdP_wrP_fld _ _ b, rdP_wrP_fld _ _ a]
            have hM'x : ∀ x ∈ hs, ∀ f ∈ t.rowFields, rdP M' x f = rdP MF x f := fun x hx f hf => by
              have hs' : Sep o x := hsep o x (Or.inl rfl) (Or.inr (hperm.mem_iff.mp hx))
              dsimp only [M']
              rw [rdP_wrP_other hs' (Or.inr (Valid.row_par t hv hf (by simp [parFields]))),
                rdP_wrP_other hs' (Or.inr (Valid.row_par t hv hf (by simp [parFields])))]
            have hM'b : readMem M' ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm hs.length)) := by
              dsimp only [M']; rw [readMem_blk_wrP hoN, readMem_blk_wrP hoN]; exact hMFb
            have hE' : rdP M' o t.eE = some (.ptr ⟨.blk m.next, []⟩) := by
              dsimp only [M']; rw [rdP_wrP_fld _ _ hv.eE_mX]; exact rdP_wrP_self (by rw [hFo _ (by rw [hvE]; rfl), hvE]; rfl) _
            have hX' : rdP M' o t.mX = some (.u32 (UInt32.ofNat nm)) := by
              dsimp only [M']; exact rdP_wrP_self (by rw [rdP_wrP_fld _ _ hv.eE_mX.symm, hFo _ (by rw [hmX]; rfl), hmX]; rfl) _
            have hkeyX : ∀ x ∈ hs, t.keyN M' x = t.keyN m x := fun x hx => by
              unfold keyN
              rw [hM'x x hx t.key (by simp [rowFields]),
                hFr x hx t.key (by have := hkey x hx; unfold keyN at this; cases h : rdP m x t.key <;> simp_all [decKey])]
            have hM'al : M'.al = m.al := by
              dsimp only [M']; rw [wrP_al_eq, wrP_al_eq]; exact hMFal
            have hM'ah : M'.ah =
                rsvGrowthAh ⟨.ptr (.strct t.c.elem), some nm⟩
                  (match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
              dsimp only [M']; rw [wrP_ah_eq, wrP_ah_eq]; exact hMFah
            have hM'nx : M'.next = m.next + 1 := by
              dsimp only [M']; rw [wrP_next, wrP_next]; exact hMFn
            have hRep' : t.Rep M' o rs := by
              refine ⟨hs, nm, ?_, hX', Or.inr ⟨by omega, m.next, hE',
                ⟨vsC vs nm hs.length, hM'b, vsC_length _ _ _,
                  vsC_ptr hvp _ _, by omega, fun i hi _ =>
                    ⟨(vsC_get hi (by omega) (by omega)).trans
                      ((List.getElem?_eq_getElem (by omega)).symm.trans (hvget i hi)), ?_⟩⟩, hoN⟩,
                by omega, hnm30, hperm, hnd, fun x hx => ?_, fun x hx => by rw [hkeyX x hx]; exact hkey x hx,
                BheapModel.heap_congr _ hheap (fun x hx => by unfold kf; rw [hkeyX x hx]), hsep, hlen⟩
              · rw [hM'o _ hv.eE_nN.symm hv.nN_mX, hFo _ (by rw [hnN]; rfl)]; exact hnN
              · rw [hM'x _ (List.getElem_mem hi) t.ix (by simp [rowFields]),
                  hFr _ (List.getElem_mem hi) t.ix (by
                    rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
                    · subst h; simp at hi
                    · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; rw [(hcs' i hi (by omega)).2]; rfl)]
                rcases hold with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, hc⟩
                · subst h; simp at hi
                · obtain ⟨_, _, _, _, _, hcs'⟩ := hc; exact (hcs' i hi (by omega)).2
              · rw [hM'x x hx t.inl (by simp [rowFields]), hFr x hx t.inl (by rw [hfl x hx]; rfl)]; exact hfl x hx
            refine ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hRep', hX', hE', ?_, ?_, fun b' hb' => Or.inr ?_, hM'al, hM'ah, hM'nx⟩
            · exact (hpwF.wrP (Or.inl ⟨t.eE, by simp [parFields], rfl⟩) _).wrP
                (Or.inl ⟨t.mX, by simp [parFields], rfl⟩) _
            · exact ThashC.wrP_fresh (ThashC.wrP_fresh hMFf _ _ _) _ _ _
            · simp only [Store.toMem, Mem.toStore] at hb'
              rw [hE'] at hb'; cases hb'; exact Nat.le_refl _
          have hpwM : PWrites (t.opW m o (· ∈ rs)) m M := by
            refine ⟨by rw [hMn, hnA]; omega, fun P _ hs' => ?_⟩
            rw [hMk _ (Tpool.root_ne_next hfresh hs')]; exact hkeepA P hs'
          rcases hold with ⟨rfl, rfl, rfl⟩ | ⟨hpos, b, rfl, hbm, hob, hrb, -⟩
          · refine ex_when hlt0 ?_
            simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
            refine hfin M (fun _ _ _ _ => rfl) hMb (hMn.trans hnA) hMf hpwM (hMal.trans hmA_al) ?_
            rw [hMah, hmA_ah, hvE]; rfl
          · refine ex_when hlt0 ?_
            simp only [hpos, decide_true, if_true, List.cons_append]
            have hbne : b ≠ m.next := by
              have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
            have hbM : M.hp.get? b = some (.arr vs) := by
              rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
            have glob : (loc.set "_i" (.u32 (UInt32.ofNat hs.length))).get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
              rw [gl _ (by decide)]; exact h6ob
            refine ex_cons (x_free glob hbM) ?_
            refine hfin (freeM M b) (fun P _ _ hPb => readMem_free_ne (hPb b rfl))
              (by rw [readMem_free_ne (by simpa using Ne.symm hbne)]; exact hMb)
              (hMn.trans hnA) (free_fresh hMf b) (ThashC.PWrites.free hpwM (Or.inr (Or.inr ⟨b, hvE, rfl⟩)))
              (hMal.trans hmA_al) ?_
            simp only [freeM, hMah, hmA_ah, hvE, rsvGrowthAh])
      exact ⟨m', hc, hP⟩

/-- **`AbsReserveMaybe(o, n)`**, `n ≤ 2^29`: non-trapping absolute reserve for
`n` total heap entries. When `max < n` and the allocator refuses the pointer
array, it returns `false` with the heap and memory unchanged (and the refusal
recorded in `ah`). Otherwise it returns `true`, the memory holds the same set
with at least `n` entries allocated (and never fewer than before), unchanged
when there were already enough entries, and only the owner's fields and the old
block are written. -/
theorem absReserveMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ nm, callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
        .ok ({ m with ah := .refuse ⟨.ptr (.strct t.c.elem), some nm⟩ :: m.ah }, some (.bool false)) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nm⟩ = false ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o rs ∧
      (∃ mx, rdP m' o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ n.toNat ≤ mx ∧ mx ≤ 2 ^ 30 ∧
        ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat ≤ mx) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → n.toNat ≤ mx0.toNat → m' = m := by
  have hr0 := hr
  obtain ⟨_, mx, _, hmX, _, _, hmx30, -⟩ := hr
  have hofmx : (UInt32.ofNat mx).toNat = mx := toNat_ofNat (by omega)
  have hmx0 : ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat = mx := fun mx0 h0 => by
    rw [hmX] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, hofmx]
  have hex := t.absReserveMaybe_exact hv hlk hown hr0 hfresh n hn d
  dsimp only at hex
  rw [show (match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0) = mx by simp [hmX, hofmx]] at hex
  by_cases hle : n.toNat ≤ mx
  · right
    refine ⟨m, hex.1 hle, hr0, ⟨mx, hmX, hle, hmx30, fun mx0 h0 => by rw [hmx0 mx0 h0]; exact Nat.le_refl _⟩,
      PWrites.refl _ _, hfresh, fun b' hb' => Or.inl ⟨b', hb', rfl⟩, fun _ _ _ => rfl⟩
  · have hgrow : mx < n.toNat := by omega
    let nm := max (max (2 * mx) n.toNat) 4
    cases hgr : m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nm⟩ with
    | false =>
      left
      exact ⟨nm, (hex.2 hgrow).1 hgr, hgr, fun mx0 h0 => by rw [hmx0 mx0 h0]; exact hgrow⟩
    | true =>
      right
      obtain ⟨m', hc, hrep', hmX', _, hpw', hfr', hblk', -⟩ := (hex.2 hgrow).2 hgr
      exact ⟨m', hc, hrep', ⟨nm, hmX', by omega, by omega,
        fun mx0 h0 => by rw [hmx0 mx0 h0]; omega⟩, hpw', hfr', hblk',
        fun mx0 h0 hle0 => absurd hgrow (by rw [← hmx0 mx0 h0]; omega)⟩

/-- **`Release(o)`** on an empty binary heap (`rs = []`): frees the backing
pointer array if allocated (`max > 0`) and resets `elems = NULL`, `max = 0`
(leaving `n = 0`, identical to start). A no-op when unallocated. Preserves
`m.al`, `m.next`, and `m.Fresh`; records `.free ob` on `m.ah` iff allocated. -/
theorem release_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Bheap.releaseDef t.c))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o []) (hfresh : m.Fresh) (d : Nat) :
    let obOpt := match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o) = .ok (m', none) ∧
      t.Rep m' o [] ∧
      rdP m' o t.eE = some .null ∧ rdP m' o t.mX = some (.u32 (UInt32.ofNat 0)) ∧
      rdP m' o t.nN = some (.u32 (UInt32.ofNat 0)) ∧
      PWrites (t.opW m o (· ∈ [])) m m' ∧ m'.Fresh ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = obOpt.elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨hs, mx, hnN, hmX, hcase, -, hmx30, hperm, -, -, -, -, hsep, hlen⟩ := id hr
  have hsnil : hs = [] := List.Perm.eq_nil hperm
  subst hsnil
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  let relLs : List LocalDef := [u32L "_old", Bheap.arrL t.c "_ob"]
  let relSS : List Stmt :=
    [ set (lv "_old") (t.c.rpf "max")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_ob") (t.c.rpf "elems")
      , .free "_ob" (Bheap.arrTy t.c)
      , set (t.c.pf "elems") (.null (Bheap.arrTy t.c))
      , set (t.c.pf "max") (u32l 0) ] ]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Release") (ps := []) (r := none)
    (ls := relLs) (body := relSS) rfl (by
      intro ld hld
      simp only [relLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] relLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [relLs, Bheap.arrL]; bh_get hown
  have hold0 : (loc0.get? "_old").isSome := by
    rw [← hloc]; simp only [relLs, Bheap.arrL]; bh_get hown
  have hob0 : (loc0.get? "_ob").isSome := by
    rw [← hloc]; simp only [relLs, Bheap.arrL]; bh_get hown
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hold0
  have hx1 := x_set_var (p := p) (c := cl p d) (m := m) hw0 (ev_pq hpar hmX)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1par : loc1.get? "parent" = some (.ptr o) := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hl1, Env.get?_set_self, hw0]; rfl
  have h1ob : (loc1.get? "_ob").isSome := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hob0
  rcases hcase with ⟨rfl, heEnull⟩ | ⟨hpos, b, heEb, hcons, hob⟩
  · -- unallocated (`mx = 0`): no-op
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool false) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    subst hm'
    exact ⟨m', hc, hr, heEnull, hmX, hnN, PWrites.refl _ _, hfresh, rfl, rfl, by simp [heEnull]⟩
  · -- allocated (`mx > 0`): free `b`, set `elems = NULL`, `max = 0`
    have hofMx : (UInt32.ofNat mx).toNat = mx := toNat_ofNat (by omega)
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofMx, hpos]
    obtain ⟨wob, hwob⟩ := Option.isSome_iff_exists.mp h1ob
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hwob (ev_pq h1par heEb)
    generalize hl2 : loc1.set "_ob" (.ptr ⟨.blk b, []⟩) = loc2 at hx2
    have h2par : loc2.get? "parent" = some (.ptr o) := by
      rw [← hl2, Env.get?_set_ne _ (by decide)]; exact h1par
    have h2ob : loc2.get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl2, Env.get?_set_self, hwob]; rfl
    obtain ⟨vs, hvs, -⟩ := hcons
    have hbget : m.hp.get? b = some (.arr vs) := by
      rw [← ThashC.readMem_root]; exact hvs
    have hfree : execAt p (cl p d) (.free "_ob" (Bheap.arrTy t.c)) (m.toStore loc2) =
        .ok ((freeM m b).toStore loc2, .normal) := x_free h2ob hbget
    have hkF : ∀ f, rdP (freeM m b) o f = rdP m o f := fun f =>
      readMem_free_ne (by simpa [fldPath] using hob)
    let m1 := freeM m b
    let m2 := wrP m1 o t.eE .null
    let m3 := wrP m2 o t.mX (.u32 (UInt32.ofNat 0))
    have heE1 : rdP m1 o t.eE = some (.ptr ⟨.blk b, []⟩) := by rw [hkF]; exact heEb
    have hmX1 : rdP m1 o t.mX = some (.u32 (UInt32.ofNat mx)) := by rw [hkF]; exact hmX
    have hnN1 : rdP m1 o t.nN = some (.u32 (UInt32.ofNat 0)) := by rw [hkF]; exact hnN
    have hmX2 : rdP m2 o t.mX = some (.u32 (UInt32.ofNat mx)) := by
      rw [rdP_wrP_fld _ _ hv.eE_mX.symm]; exact hmX1
    have heE3 : rdP m3 o t.eE = some .null := by
      rw [rdP_wrP_fld _ _ hv.eE_mX]; exact rdP_wrP_self (by rw [heE1]; rfl) _
    have hmX3 : rdP m3 o t.mX = some (.u32 (UInt32.ofNat 0)) :=
      rdP_wrP_self (by rw [hmX2]; rfl) _
    have hnN3 : rdP m3 o t.nN = some (.u32 (UInt32.ofNat 0)) := by
      rw [rdP_wrP_fld _ _ hv.nN_mX, rdP_wrP_fld _ _ hv.eE_nN.symm]; exact hnN1
    have hRep3 : t.Rep m3 o [] :=
      ⟨[], 0, hnN3, hmX3, Or.inl ⟨rfl, heE3⟩, Nat.le_refl 0, by omega, List.Perm.refl [],
        List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ _ => by simp [BheapModel.Ord2]), hsep, hlen⟩
    have hpw1 : PWrites (t.opW m o (· ∈ [])) m m1 :=
      ThashC.PWrites.free (PWrites.refl _ _) (Or.inr (Or.inr ⟨b, heEb, rfl⟩))
    have hpw2 : PWrites (t.opW m o (· ∈ [])) m m2 :=
      hpw1.wrP (Or.inl ⟨t.eE, by simp [parFields], rfl⟩) _
    have hpw3 : PWrites (t.opW m o (· ∈ [])) m m3 :=
      hpw2.wrP (Or.inl ⟨t.mX, by simp [parFields], rfl⟩) _
    have hfr3 : m3.Fresh := ThashC.wrP_fresh (ThashC.wrP_fresh (free_fresh hfresh b) _ _ _) _ _ _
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
      refine ex_cons hx2 (ex_cons hfree (ex_cons (x_set_pq h2par heE1 rfl)
        (ex_cons (x_set_pq h2par hmX2 rfl) (ex_nil ⟨rfl, rfl⟩)))))
    rw [hm'] at hc
    exact ⟨m3, hc, hRep3, heE3, hmX3, hnN3, hpw3, hfr3, hal3, hnx3, by simp [heEb, hah3]⟩

end Bh

end Amcc.Gen.BheapC
