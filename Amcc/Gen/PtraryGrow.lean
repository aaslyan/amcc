import Amcc.Gen.PtraryC

/-!
# `Ptrary`: `Reserve` (card `ptrary`)

`reserve_spec`: `Reserve(o, r)` grows the array when `n + r` passes `max`,
to `max(2·max, 4)` (`amc`'s rule: one doubling), by allocate, copy, free.
A refused allocation traps (`amc`: `FatalErrorExit`). Otherwise the rows are
unchanged, there is room for one more when `r > 0`, and only the owner's
fields and the old block are written; a new block is fresh. The proof is
`Bheap`'s (`BheapC.Bh.reserve_spec`), whose code this is, on `Pa.Rep`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj vsC vsC_length vsC_zero vsC_succ vsC_get vsC_ptr readMem_blk_wrP readMem_wrA_self rdP_wrP_other)
open Amcc.Gen.BheapC (ev_lt_u32)
open Amcc.Gen.ThashC (freeM allocM readMem_alloc_ne readMem_alloc_root readMem_free_ne allocM_fresh free_fresh)

namespace Pa

variable (t : Pa)

/-- `Reserve`'s growth. -/
def growSS : List Stmt :=
  [ set (lv "_nm") (add (rv "_old") (rv "_old"))
  , when (lt (rv "_nm") (u32l 4)) [set (lv "_nm") (u32l 4)]
  , .alloc "_nb" (Ptrary.arrTy t.c) (some (.var "_nm"))
  , when (eq (rv "_nb") (.null (Ptrary.arrTy t.c))) [.trap trapNoMem]
  , set (lv "_ob") (t.c.rpf "elems")
  , set (lv "_cnt") (t.c.rpf "n")
  , .forN "_i" (.var "_cnt") (set (Ptrary.at_ "_nb" "_i") (.rd (Ptrary.at_ "_ob" "_i")))
  , when (lt (u32l 0) (rv "_old")) [.free "_ob" (Ptrary.arrTy t.c)]
  , set (t.c.pf "elems") (rv "_nb")
  , set (t.c.pf "max") (rv "_nm") ]

/-- `Reserve`'s statements. -/
def resSS : List Stmt :=
  [ set (lv "_old") (t.c.rpf "max"), when (lt (rv "_old") (add (t.c.rpf "n") (rv "n"))) t.growSS ]

theorem res_body : (Ptrary.reserveDef t.c).body = Stmt.block t.resSS := rfl

/-- `Reserve`'s locals. -/
def resLs : List LocalDef :=
  [u32L "_old", u32L "_nm", u32L "_i", u32L "_cnt", Ptrary.arrL t.c "_ob", Ptrary.arrL t.c "_nb"]

/-- A row of a `unique:Y` array is not in a block of pointers: its flag reads. -/
theorem row_root {m : Mem} {b : Nat} {vs : List Value} (hb : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    (hvp : ∀ v ∈ vs, IsPtrV v) {x : Path} {w : Value} (hx : rdP m x t.inl = some w) : x.root ≠ .blk b :=
  fld_not_ptrarr hb hvp (f := t.inl) (by show (rdP m x t.inl).isSome; rw [hx]; rfl)

/-- **`Reserve(o, r)`**, `|A| + r ≤ 2^29`: it traps when it must grow and
the allocator refuses the array; otherwise the memory holds the same rows,
with room for one more when `r > 0`; only the owner's fields and the old
block are written, and the block the owner points at is the old one or
fresh. -/
theorem reserve_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hfresh : m.Fresh) (r : Nat)
    (hrb : A.length + r ≤ 2 ^ 29) (d : Nat) :
    (∃ k nb, callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .error (.trap k) ∧
      m.al.grant m.ah ⟨.ptr (.strct t.c.elem), some nb⟩ = false ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < A.length + r) ∨
    ∃ m', callAt p d m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 (UInt32.ofNat r)]) = .ok (m', none) ∧ t.Rep m' o A ∧
      (∃ mx, rdP m' o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → A.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (fun _ => False)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → A.length + r ≤ mx0.toNat → m' = m := by
  have hr0 := hr
  obtain ⟨mx, hnN, hmX, hcase, hle, hmx30, huq⟩ := hr
  have hmx0 : ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat = mx := fun mx0 h0 => by
    rw [hmX] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, toNat_ofNat (by omega)]
  have hg := t.rep_glob hr0 hown
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Reserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := t.resLs) (body := t.resSS) rfl (by
      intro ld hld
      simp only [resLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 (UInt32.ofNat r)]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 (UInt32.ofNat r)] t.resLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [resLs]; pa_get hown
  have hnl : loc0.get? "n" = some (.u32 (UInt32.ofNat r)) := by rw [← hloc]; simp only [resLs]; pa_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [resLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> pa_get hown
  -- `_old = max`, and the test
  have hx1 := x_set_var (p := p) (c := cl p d) (hsome "_old" (by simp) |> Option.isSome_iff_exists.mp |>.choose_spec)
    (ev_pq hpar hmX)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
    rw [← hl1, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have hsum : evalExpr (m.toStore loc1) (add (t.c.rpf "n") (rv "n")) = .ok (.u32 (UInt32.ofNat (A.length + r))) := by
    refine ev_bin_ok (by decide) (by decide) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hnN)
      (ev_var (by rw [h1 _ (by decide)]; exact hnl)) ?_
    rw [bin_add_u32]; congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, toNat_ofNat (by omega), toNat_ofNat (by omega), toNat_ofNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt := ev_lt_u32 (ev_var h1old) hsum (by omega) (by omega)
  by_cases hgrow : mx < A.length + r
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
  have hreq : allocReq p (m.toStore loc3) (Ptrary.arrTy t.c) (some (.var "_nm")) =
      .ok (⟨.ptr (.strct t.c.elem), some nm⟩, Value.arrOf nm .null) := by
    have hle' : nm ≤ heapBound := by unfold heapBound; omega
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nm, toNat_ofNat (show nm < 2 ^ 32 by omega),
      Ptrary.arrTy, hle', if_true, zeroOfTy, bind, Except.bind]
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
    exact ⟨kt, nm, hc, hgr, fun mx0 h0 => by rw [hmx0 mx0 h0]; exact hgrow⟩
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
  obtain ⟨vs, hold⟩ : ∃ vs : List Value, A.length ≤ vs.length ∧ (∀ v ∈ vs, IsPtrV v) ∧
      (∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])) ∧
      ((mx = 0 ∧ vE = .null ∧ A = []) ∨ (0 < mx ∧ ∃ b, vE = .ptr ⟨.blk b, []⟩ ∧ readMem m ⟨.blk b, []⟩ = some (.arr vs) ∧
        o.root ≠ .blk b)) := by
    rcases hcase with ⟨h0, h1⟩ | ⟨hpos, b, hb, hc, hob⟩
    · have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨[], Nat.le_refl _, (fun _ h => by cases h), (fun i h => by simp at h),
        Or.inl ⟨h0, by rw [h1] at hvE; exact (Option.some.inj hvE).symm, rfl⟩⟩
    · obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := id hc
      exact ⟨vs, by omega, hvp, fun i h => hcs i h,
        Or.inr ⟨hpos, b, by rw [hb] at hvE; exact (Option.some.inj hvE).symm, hvs, hob⟩⟩
  obtain ⟨hvl, hvp, hvget, hold⟩ := hold
  -- the copy loop and the rest
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => t.Rep m' o A ∧
      (∃ mx, rdP m' o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → A.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (fun _ => False)) m m' ∧ m'.Fresh ∧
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
    generalize hl6 : loc5.set "_cnt" (.u32 (UInt32.ofNat A.length)) = loc6
    have h6cnt : loc6.get? "_cnt" = some (.u32 (UInt32.ofNat A.length)) := by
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
    refine ex_forN_inv (ss := [set (Ptrary.at_ "_nb" "_i") (.rd (Ptrary.at_ "_ob" "_i"))]) (n := A.length)
      (by rw [evalIndex_var h6cnt, toNat_ofNat (by omega)]) I ?_
      ⟨mA, loc6, rfl, by rw [hblkA, vsC_zero], fun _ _ => rfl, rfl, hfA, fun _ _ => rfl,
        by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hsome "_i" (by simp)⟩ ?_
    · rintro k σ hk ⟨M, loc, rfl, hMb, hMk, hMn, hMf, hloc', hli⟩
      rw [toStore_setLocal]
      rcases hold with ⟨-, -, rfl⟩ | ⟨-, b, rfl, hbm, -⟩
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
      have gl : ∀ y, y ≠ "_i" → (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? y = loc6.get? y :=
        fun y hy => by rw [Env.get?_set_ne _ hy]; exact hloc' y hy
      have glpar : (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? "parent" = some (.ptr o) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)]; exact hpar
      have glold : (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide), h3 _ (by decide),
          h2 _ (by decide)]; exact h1old
      have glnm : (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
        rw [gl _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nm
      have glnb : (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
        rw [gl _ (by decide)]; exact h6nb
      have hlt0 := ev_lt_u32 (m := M) (a := u32l 0) (b := rv "_old") (i := 0) rfl (ev_var glold) (by decide) (by omega)
      -- the owner's fields, as in `m`
      have hMo : ∀ f, (rdP m o f).isSome → rdP M o f = rdP m o f := fun f h => by
        rw [show rdP M o f = readMem M (fldPath o f) from rfl, hMk _ (by simpa [fldPath] using hoN)]; exact rdA f h
      -- after the free (if any): the old block gone, the rest as in `M`
      have hfin : ∀ MF, (∀ P, (readMem m P).isSome → P.root ≠ .blk m.next →
            (∀ b, vE = .ptr ⟨.blk b, []⟩ → P.root ≠ .blk b) → readMem MF P = readMem M P) →
          readMem MF ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm A.length)) →
          MF.next = M.next → MF.Fresh → PWrites (t.opW m o (fun _ => False)) m MF →
          Ex p (cl p d) [set (t.c.pf "elems") (rv "_nb"), set (t.c.pf "max") (rv "_nm")]
            (MF.toStore (loc.set "_i" (.u32 (UInt32.ofNat A.length))))
            (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o A ∧
              (∃ mx, rdP σ.toMem o t.mX = some (.u32 (UInt32.ofNat mx)) ∧ (0 < r → A.length + 1 ≤ mx) ∧ mx ≤ 2 ^ 30) ∧
              PWrites (t.opW m o (fun _ => False)) m σ.toMem ∧ σ.toMem.Fresh ∧
              ∀ b', rdP σ.toMem o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')) := by
          intro MF hMF hMFb hMFn hMFf hpwF
          have hob : ∀ b, vE = .ptr ⟨.blk b, []⟩ → o.root ≠ .blk b := by
            intro b hb
            rcases hold with ⟨-, h, -⟩ | ⟨-, b', h, -, hob'⟩
            · rw [h] at hb; cases hb
            · rw [h] at hb; cases hb; exact hob'
          have hFo : ∀ f, (rdP m o f).isSome → rdP MF o f = rdP m o f := fun f h => by
            rw [show rdP MF o f = readMem MF (fldPath o f) from rfl,
              hMF _ h (by simpa [fldPath] using hoN) (fun b hb => by simpa [fldPath] using hob b hb)]
            exact hMo f h
          -- a `unique:Y` row's flag, as in `m`
          have hFr : ∀ x w, rdP m x t.inl = some w → rdP MF x t.inl = some w := fun x w h => by
            have hs : (readMem m (fldPath x t.inl)).isSome := by
              show (rdP m x t.inl).isSome; rw [h]; rfl
            have hxn : x.root ≠ .blk m.next := by simpa [fldPath] using Tpool.root_ne_next hfresh hs
            have hxb : ∀ b, vE = .ptr ⟨.blk b, []⟩ → x.root ≠ .blk b := fun b hb => by
              rcases hold with ⟨-, h', -⟩ | ⟨-, b', h', hbm, -⟩
              · rw [h'] at hb; cases hb
              · rw [h'] at hb; cases hb; exact t.row_root hbm hvp h
            rw [show rdP MF x t.inl = readMem MF (fldPath x t.inl) from rfl,
              hMF _ hs (by simpa [fldPath] using hxn) (fun b hb => by simpa [fldPath] using hxb b hb),
              hMk _ (by simpa [fldPath] using hxn), hkeepA _ hs]
            exact h
          refine ex_cons (x_set_pq (w0 := vE) glpar (by rw [hFo _ (by rw [hvE]; rfl)]; exact hvE) (ev_var glnb)) ?_
          refine ex_cons (x_set_pq (w0 := .u32 (UInt32.ofNat mx)) glpar
            (by rw [rdP_wrP_fld _ _ ((Valid.par t hv).2.1).symm, hFo _ (by rw [hmX]; rfl)]; exact hmX)
            (ev_var glnm)) ?_
          generalize hM' : wrP (wrP MF o t.eE (.ptr ⟨.blk m.next, []⟩)) o t.mX (.u32 (UInt32.ofNat nm)) = M'
          have hM'o : ∀ f, f ≠ t.eE → f ≠ t.mX → rdP M' o f = rdP MF o f := fun f a b => by
            rw [← hM', rdP_wrP_fld _ _ b, rdP_wrP_fld _ _ a]
          have hM'b : readMem M' ⟨.blk m.next, []⟩ = some (.arr (vsC vs nm A.length)) := by
            rw [← hM', readMem_blk_wrP hoN, readMem_blk_wrP hoN]; exact hMFb
          have hE' : rdP M' o t.eE = some (.ptr ⟨.blk m.next, []⟩) := by
            rw [← hM', rdP_wrP_fld _ _ (Valid.par t hv).2.1]; exact rdP_wrP_self (by rw [hFo _ (by rw [hvE]; rfl), hvE]; rfl) _
          have hX' : rdP M' o t.mX = some (.u32 (UInt32.ofNat nm)) := by
            rw [← hM']; exact rdP_wrP_self (by rw [rdP_wrP_fld _ _ (Valid.par t hv).2.1.symm, hFo _ (by rw [hmX]; rfl), hmX]; rfl) _
          refine ex_nil ⟨rfl, ?_⟩
          simp only [Mem.toStore_toMem]
          refine ⟨⟨nm, ?_, hX', Or.inr ⟨by omega, m.next, hE', ⟨vsC vs nm A.length, hM'b, vsC_length _ _ _,
              vsC_ptr hvp _ _, by omega, fun i hi => (vsC_get hi (by omega) (by omega)).trans
                ((List.getElem?_eq_getElem (by omega)).symm.trans (hvget i hi))⟩, hoN⟩,
            by omega, hnm30, fun hu => ?_⟩,
            ⟨nm, hX', (fun _ => by omega), hnm30⟩, ?_, ?_, fun b' hb' => Or.inr ?_⟩
          · rw [hM'o _ (Valid.par t hv).1.symm (Valid.par t hv).2.2, hFo _ (by rw [hnN]; rfl)]; exact hnN
          · obtain ⟨hnd, hfl, hsep⟩ := huq hu
            refine ⟨hnd, fun x hx => ?_, hsep⟩
            have hs' : Sep o x := hsep o x (Or.inl rfl) (Or.inr hx)
            rw [← hM', rdP_wrP_other hs' (Or.inr (Valid.inl_par t hv (g := t.mX) (by simp [parFields]))),
              rdP_wrP_other hs' (Or.inr (Valid.inl_par t hv (g := t.eE) (by simp [parFields])))]
            exact hFr x _ (hfl x hx)
          · rw [← hM']
            exact (hpwF.wrP (Or.inl ⟨t.eE, by simp [parFields], rfl⟩) _).wrP (Or.inl ⟨t.mX, by simp [parFields], rfl⟩) _
          · rw [← hM']; exact ThashC.wrP_fresh (ThashC.wrP_fresh hMFf _ _ _) _ _ _
          · rw [hE'] at hb'; cases hb'; exact Nat.le_refl _
      -- PWrites for `M`: the copy writes only the fresh block
      have hpwM : PWrites (t.opW m o (fun _ => False)) m M := by
        refine ⟨by rw [hMn, hnA]; omega, fun P _ hs => ?_⟩
        rw [hMk _ (Tpool.root_ne_next hfresh hs)]; exact hkeepA P hs
      rcases hold with ⟨h0, rfl, rfl⟩ | ⟨hpos, b, rfl, hbm, hob⟩
      · refine ex_when hlt0 ?_
        simp only [h0, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
        exact hfin M (fun _ _ _ _ => rfl) hMb rfl hMf hpwM
      · refine ex_when hlt0 ?_
        simp only [hpos, decide_true, if_true, List.cons_append, List.nil_append]
        have hbne : b ≠ m.next := by
          have := hfresh.lt (show (m.hp.get? b).isSome by rw [← ThashC.readMem_root, hbm]; rfl); omega
        have hbM : M.hp.get? b = some (.arr vs) := by
          rw [← ThashC.readMem_root, hMk _ (by simpa using hbne), hkeepA _ (by rw [hbm]; rfl), hbm]
        have glob : (loc.set "_i" (.u32 (UInt32.ofNat A.length))).get? "_ob" = some (.ptr ⟨.blk b, []⟩) := by
          rw [gl _ (by decide)]; exact h6ob
        refine ex_cons (x_free glob hbM) ?_
        refine hfin (freeM M b) (fun P _ _ hPb => readMem_free_ne (hPb b rfl))
          (by rw [readMem_free_ne (by simpa using Ne.symm hbne)]; exact hMb) rfl
          (free_fresh hMf b) (ThashC.PWrites.free hpwM (Or.inr (Or.inr ⟨b, hvE, rfl⟩))))
  exact ⟨m', hc, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2,
    fun mx0 h0 hle => absurd hgrow (by rw [← hmx0 mx0 h0]; omega)⟩

end Pa

end Amcc.Gen.PtraryC
