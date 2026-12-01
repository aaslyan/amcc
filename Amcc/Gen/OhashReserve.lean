import Amcc.Gen.OhashGrow

/-!
# The open-addressing `Thash`: the call specifications of `AbsReserve` and `Reserve`

See `Amcc/Gen/OhashGrow.lean` for what they do; this module steps the bodies.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask allocM freeM readMem_free_ne readMem_alloc_ne allocM_fresh free_fresh
  nextPow2Ge4 nextPow2Ge4_ge nextPow2Ge4_le_30 double_loop_exact rsvGrowthAh)
open Amcc.Gen.Ohash (wrap dist slot HashOK)
open Grow

namespace Grow

/-- The owner and an argument, evaluated in a frame where `parent` is the owner. -/
theorem args_eval_e {c : FieldCtx} {m : Mem} {loc : Env} {o : Path} (hown : OwnerAt c o)
    (hpar : loc.get? "parent" = some (.ptr o)) {e : Expr} {v : Value} (he : evalExpr (m.toStore loc) e = .ok v) :
    (c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

end Grow

namespace Oh

variable (t : Oh)

/-- **`AbsReserve(o, n)`**, `n ≤ 2^29`, `|rs| ≤ n`: it traps only when it must
grow (fewer than `2n` slots) and the allocator refuses the array; otherwise
the memory holds the same set with at least `2n` slots, unchanged when there
were already that many; only the owner's fields and the old array are
written, and the array the owner points at is the old one or fresh. -/
theorem absReserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (hrn : rs.length ≤ n.toNat) (d : Nat) :
    (∃ kt nb', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserve") (argsV t.c o ++ [.u32 n]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ S, rdP m' o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * n.toNat ≤ S ∧ S ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * n.toNat ≤ S0.toNat → m' = m := by
  have hg := t.rep_glob hr hown
  have hr0 := hr
  obtain ⟨S, T, hsN, hcnt, hcase, hrow, hkeys, hsep, hlen⟩ := hr
  have hS30 : S ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hsE : (rdP m o t.sE).isSome := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "AbsReserve") (ps := [("n", .scalar .u32)])
    (r := none) (ls := t.absLs) (body := t.absSS) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 n] t.absLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs]; oh_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs]; oh_get hown
  have hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"],
      (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> oh_get hown
  have hofS : (UInt32.ofNat S).toNat = S := toNat_ofNat_lt (by omega)
  have hS0 : ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat = S := fun S0 h0 => by
    rw [hsN] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, hofS]
  -- `n = n + n`
  have hn2 : (n + n).toNat = 2 * n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hx0 := x_set_var (p := p) (c := cl p d) (m := m) hnl
    (ev_bin_ok (by decide) (by decide) (ev_var hnl) (ev_var hnl) rfl : evalExpr _ (add (rv "n") (rv "n")) = .ok (.u32 (n + n)))
  generalize hl0 : loc0.set "n" (.u32 (n + n)) = loc0' at hx0
  have h0 : ∀ y, y ≠ "n" → loc0'.get? y = loc0.get? y := fun y hy => by rw [← hl0, Env.get?_set_ne _ hy]
  have h0n : loc0'.get? "n" = some (.u32 (n + n)) := by rw [← hl0, Env.get?_set_self, hnl]; rfl
  -- `_old = slots_n`, and the test
  have hx1 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc0')
    (by rw [h0 "_old" (by decide)]; exact (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec)
    (ev_pq (by rw [h0 "parent" (by decide)]; exact hpar) hsN)
  generalize hl1 : loc0'.set "_old" (.u32 (UInt32.ofNat S)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → y ≠ "n" → loc1.get? y = loc0.get? y := fun y hy hy' => by
    rw [← hl1, Env.get?_set_ne _ hy, h0 _ hy']
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
    rw [← hl1, Env.get?_set_self, h0 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 (n + n)) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact h0n
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (S < 2 * n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofS, hn2]
  by_cases hgrow : S < 2 * n.toNat
  rotate_left
  · -- enough slots: nothing changes
    right
    obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk hfr t.absReserve_body (by
      simp only [absSS]
      refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
      simp only [hgrow, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    exact ⟨_, hc, hr0, ⟨S, hsN, by omega, hS30⟩, PWrites.refl _ _, hfresh,
      fun b' hb' => Or.inl ⟨b', hb', rfl⟩, fun _ _ _ => rfl⟩
  -- growth: `_nb` from 4, doubled
  have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"], (loc1.get? y).isSome := by
    intro y hy
    have hy' : y ≠ "_old" ∧ y ≠ "n" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h1 _ hy'.1 hy'.2]; exact hsome y (List.mem_cons_of_mem _ hy)
  have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nb")
    (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec (rfl : evalExpr _ (u32l 4) = .ok (.u32 (Nat.toUInt32 4)))
  generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
  have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
    rw [← hl2, Env.get?_set_self]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
  have hdl := ThashC.Th.double_loop (p := p) (c := cl p d) (M := m) (loc := loc2) (as := [])
    (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧ (n + n).toNat ≤ 2 ^ kk ∧
      loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
      (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
    (by rw [hn2]; omega) h2nb (by rw [h2 _ (by decide)]; exact h1n)
    (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
    (fun kk loc' a b c' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', e, f, g⟩)
  obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, h3nb, h3fr, h3it⟩ := ThashC.Th.ex_single hdl
  subst ho3
  rw [hn2] at hnk
  have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc3.get? y = loc0.get? y := fun y a b c' e => by
    rw [h3fr y a b, h2 y a, h1 y c' e]
  have h3old : loc3.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
    rw [h3fr _ (by decide) (by decide), h2 _ (by decide)]; exact h1old
  have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
  have hp4 : 2 ^ 2 ≤ 2 ^ kk := Nat.pow_le_pow_right (by decide) hk2
  have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := toNat_ofNat_lt (by omega)
  -- the allocation
  have hreq : allocReq p (m.toStore loc3) (Ohash.arrTy t.c) (some (.var "_nb")) =
      .ok (⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) zSlot) := by
    have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
    unfold SlotZero at hz
    simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Ohash.arrTy, hle, if_true,
      hz, bind, Except.bind, zSlot]
  have hns3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_ns").isSome by
    rw [h3 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ns" (by simp))).choose_spec
  cases hgr : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩
  · -- refused: the trap
    left
    have hx4 := x_alloc_none (p := p) (c := cl p d) hns3 hreq hgr
    have h4ns : (loc3.set "_ns" .null).get? "_ns" = some .null := by
      rw [Env.get?_set_self, hns3]; rfl
    obtain ⟨kt, hc⟩ := callAt_tp hlk hfr t.absReserve_body (by
      simp only [absSS]
      refine tp_cons hx0 (tp_cons hx1 (tp_when hlt ?_))
      simp only [hgrow, decide_true, if_true, growSS, List.cons_append, List.nil_append]
      refine tp_cons hx2 (tp_cons hx3 (tp_cons hx4 (tp_when (β := true) ?_ ?_)))
      · exact (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl)
      · simp only [if_true, List.cons_append, List.nil_append]
        exact tp_head (k := trapNoMem) rfl)
    exact ⟨kt, 2 ^ kk, hc, hgr, fun S0 h0 => by rw [hS0 S0 h0]; exact hgrow⟩
  -- granted: rehash into the new array
  right
  have hx4 := x_alloc_some (p := p) (c := cl p d) hns3 hreq hgr
  change execAt p (cl p d) _ (m.toStore loc3) =
    .ok ((allocM m (Value.arrOf (2 ^ kk) zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩).toStore
      (loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
  generalize hmA : allocM m (Value.arrOf (2 ^ kk) zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = mA at hx4
  generalize hl4 : loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
  have h4ns : loc4.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hns3]; rfl
  have h4 : ∀ y, y ≠ "_ns" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc4.get? y = loc0.get? y :=
    fun y a b c' e f => by rw [← hl4, Env.get?_set_ne _ a, h3 y b c' e f]
  have houtA : Out m.next m mA := fun P hP => by rw [← hmA]; exact readMem_alloc_ne hP
  have hrN : ∀ x f, (rdP m x f).isSome → x.root ≠ .blk m.next := fun x f hs => by
    have := Tpool.root_ne_next hfresh (P := fldPath x f) hs; simpa [fldPath] using this
  have hoN : o.root ≠ .blk m.next := hrN o _ (by rw [hsN]; rfl)
  obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp hsE
  have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by rw [houtA.rdP hoN]; exact hcnt
  have hlen32 : rs.length + 1 < 2 ^ 32 := by omega
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => t.Rep m' o rs ∧
      (∃ S, rdP m' o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * n.toNat ≤ S ∧ S ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      ∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')
    hlk hfr t.absReserve_body (by
    simp only [absSS]
    refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
    simp only [hgrow, decide_true, if_true, growSS, List.cons_append, List.nil_append]
    refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
    refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl) ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    -- `_os`, `_m`, `_bd`
    refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_os" (by simp))
      (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpar)
        (by rw [houtA.rdP hoN]; exact hvE)) ?_
    generalize hl5 : loc4.set "_os" vE = loc5
    have h5 : ∀ y, y ≠ "_os" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5os : loc5.get? "_os" = some vE := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_os" (by simp)); rw [hw]; rfl
    have h5nb : loc5.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
      rw [h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
    refine s_var (w := .u32 (UInt32.ofNat (2 ^ kk) - 1))
      (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_m" (by simp))
      (ev_bin_ok (by decide) (by decide) (ev_var h5nb) rfl rfl) ?_
    generalize hl6 : loc5.set "_m" (.u32 (UInt32.ofNat (2 ^ kk) - 1)) = loc6
    have h6 : ∀ y, y ≠ "_m" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
    refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
      (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hsome "_bd" (by simp))
      (ev_bin_ok (by decide) (by decide)
        (ev_pq (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
                   exact hpar) hcntA) rfl rfl) ?_
    generalize hl7 : loc6.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc7
    have h7 : ∀ y, y ≠ "_bd" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
    have h7bd : loc7.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
      rw [← hl7, Env.get?_set_self, h6 _ (by decide), h5 _ (by decide),
        h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
    have hbdN : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
      rw [UInt32.toNat_add, toNat_ofNat_lt (by omega)]; exact Nat.mod_eq_of_lt (by simp; omega)
    have h7m : loc7.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1)) := by
      rw [h7 _ (by decide), ← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_m" (by simp)); rw [hw]; rfl
    have h7get : ∀ y, y ≠ "_bd" → y ≠ "_m" → y ≠ "_os" → loc7.get? y = loc4.get? y := fun y a b c' => by
      rw [h7 y a, h6 y b, h5 y c']
    have h7old : loc7.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
      rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3old
    have h7par : loc7.get? "parent" = some (.ptr o) := by
      rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hpar
    have h7ns : loc7.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by
      rw [h7get _ (by decide) (by decide) (by decide)]; exact h4ns
    have h7nb : loc7.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
      rw [h7 _ (by decide), h6 _ (by decide)]; exact h5nb
    have h7os : loc7.get? "_os" = some vE := by rw [h7 _ (by decide), h6 _ (by decide)]; exact h5os
    have h7s : ∀ y ∈ ["_e", "_h", "_j", "_it", "_i"], (loc7.get? y).isSome := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hsome _ (by simp)
      · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hsome _ (by simp)
      · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hsome _ (by simp)
      · rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3it
      · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hsome _ (by simp)
    -- the rehash, slot by slot
    have hRI0 : t.RI m rs T m.next kk 0 mA (List.replicate (2 ^ kk) none) := by
      refine ⟨houtA, by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, by simp,
        by rw [← hmA]; exact t.tab_new hz m _ _, by rw [← hmA]; exact slots_new m _ _, ?_,
        fun j b hb => by rw [slot_replicate] at hb; cases hb⟩
      simpa using Ohash.hashOK_empty (Nat.two_pow_pos kk) (t.hvN m)
    let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M T' loc', σ = M.toStore loc' ∧
      t.RI m rs T m.next kk i M T' ∧
      (∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
      (loc'.get? "_e").isSome ∧ (loc'.get? "_h").isSome ∧ (loc'.get? "_j").isSome ∧ (loc'.get? "_it").isSome ∧
      (loc'.get? "_i").isSome
    refine ex_forN_inv (n := S) (by rw [evalIndex_var h7old, hofS]) I ?_
      ⟨mA, _, loc7, rfl, hRI0, fun _ _ _ _ _ _ => rfl, h7s "_e" (by simp), h7s "_h" (by simp),
        h7s "_j" (by simp), h7s "_it" (by simp), h7s "_i" (by simp)⟩ ?_
    · -- one old slot
      rintro i σ hi ⟨M, T', loc', rfl, hri, hfr', he', hh', hj', hit', hi'⟩
      rw [toStore_setLocal]
      rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hsEb, hTl, htabO, -, hob, hrb, hokO⟩
      · omega
      have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
      have hbN : b ≠ m.next := by
        intro e; subst e
        have := (htabO 0 (by omega)).1
        exact Tpool.root_ne_next hfresh this rfl
      have hold : t.OldT m rs b T m.next := ⟨htabO, hokO, hbN, fun r hr => by
        obtain ⟨hin, -⟩ := hrow r hr; exact hrN r _ (by rw [hin]; rfl)⟩
      have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
          (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc7.get? y := fun y a b' c' e f => by
        rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
      have hms := t.move_slot (p := p) (c := cl p d) hold hk2 hk30 (by omega) (i := i) (by omega) (by omega) hri
        (B := UInt32.ofNat rs.length + 1) (by omega)
        (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h7os, hvb])
        (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7ns)
        (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7m)
        (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7bd)
        (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
        (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hh')
        (by rw [Env.get?_set_ne _ (by decide)]; exact hj') (by rw [Env.get?_set_ne _ (by decide)]; exact hit')
      obtain ⟨σ₁, o₁, hx₁, ho₁, M', T'', loc'', hσ, hri', -, -, hfr'', he'', hh'', hj'', hit''⟩ := hms
      exact ⟨σ₁, o₁, hx₁, ho₁, M', T'', loc'', hσ, hri', (fun y a b' c' e f => by
        rw [hfr'' y a b' c' e]; exact hl y a b' c' e f), he'', hh'', hj'', hit'', (by
        rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi')⟩
    · -- the old array freed, the owner pointed at the new one
      rintro σ' ⟨M, T', loc', rfl, hri, hfr', -, -, -, -, -⟩
      obtain ⟨hout, hnext, hfrM, hlen', htab', hsl', hok', hrows'⟩ := hri
      rw [toStore_setLocal]
      have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
          (loc'.set "_i" (.u32 (UInt32.ofNat S))).get? y = loc7.get? y := fun y a b' c' e f => by
        rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
      have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
      have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
      have hlns := hl "_ns" (by decide) (by decide) (by decide) (by decide) (by decide)
      have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
      have hlos := hl "_os" (by decide) (by decide) (by decide) (by decide) (by decide)
      have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S)))) (lt (u32l 0) (rv "_old")) =
          .ok (.bool (decide (0 < S))) := by
        refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h7old)) rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, hofS]
      -- the rows moved: all of them
      have hokF : HashOK T' rs.length (t.hvN m) rs := by
        rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, hTl, -, -, -, -, hokO⟩
        · simpa using hok'
        · rw [← hTl, List.take_length] at hok'
          exact hashOK_perm hok' hokO.perm
      have hsEM : rdP M o t.sE = some vE := by rw [hout.rdP hoN]; exact hvE
      have hsNM : rdP M o t.sN = some (.u32 (UInt32.ofNat S)) := by rw [hout.rdP hoN]; exact hsN
      -- the rest, from the memory after the free
      have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
          (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
          rdP MF o t.sE = some vE → rdP MF o t.sN = some (.u32 (UInt32.ofNat S)) →
          Ex p (cl p d) [set (t.c.pf "slots") (rv "_ns"), set (t.c.pf "slots_n") (rv "_nb")]
            (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S))))
            (fun σ o' => outV o' = none ∧ (t.Rep σ.toMem o rs ∧
              (∃ S, rdP σ.toMem o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * n.toNat ≤ S ∧ S ≤ 2 ^ 30) ∧
              PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧ σ.toMem.Fresh ∧
              ∀ b', rdP σ.toMem o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b')) := by
        intro MF hMF hsEF hsNF
        refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par) hsEF (ev_var (by rw [hlns]; exact h7ns))) ?_
        refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par) (by rw [rdP_wrP_fld _ _ (t.sE_ne_sN).symm]; exact hsNF)
          (ev_var (by rw [hlnb]; exact h7nb))) ?_
        obtain ⟨hrep, hsNf, hsEf, hpwf, hff⟩ := t.grow_final hv hk2 hk30 hfresh rfl hcnt (by rw [hsN]; rfl) hsE hrow
          hkeys hsep hlen hout hnext hfrM hlen' htab' hsl' hokF hrows' hMF
        refine ex_nil ⟨rfl, hrep, ⟨2 ^ kk, hsNf, hnk, hpk⟩, hpwf, hff, fun b' hb' => Or.inr ?_⟩
        simp only [Store.toMem, Mem.toStore] at hb'
        rw [hsEf] at hb'; cases hb'; exact Nat.le_refl _
      rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, -, hj⟩, b, hsEb, hTl, htabO, hslO, hob, hrb, -⟩
      · refine ex_when hlt0 ?_
        simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
        exact hfin M (Or.inl rfl) hsEM hsNM
      · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
        have hpos : 0 < S := by rw [hj]; exact Nat.two_pow_pos j
        refine ex_when hlt0 ?_
        simp only [hpos, decide_true, if_true, List.cons_append, List.nil_append]
        obtain ⟨vs, hvs, -, -⟩ := hslO
        have hbN : b ≠ m.next := by
          intro e; subst e
          exact Tpool.root_ne_next hfresh (P := ⟨.blk m.next, []⟩) (by rw [hvs]; rfl) rfl
        have hbget : M.hp.get? b = some (.arr vs) := by
          rw [← ThashC.readMem_root, hout _ (by simpa using hbN)]; exact hvs
        refine ex_cons (x_free (by rw [hlos, h7os, hvb]) hbget) ?_
        have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
        exact hfin (freeM M b) (Or.inr ⟨b, hsEb, hob, hrb, hbN, rfl⟩) (by rw [hkF]; exact hsEM)
          (by rw [hkF]; exact hsNM))
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hP
  exact ⟨m', hc, hP1, hP2, hP3, hP4, hP5, fun S0 h0 hle => absurd hgrow (by rw [← hS0 S0 h0]; omega)⟩

/-- **`Reserve(o, k)`**: `AbsReserve(o, n_ + k)`. -/
theorem reserve_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (k : UInt32)
    (hk : rs.length + k.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nb', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * (rs.length + k.toNat)) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Reserve") (argsV t.c o ++ [.u32 k]) = .ok (m', none) ∧ t.Rep m' o rs ∧
      (∃ S, rdP m' o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * (rs.length + k.toNat) ≤ S ∧ S ≤ 2 ^ 30) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * (rs.length + k.toNat) ≤ S0.toNat → m' = m := by
  have hg := t.rep_glob hr hown
  obtain ⟨S0, _, hsN0, hcnt, hcase0, -⟩ := id hr
  have hS030 : S0 ≤ 2 ^ 30 := by
    rcases hcase0 with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hfr := frame_fnP (c := t.c) (m := m) hown hg (op := "Reserve") (ps := [("n", .scalar .u32)]) (r := none)
    (ls := [])
    (body := [when (lt (t.c.rpf "slots_n") (add (add (t.c.rpf "n") (rv "n")) (add (t.c.rpf "n") (rv "n"))))
      [call (t.c.fn "AbsReserve") (t.c.args ++ [add (t.c.rpf "n") (rv "n")])]])
    (by unfold FieldCtx.args; cases t.c.glob <;> rfl) (by simp)
    (vs := [.u32 k]) rfl
  generalize hloc : frameOf t.c o [("n", .scalar .u32)] [.u32 k] [] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hn : loc.get? "n" = some (.u32 k) := by rw [← hloc]; frame_get hown
  have hlen32 : rs.length < 2 ^ 32 := by omega
  have hsum : (UInt32.ofNat rs.length + k).toNat = rs.length + k.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlen32]
    exact Nat.mod_eq_of_lt (by omega)
  have hdbl : ((UInt32.ofNat rs.length + k) + (UInt32.ofNat rs.length + k)).toNat = 2 * (rs.length + k.toNat) := by
    rw [UInt32.toNat_add, hsum]; omega
  have hS0N : (UInt32.ofNat S0).toNat = S0 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsumE : evalExpr (m.toStore loc) (add (t.c.rpf "n") (rv "n")) = .ok (.u32 (UInt32.ofNat rs.length + k)) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hcnt) (ev_var hn) rfl
  have hcond : evalExpr (m.toStore loc) (lt (t.c.rpf "slots_n") (add (add (t.c.rpf "n") (rv "n")) (add (t.c.rpf "n") (rv "n")))) =
      .ok (.bool (decide (UInt32.ofNat S0 < (UInt32.ofNat rs.length + k) + (UInt32.ofNat rs.length + k)))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hsN0) (ev_bin_ok (by decide) (by decide) hsumE hsumE rfl) rfl
  have hargs := Grow.args_eval_e (m := m) hown hpar (e := add (t.c.rpf "n") (rv "n"))
    (v := .u32 (UInt32.ofNat rs.length + k)) hsumE
  rcases t.absReserve_spec hv hlkA hz hown hr hfresh (UInt32.ofNat rs.length + k) (by rw [hsum]; exact hk)
      (by rw [hsum]; omega) d with
    ⟨kt, nb', hc, hgr, hfew⟩ | ⟨m', hc, hr', ⟨S, hsN, hS, hS30⟩, hpw, hf', hblk', hsame⟩
  · left
    have hlt : decide (UInt32.ofNat S0 < (UInt32.ofNat rs.length + k) + (UInt32.ofNat rs.length + k)) = true := by
      have := hfew (UInt32.ofNat S0) hsN0
      rw [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]; omega
    rw [hlt] at hcond
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_when hcond (by simp only [if_true]; exact tp_call (as := []) hargs hc))
    exact ⟨kt', nb', hc', hgr, fun S1 h1 => by have := hfew S1 h1; rwa [hsum] at this⟩
  · right
    obtain ⟨m'', hc', rfl⟩ := callAt_none (P := fun m'' => m'' = m') hlk hfr rfl (by
      refine ex_when hcond ?_
      by_cases hlt : UInt32.ofNat S0 < (UInt32.ofNat rs.length + k) + (UInt32.ofNat rs.length + k)
      · simp only [hlt, decide_true, if_true]
        exact ex_call (d := d) hargs hc (ex_nil ⟨rfl, rfl⟩)
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        have hle : 2 * (UInt32.ofNat rs.length + k).toNat ≤ (UInt32.ofNat S0).toNat := by
          rw [UInt32.lt_iff_toNat_lt] at hlt; omega
        exact ex_nil ⟨rfl, (hsame (UInt32.ofNat S0) hsN0 hle).symm⟩)
    exact ⟨_, hc', hr', ⟨S, hsN, by rw [hsum] at hS; exact hS, hS30⟩, hpw, hf', hblk',
      fun S1 h1 hle => hsame S1 h1 (by rw [hsum]; exact hle)⟩

/-- `AbsReserveMaybe`'s statements. -/
def absMSS : List Stmt :=
  [ set (lv "n") (add (rv "n") (rv "n"))
  , set (lv "_old") (t.c.rpf "slots_n")
  , when (lt (rv "_old") (rv "n"))
    [ set (lv "_nb") (u32l 4)
    , loopW "_it" (.lit 32) (lt (rv "_nb") (rv "n")) [set (lv "_nb") (add (rv "_nb") (rv "_nb"))]
    , .alloc "_ns" (Ohash.arrTy t.c) (some (.var "_nb"))
    , when (eq (rv "_ns") (.null (Ohash.arrTy t.c))) [ret (bl false)]
    , set (lv "_os") (t.c.rpf "slots")
    , set (lv "_m") (sub (rv "_nb") (u32l 1))
    , set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
    , .forN "_i" (.var "_old") (Stmt.block t.moveSS)
    , when (lt (u32l 0) (rv "_old")) [.free "_os" (Ohash.arrTy t.c)]
    , set (t.c.pf "slots") (rv "_ns")
    , set (t.c.pf "slots_n") (rv "_nb") ]
  , ret (bl true) ]

theorem absReserveMaybe_body : (Ohash.absReserveMaybeDef t.c).body = Stmt.block t.absMSS := rfl

/-- Exact non-trapping `AbsReserveMaybe(o, n)` execution (`n ≤ 2^29`), tracking
exact `nextPow2Ge4 (2 * n)`, `(al, ah, next)`, `Rep`, `PWrites`, `Fresh`, and backing block. -/
theorem absReserveMaybe_exact (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    let oldCap := match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0
    let obOpt := match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    let req : AllocReq := ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
    (n.toNat ≤ oldCap →
      callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m, some (.bool true))) ∧
    (oldCap < n.toNat →
      (m.al.grant m.ah req = false →
        callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
          .ok ({ m with ah := .refuse req :: m.ah }, some (.bool false))) ∧
      (m.al.grant m.ah req = true →
        ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
          t.Rep m' o rs ∧
          rdP m' o t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n.toNat)))) ∧
          rdP m' o t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧ m'.ah = rsvGrowthAh req obOpt m.next m.ah ∧ m'.next = m.next + 1)) := by
  have hg := t.rep_glob hr hown
  obtain ⟨S, T, hsN, hcnt, hcase, hrow, hkeys, hsep, hlen⟩ := hr
  have hS30 : S ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hSeven : S = 2 * (S / 2) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, -, rfl⟩, -⟩
    · rfl
    · cases j with
      | zero => omega
      | succ j' => rw [Nat.pow_succ]; omega
  have hofS : (UInt32.ofNat S).toNat = S := toNat_ofNat_lt (by omega)
  have holdCapEq : (match rdP m o t.sN with | some (.u32 x) => x.toNat / 2 | _ => 0) = S / 2 := by
    simp [hsN, hofS]
  have hsE : (rdP m o t.sE).isSome := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, b, h, -⟩ <;> rw [h] <;> rfl
  have hn2 : (n + n).toNat = 2 * n.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "AbsReserveMaybe") (ps := [("n", .scalar .u32)])
    (r := some (.scalar .bool)) (ls := t.absLs) (body := t.absMSS) rfl (by
      intro ld hld
      simp only [absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV t.c o [("n", .scalar .u32)] [.u32 n] t.absLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [absLs]; oh_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [absLs]; oh_get hown
  have hsome : ∀ y ∈ ["_old", "_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"],
      (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [absLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> oh_get hown
  -- `n = n + n`
  have hx0 := x_set_var (p := p) (c := cl p d) (m := m) hnl
    (ev_bin_ok (by decide) (by decide) (ev_var hnl) (ev_var hnl) rfl : evalExpr _ (add (rv "n") (rv "n")) = .ok (.u32 (n + n)))
  generalize hl0 : loc0.set "n" (.u32 (n + n)) = loc0' at hx0
  have h0 : ∀ y, y ≠ "n" → loc0'.get? y = loc0.get? y := fun y hy => by rw [← hl0, Env.get?_set_ne _ hy]
  have h0n : loc0'.get? "n" = some (.u32 (n + n)) := by rw [← hl0, Env.get?_set_self, hnl]; rfl
  -- `_old = slots_n`
  have hx1 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc0')
    (by rw [h0 "_old" (by decide)]; exact (Option.isSome_iff_exists.mp (hsome "_old" (by simp))).choose_spec)
    (ev_pq (by rw [h0 "parent" (by decide)]; exact hpar) hsN)
  generalize hl1 : loc0'.set "_old" (.u32 (UInt32.ofNat S)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → y ≠ "n" → loc1.get? y = loc0.get? y := fun y hy hy' => by
    rw [← hl1, Env.get?_set_ne _ hy, h0 _ hy']
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
    rw [← hl1, Env.get?_set_self, h0 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp)); rw [hw]; rfl
  have h1n : loc1.get? "n" = some (.u32 (n + n)) := by rw [← hl1, Env.get?_set_ne _ (by decide)]; exact h0n
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (S < 2 * n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hofS, hn2]
  dsimp only
  rw [holdCapEq]
  refine ⟨fun hle => ?_, fun hgrowCap => ?_⟩
  · have hng : ¬ S < 2 * n.toNat := by omega
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .bool true) hlk hfr t.absReserveMaybe_body (by
      simp only [absMSS]
      refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
      simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
    exact hc
  · have hgrow : S < 2 * n.toNat := by omega
    have hsome1 : ∀ y ∈ ["_nb", "_i", "_j", "_m", "_h", "_it", "_bd", "_os", "_ns", "_e"], (loc1.get? y).isSome := by
      intro y hy
      have hy' : y ≠ "_old" ∧ y ≠ "n" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h1 _ hy'.1 hy'.2]; exact hsome y (List.mem_cons_of_mem _ hy)
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) (loc := loc1) (x := "_nb")
      (Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp))).choose_spec (rfl : evalExpr _ (u32l 4) = .ok (.u32 (Nat.toUInt32 4)))
    generalize hl2 : loc1.set "_nb" (.u32 (Nat.toUInt32 4)) = loc2 at hx2
    have h2 : ∀ y, y ≠ "_nb" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2nb : loc2.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ 2))) := by
      rw [← hl2, Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome1 "_nb" (by simp)); rw [hw]; rfl
    have hdl := double_loop_exact (p := p) (c := cl p d) (M := m) (loc := loc2) (as := [])
      (Q := fun σ o' => o' = .normal ∧ ∃ kk loc', σ = m.toStore loc' ∧ 2 ≤ kk ∧ kk ≤ 30 ∧
        (n + n).toNat ≤ 2 ^ kk ∧ nextPow2Ge4 (n + n).toNat = 2 ^ kk ∧
        loc'.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) ∧
        (∀ y, y ≠ "_nb" → y ≠ "_it" → loc'.get? y = loc2.get? y) ∧ (loc'.get? "_it").isSome)
      (by rw [hn2]; omega) h2nb (by rw [h2 _ (by decide)]; exact h1n)
      (by rw [h2 _ (by decide)]; exact hsome1 "_it" (by simp))
      (fun kk loc' a b c' d' e f g => ex_nil ⟨rfl, kk, loc', rfl, a, b, c', d', e, f, g⟩)
    obtain ⟨σ3, o3, hx3, ho3, kk, loc3, rfl, hk2, hk30, hnk, hnpEq, h3nb, h3fr, h3it⟩ := ThashC.Th.ex_single hdl
    subst ho3
    rw [hn2] at hnk hnpEq
    have h3 : ∀ y, y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc3.get? y = loc0.get? y :=
      fun y a b c' e => by rw [h3fr y a b, h2 y a, h1 y c' e]
    have h3old : loc3.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
      rw [h3fr _ (by decide) (by decide), h2 _ (by decide)]; exact h1old
    have hpk : 2 ^ kk ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
    have hofk : (UInt32.ofNat (2 ^ kk)).toNat = 2 ^ kk := toNat_ofNat_lt (by omega)
    have hreq : allocReq p (m.toStore loc3) (Ohash.arrTy t.c) (some (.var "_nb")) =
        .ok (⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩, Value.arrOf (2 ^ kk) zSlot) := by
      have hle : 2 ^ kk ≤ heapBound := by unfold heapBound; omega
      unfold SlotZero at hz
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h3nb, hofk, Ohash.arrTy, hle, if_true,
        hz, bind, Except.bind, zSlot]
    have hns3 := (Option.isSome_iff_exists.mp (show (loc3.get? "_ns").isSome by
      rw [h3 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_ns" (by simp))).choose_spec
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · -- refused -> return `false`
      have hgrk : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = false := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_none (p := p) (c := cl p d) hns3 hreq hgrk
      have h4ns : (loc3.set "_ns" .null).get? "_ns" = some .null := by
        rw [Env.get?_set_self, hns3]; rfl
      obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some
        (P := fun m' v => m' = { m with ah := .refuse ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩ :: m.ah } ∧ v = .bool false)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_when (β := true)
          (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl) ?_)))
        simp only [if_true, List.cons_append]
        exact ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [Store.toMem, Mem.toStore, hnpEq], rfl⟩)
      exact hc
    · -- granted -> rehash, free old, update owner, return `true`
      have hgrk : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = true := by
        rw [← hnpEq]; exact hgr
      have hx4 := x_alloc_some (p := p) (c := cl p d) hns3 hreq hgrk
      change execAt p (cl p d) _ (m.toStore loc3) =
        .ok ((allocM m (Value.arrOf (2 ^ kk) zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩).toStore
          (loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx4
      generalize hmA : allocM m (Value.arrOf (2 ^ kk) zSlot) ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ = mA at hx4
      generalize hl4 : loc3.set "_ns" (.ptr ⟨.blk m.next, []⟩) = loc4 at hx4
      have h4ns : loc4.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl4, Env.get?_set_self, hns3]; rfl
      have h4 : ∀ y, y ≠ "_ns" → y ≠ "_nb" → y ≠ "_it" → y ≠ "_old" → y ≠ "n" → loc4.get? y = loc0.get? y :=
        fun y a b c' e f => by rw [← hl4, Env.get?_set_ne _ a, h3 y b c' e f]
      have houtA : Out m.next m mA := fun P hP => by rw [← hmA]; exact readMem_alloc_ne hP
      have hrN : ∀ x f, (rdP m x f).isSome → x.root ≠ .blk m.next := fun x f hs => by
        have := Tpool.root_ne_next hfresh (P := fldPath x f) hs; simpa [fldPath] using this
      have hoN : o.root ≠ .blk m.next := hrN o _ (by rw [hsN]; rfl)
      obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.mp hsE
      have hcntA : rdP mA o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by rw [houtA.rdP hoN]; exact hcnt
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.strct (Ohash.slotS t.c), some (2 ^ kk)⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have h2rs : 2 * rs.length ≤ 2 ^ kk := by
        rcases hcase with ⟨rfl, -, rfl⟩ | ⟨⟨j, -, -, rfl⟩, -, -, hTl, -, -, -, -, hokO⟩
        · simp
        · have hrsLt : rs.length < 2 ^ j := by rw [← hTl]; exact hokO.len
          have hpowLt : 2 ^ j < 2 ^ kk := by omega
          have hjLt : j < kk := Nat.lt_of_not_ge fun hge => by
            have : 2 ^ kk ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
            omega
          have h2j : 2 * 2 ^ j ≤ 2 ^ kk := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide) hjLt
          omega
      obtain ⟨m', v, hc, rfl, hP⟩ := callAt_some
        (P := fun m' v => v = .bool true ∧
          t.Rep m' o rs ∧
          rdP m' o t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n.toNat)))) ∧
          rdP m' o t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
          PWrites (t.opW m o (· ∈ rs)) m m' ∧
          m'.Fresh ∧
          (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
          m'.al = m.al ∧
          m'.ah = rsvGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
            (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
          m'.next = m.next + 1)
        hlk hfr t.absReserveMaybe_body (by
        simp only [absMSS]
        refine ex_cons hx0 (ex_cons hx1 (ex_when hlt ?_))
        simp only [hgrow, decide_true, if_true, List.cons_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 ?_))
        refine ex_when (β := false) (ev_bin_ok (by decide) (by decide) (ev_var h4ns) rfl rfl) ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        -- `_os`, `_m`, `_bd`
        refine s_var (w := vE) (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_os" (by simp))
          (ev_pq (by rw [h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpar)
            (by rw [houtA.rdP hoN]; exact hvE)) ?_
        generalize hl5 : loc4.set "_os" vE = loc5
        have h5 : ∀ y, y ≠ "_os" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
        have h5os : loc5.get? "_os" = some vE := by
          rw [← hl5, Env.get?_set_self, h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_os" (by simp)); rw [hw]; rfl
        have h5nb : loc5.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
          rw [h5 _ (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3nb
        refine s_var (w := .u32 (UInt32.ofNat (2 ^ kk) - 1))
          (by rw [h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsome "_m" (by simp))
          (ev_bin_ok (by decide) (by decide) (ev_var h5nb) rfl rfl) ?_
        generalize hl6 : loc5.set "_m" (.u32 (UInt32.ofNat (2 ^ kk) - 1)) = loc6
        have h6 : ∀ y, y ≠ "_m" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
        refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
          (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
              exact hsome "_bd" (by simp))
          (ev_bin_ok (by decide) (by decide)
            (ev_pq (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
                       exact hpar) hcntA) rfl rfl) ?_
        generalize hl7 : loc6.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc7
        have h7 : ∀ y, y ≠ "_bd" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
        have h7bd : loc7.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
          rw [← hl7, Env.get?_set_self, h6 _ (by decide), h5 _ (by decide),
            h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
        have hbdN : (UInt32.ofNat rs.length + 1).toNat = rs.length + 1 := by
          rw [UInt32.toNat_add, toNat_ofNat_lt (by omega)]; exact Nat.mod_eq_of_lt (by simp; omega)
        have h7m : loc7.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ kk) - 1)) := by
          rw [h7 _ (by decide), ← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide) (by decide) (by decide)
            (by decide) (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_m" (by simp)); rw [hw]; rfl
        have h7get : ∀ y, y ≠ "_bd" → y ≠ "_m" → y ≠ "_os" → loc7.get? y = loc4.get? y := fun y a b c' => by
          rw [h7 y a, h6 y b, h5 y c']
        have h7old : loc7.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
          rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3old
        have h7par : loc7.get? "parent" = some (.ptr o) := by
          rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hpar
        have h7ns : loc7.get? "_ns" = some (.ptr ⟨.blk m.next, []⟩) := by
          rw [h7get _ (by decide) (by decide) (by decide)]; exact h4ns
        have h7nb : loc7.get? "_nb" = some (.u32 (UInt32.ofNat (2 ^ kk))) := by
          rw [h7 _ (by decide), h6 _ (by decide)]; exact h5nb
        have h7os : loc7.get? "_os" = some vE := by rw [h7 _ (by decide), h6 _ (by decide)]; exact h5os
        have h7s : ∀ y ∈ ["_e", "_h", "_j", "_it", "_i"], (loc7.get? y).isSome := by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hsome _ (by simp)
          · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hsome _ (by simp)
          · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hsome _ (by simp)
          · rw [h7get _ (by decide) (by decide) (by decide), ← hl4, Env.get?_set_ne _ (by decide)]; exact h3it
          · rw [h7get _ (by decide) (by decide) (by decide), h4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            exact hsome _ (by simp)
        have hRI0 : t.RI m rs T m.next kk 0 mA (List.replicate (2 ^ kk) none) := by
          refine ⟨houtA, by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, by simp,
            by rw [← hmA]; exact t.tab_new hz m _ _, by rw [← hmA]; exact slots_new m _ _, ?_,
            fun j b hb => by rw [slot_replicate] at hb; cases hb⟩
          simpa using Ohash.hashOK_empty (Nat.two_pow_pos kk) (t.hvN m)
        let I : Nat → CSubset.Store → Prop := fun i σ => ∃ M T' loc', σ = M.toStore loc' ∧
          t.RI m rs T m.next kk i M T' ∧
          M.al = mA.al ∧ M.ah = mA.ah ∧
          (∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
          (loc'.get? "_e").isSome ∧ (loc'.get? "_h").isSome ∧ (loc'.get? "_j").isSome ∧ (loc'.get? "_it").isSome ∧
          (loc'.get? "_i").isSome
        refine ex_forN_inv (n := S) (by rw [evalIndex_var h7old, hofS]) I ?_
          ⟨mA, _, loc7, rfl, hRI0, rfl, rfl, fun _ _ _ _ _ _ => rfl, h7s "_e" (by simp), h7s "_h" (by simp),
            h7s "_j" (by simp), h7s "_it" (by simp), h7s "_i" (by simp)⟩ ?_
        · -- one old slot
          rintro i σ hi ⟨M, T', loc', rfl, hri, hMal, hMah, hfr', he', hh', hj', hit', hi'⟩
          rw [toStore_setLocal]
          rcases hcase with ⟨rfl, -⟩ | ⟨-, b, hsEb, hTl, htabO, -, hob, hrb, hokO⟩
          · omega
          have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
          have hbN : b ≠ m.next := by
            intro e; subst e
            have := (htabO 0 (by omega)).1
            exact Tpool.root_ne_next hfresh this rfl
          have hold : t.OldT m rs b T m.next := ⟨htabO, hokO, hbN, fun r hr => by
            obtain ⟨hin, -⟩ := hrow r hr; exact hrN r _ (by rw [hin]; rfl)⟩
          have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
              (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? y = loc7.get? y := fun y a b' c' e f => by
            rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
          have hms := t.move_slot (p := p) (c := cl p d) hold hk2 hk30 h2rs (i := i) (by omega) (by omega) hri
            (B := UInt32.ofNat rs.length + 1) (by omega)
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide), h7os, hvb])
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7ns)
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7m)
            (by rw [hl _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7bd)
            (by rw [Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi'; rw [hw]; rfl)
            (by rw [Env.get?_set_ne _ (by decide)]; exact he') (by rw [Env.get?_set_ne _ (by decide)]; exact hh')
            (by rw [Env.get?_set_ne _ (by decide)]; exact hj') (by rw [Env.get?_set_ne _ (by decide)]; exact hit')
          obtain ⟨σ₁, o₁, hx₁, ho₁, M', T'', loc'', hσ, hri', hMal', hMah', hfr'', he'', hh'', hj'', hit''⟩ := hms
          exact ⟨σ₁, o₁, hx₁, ho₁, M', T'', loc'', hσ, hri', hMal'.trans hMal, hMah'.trans hMah,
            (fun y a b' c' e f => by rw [hfr'' y a b' c' e]; exact hl y a b' c' e f),
            he'', hh'', hj'', hit'',
            (by rw [hfr'' _ (by decide) (by decide) (by decide) (by decide), Env.isSome_get?_set]; exact hi')⟩
        · -- free old array, update owner, return `true`
          rintro σ' ⟨M, T', loc', rfl, hri, hMal, hMah, hfr', -, -, -, -, -⟩
          obtain ⟨hout, hnext, hfrM, hlen', htab', hsl', hok', hrows'⟩ := hri
          rw [toStore_setLocal]
          have hl : ∀ y, y ≠ "_e" → y ≠ "_h" → y ≠ "_j" → y ≠ "_it" → y ≠ "_i" →
              (loc'.set "_i" (.u32 (UInt32.ofNat S))).get? y = loc7.get? y := fun y a b' c' e f => by
            rw [Env.get?_set_ne _ f]; exact hfr' y a b' c' e f
          have hlpar := hl "parent" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlold := hl "_old" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlns := hl "_ns" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlnb := hl "_nb" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlos := hl "_os" (by decide) (by decide) (by decide) (by decide) (by decide)
          have hlt0 : evalExpr (M.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S)))) (lt (u32l 0) (rv "_old")) =
              .ok (.bool (decide (0 < S))) := by
            refine (ev_bin_ok (by decide) (by decide) rfl (ev_var (by rw [hlold]; exact h7old)) rfl).trans ?_
            simp [UInt32.lt_iff_toNat_lt, hofS]
          have hokF : HashOK T' rs.length (t.hvN m) rs := by
            rcases hcase with ⟨rfl, -, rfl⟩ | ⟨-, b, -, hTl, -, -, -, -, hokO⟩
            · simpa using hok'
            · rw [← hTl, List.take_length] at hok'
              exact hashOK_perm hok' hokO.perm
          have hsEM : rdP M o t.sE = some vE := by rw [hout.rdP hoN]; exact hvE
          have hsNM : rdP M o t.sN = some (.u32 (UInt32.ofNat S)) := by rw [hout.rdP hoN]; exact hsN
          have hfin : ∀ MF, (MF = M ∨ ∃ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) ∧ o.root ≠ .blk b ∧
              (∀ x ∈ rs, x.root ≠ .blk b) ∧ b ≠ m.next ∧ MF = freeM M b) →
              rdP MF o t.sE = some vE → rdP MF o t.sN = some (.u32 (UInt32.ofNat S)) →
              MF.al = m.al →
              MF.ah = rsvGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
                (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah →
              MF.next = m.next + 1 →
              Ex p (cl p d) [set (t.c.pf "slots") (rv "_ns"), set (t.c.pf "slots_n") (rv "_nb"), ret (bl true)]
                (MF.toStore (loc'.set "_i" (.u32 (UInt32.ofNat S))))
                (fun σ out => ∃ v, outV out = some v ∧ v = .bool true ∧
                  t.Rep σ.toMem o rs ∧
                  rdP σ.toMem o t.sN = some (.u32 (UInt32.ofNat (nextPow2Ge4 (2 * n.toNat)))) ∧
                  rdP σ.toMem o t.sE = some (.ptr ⟨.blk m.next, []⟩) ∧
                  PWrites (t.opW m o (· ∈ rs)) m σ.toMem ∧
                  σ.toMem.Fresh ∧
                  (∀ b', rdP σ.toMem o t.sE = some (.ptr ⟨.blk b', []⟩) →
                    t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
                  σ.toMem.al = m.al ∧
                  σ.toMem.ah = rsvGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
                    (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah ∧
                  σ.toMem.next = m.next + 1) := by
            intro MF hMF hsEF hsNF hMFal hMFah hMFnx
            refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par) hsEF (ev_var (by rw [hlns]; exact h7ns))) ?_
            refine ex_cons (x_set_pq (by rw [hlpar]; exact h7par)
              (by rw [rdP_wrP_fld _ _ (t.sE_ne_sN).symm]; exact hsNF) (ev_var (by rw [hlnb]; exact h7nb))) ?_
            obtain ⟨hrep, hsNf, hsEf, hpwf, hff⟩ := t.grow_final hv hk2 hk30 hfresh rfl hcnt
              (by rw [hsN]; rfl) hsE hrow hkeys hsep hlen hout hnext hfrM hlen' htab' hsl' hokF hrows' hMF
            have half : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).al = m.al := by
              rw [wrP_al_eq, wrP_al_eq]; exact hMFal
            have hahf : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).ah =
                rsvGrowthAh ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩
                  (match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) m.next m.ah := by
              rw [wrP_ah_eq, wrP_ah_eq]; exact hMFah
            have hnxf : (wrP (wrP MF o t.sE (.ptr ⟨.blk m.next, []⟩)) o t.sN (.u32 (UInt32.ofNat (2 ^ kk)))).next = m.next + 1 := by
              rw [wrP_next, wrP_next]; exact hMFnx
            refine ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hrep, ?_, hsEf, hpwf, hff, fun b' hb' => ?_, half, hahf, hnxf⟩
            · rw [hnpEq]; exact hsNf
            · simp only [Store.toMem, Mem.toStore] at hb'
              rw [hsEf] at hb'; cases hb'; exact Or.inr (Nat.le_refl _)
          rcases hcase with ⟨rfl, hsEnull, -⟩ | ⟨⟨j, -, -, hj⟩, b, hsEb, hTl, htabO, hslO, hob, hrb, -⟩
          · refine ex_when hlt0 ?_
            simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
            refine hfin M (Or.inl rfl) hsEM hsNM (hMal.trans hmA_al) ?_ hnext
            rw [hMah, hmA_ah, hsEnull, hnpEq]; rfl
          · have hvb : vE = .ptr ⟨.blk b, []⟩ := by rw [hsEb] at hvE; exact (Option.some.inj hvE).symm
            have hpos : 0 < S := by rw [hj]; exact Nat.two_pow_pos j
            refine ex_when hlt0 ?_
            simp only [hpos, decide_true, if_true, List.cons_append]
            obtain ⟨vs, hvs, -, -⟩ := hslO
            have hbN : b ≠ m.next := by
              intro e; subst e
              exact Tpool.root_ne_next hfresh (P := ⟨.blk m.next, []⟩) (by rw [hvs]; rfl) rfl
            have hbget : M.hp.get? b = some (.arr vs) := by
              rw [← ThashC.readMem_root, hout _ (by simpa using hbN)]; exact hvs
            refine ex_cons (x_free (by rw [hlos, h7os, hvb]) hbget) ?_
            have hkF : ∀ f, rdP (freeM M b) o f = rdP M o f := fun f => readMem_free_ne (by simpa [fldPath] using hob)
            refine hfin (freeM M b) (Or.inr ⟨b, hsEb, hob, hrb, hbN, rfl⟩)
              (by rw [hkF]; exact hsEM) (by rw [hkF]; exact hsNM)
              (hMal.trans hmA_al) ?_ hnext
            simp only [freeM, hMah, hmA_ah, hsEb, hnpEq, rsvGrowthAh])
      exact ⟨m', hc, hP⟩

/-- **`AbsReserveMaybe(o, n)`**, `n ≤ 2^29`: non-trapping `AbsReserve(o, n)` for
an open-addressing `Thash`. When `slots_n < 2·n` and the allocator refuses the
slot array, it returns `false` with the index and memory unchanged (and the
refusal recorded in `ah`). Otherwise it returns `true`, the memory holds the
same set with at least `2·n` slots (and never fewer than before), unchanged
when there were already enough slots, and only the owner's fields and the old
array are written. -/
theorem absReserveMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c)) (hz : t.SlotZero p)
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh) (n : UInt32)
    (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ nb', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) =
        .ok ({ m with ah := .refuse ⟨.strct (Ohash.slotS t.c), some nb'⟩ :: m.ah }, some (.bool false)) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * n.toNat) ∨
    ∃ m', callAt p d m (t.c.fn "AbsReserveMaybe") (argsV t.c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o rs ∧
      (∃ S, rdP m' o t.sN = some (.u32 (UInt32.ofNat S)) ∧ 2 * n.toNat ≤ S ∧ S ≤ 2 ^ 30 ∧
        ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat ≤ S) ∧
      PWrites (t.opW m o (· ∈ rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * n.toNat ≤ S0.toNat → m' = m := by
  have hr0 := hr
  obtain ⟨S, _, hsN, _, hcase, -⟩ := hr
  have hS30 : S ≤ 2 ^ 30 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · omega
    · exact Nat.pow_le_pow_right (by decide) hj
  have hSeven : S = 2 * (S / 2) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, -, rfl⟩, -⟩
    · rfl
    · cases j with
      | zero => omega
      | succ j' => rw [Nat.pow_succ]; omega
  have hofS : (UInt32.ofNat S).toNat = S := toNat_ofNat_lt (by omega)
  have hS0 : ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat = S := fun S0 h0 => by
    rw [hsN] at h0; injection h0 with h0; injection h0 with h0; rw [← h0, hofS]
  have hex := t.absReserveMaybe_exact hv hlk hz hown hr0 hfresh n hn d
  dsimp only at hex
  rw [show (match rdP m o t.sN with | some (.u32 x) => x.toNat / 2 | _ => 0) = S / 2 by simp [hsN, hofS]] at hex
  by_cases hle : n.toNat ≤ S / 2
  · right
    refine ⟨m, hex.1 hle, hr0, ⟨S, hsN, by omega, hS30, fun S0 h0 => by rw [hS0 S0 h0]; exact Nat.le_refl _⟩,
      PWrites.refl _ _, hfresh, fun b' hb' => Or.inl ⟨b', hb', rfl⟩, fun _ _ _ => rfl⟩
  · have hgrowCap : S / 2 < n.toNat := by omega
    cases hgr : m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some (nextPow2Ge4 (2 * n.toNat))⟩ with
    | false =>
      left
      exact ⟨nextPow2Ge4 (2 * n.toNat), (hex.2 hgrowCap).1 hgr, hgr,
        fun S0 h0 => by rw [hS0 S0 h0]; omega⟩
    | true =>
      right
      obtain ⟨m', hc, hrep', hsN', _, hpw', hfr', hblk', -⟩ := (hex.2 hgrowCap).2 hgr
      have hge := nextPow2Ge4_ge (n := 2 * n.toNat) (by omega)
      have hle30 := nextPow2Ge4_le_30 (n := 2 * n.toNat) (by omega)
      exact ⟨m', hc, hrep', ⟨nextPow2Ge4 (2 * n.toNat), hsN', hge, hle30,
        fun S0 h0 => by rw [hS0 S0 h0]; omega⟩, hpw', hfr', hblk',
        fun S0 h0 hle0 => absurd hgrowCap (by have := hS0 S0 h0; omega)⟩

/-- **`Release(o)`** on an empty open-addressing `Thash` (`rs = []`): frees the
slot array if allocated (`slots_n > 0`) and resets `slots = NULL`, `slots_n = 0`
(leaving `n = 0`, identical to start). A no-op when unallocated. Preserves
`m.al`, `m.next`, and `m.Fresh`; records `.free ob` on `m.ah` iff allocated. -/
theorem release_spec (_hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "Release") = .ok (Ohash.releaseDef t.c))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o []) (hfresh : m.Fresh) (d : Nat) :
    let obOpt := match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none
    ∃ m', callAt p d m (t.c.fn "Release") (argsV t.c o) = .ok (m', none) ∧
      t.Rep m' o [] ∧
      rdP m' o t.sE = some .null ∧ rdP m' o t.sN = some (.u32 (UInt32.ofNat 0)) ∧
      rdP m' o t.cnt = some (.u32 (UInt32.ofNat 0)) ∧
      PWrites (t.opW m o (· ∈ [])) m m' ∧ m'.Fresh ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = obOpt.elim m.ah (fun ob => .free ob :: m.ah) := by
  have hg := t.rep_glob hr hown
  obtain ⟨S, T, hsN, hcnt, hcase, -, -, hsep, hlen⟩ := id hr
  let relLs : List LocalDef := [u32L "_old", Ohash.slotsL t.c "_os"]
  let relSS : List Stmt :=
    [ set (lv "_old") (t.c.rpf "slots_n")
    , when (lt (u32l 0) (rv "_old"))
      [ set (lv "_os") (t.c.rpf "slots")
      , .free "_os" (Ohash.arrTy t.c)
      , set (t.c.pf "slots") (.null (Ohash.arrTy t.c))
      , set (t.c.pf "slots_n") (u32l 0) ] ]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Release") (ps := []) (r := none)
    (ls := relLs) (body := relSS) rfl (by
      intro ld hld
      simp only [relLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := []) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV t.c o [] [] relLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [relLs, Ohash.slotsL]; oh_get hown
  have hold0 : (loc0.get? "_old").isSome := by
    rw [← hloc]; simp only [relLs, Ohash.slotsL]; oh_get hown
  have hos0 : (loc0.get? "_os").isSome := by
    rw [← hloc]; simp only [relLs, Ohash.slotsL]; oh_get hown
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hold0
  have hx1 := x_set_var (p := p) (c := cl p d) (m := m) hw0 (ev_pq hpar hsN)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat S)) = loc1 at hx1
  have h1par : loc1.get? "parent" = some (.ptr o) := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hpar
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat S)) := by
    rw [← hl1, Env.get?_set_self, hw0]; rfl
  have h1os : (loc1.get? "_os").isSome := by
    rw [← hl1, Env.get?_set_ne _ (by decide)]; exact hos0
  rcases hcase with ⟨rfl, hsEnull, -⟩ | ⟨⟨j, -, hj30, rfl⟩, b, hsEb, -, -, hslO, hob, -⟩
  · -- unallocated (`S = 0`): no-op
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool false) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp
    obtain ⟨m', hc, hm'⟩ := callAt_none (P := fun m' => m' = m) hlk hfr rfl (by
      refine ex_cons hx1 (ex_when h0lt ?_)
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_nil ⟨rfl, rfl⟩)
    subst hm'
    exact ⟨m', hc, hr, hsEnull, hsN, hcnt, PWrites.refl _ _, hfresh, rfl, rfl, by simp [hsEnull]⟩
  · -- allocated (`S = 2^j > 0`): free `b`, set `slots = NULL`, `slots_n = 0`
    have hpowLe : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hofS : (UInt32.ofNat (2 ^ j)).toNat = 2 ^ j := toNat_ofNat_lt (by omega)
    have h0lt : evalExpr (m.toStore loc1) (lt (u32l 0) (rv "_old")) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h1old) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, hofS, hpos]
    obtain ⟨wos, hwos⟩ := Option.isSome_iff_exists.mp h1os
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hwos (ev_pq h1par hsEb)
    generalize hl2 : loc1.set "_os" (.ptr ⟨.blk b, []⟩) = loc2 at hx2
    have h2par : loc2.get? "parent" = some (.ptr o) := by
      rw [← hl2, Env.get?_set_ne _ (by decide)]; exact h1par
    have h2os : loc2.get? "_os" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl2, Env.get?_set_self, hwos]; rfl
    obtain ⟨vs, hvs, -, -⟩ := hslO
    have hbget : m.hp.get? b = some (.arr vs) := by
      rw [← ThashC.readMem_root]; exact hvs
    have hfree : execAt p (cl p d) (.free "_os" (Ohash.arrTy t.c)) (m.toStore loc2) =
        .ok ((freeM m b).toStore loc2, .normal) := x_free h2os hbget
    have hkF : ∀ f, rdP (freeM m b) o f = rdP m o f := fun f =>
      readMem_free_ne (by simpa [fldPath] using hob)
    let m1 := freeM m b
    let m2 := wrP m1 o t.sE .null
    let m3 := wrP m2 o t.sN (.u32 (UInt32.ofNat 0))
    have hsE1 : rdP m1 o t.sE = some (.ptr ⟨.blk b, []⟩) := by rw [hkF]; exact hsEb
    have hsN1 : rdP m1 o t.sN = some (.u32 (UInt32.ofNat (2 ^ j))) := by rw [hkF]; exact hsN
    have hcnt1 : rdP m1 o t.cnt = some (.u32 (UInt32.ofNat 0)) := by rw [hkF]; exact hcnt
    have hcnt_sE : t.cnt ≠ t.sE := Tary.pfN_ne (by decide)
    have hcnt_sN : t.cnt ≠ t.sN := Tary.pfN_ne (by decide)
    have hsN2 : rdP m2 o t.sN = some (.u32 (UInt32.ofNat (2 ^ j))) := by
      rw [rdP_wrP_fld _ _ t.sE_ne_sN.symm]; exact hsN1
    have hsE3 : rdP m3 o t.sE = some .null := by
      rw [rdP_wrP_fld _ _ t.sE_ne_sN]; exact rdP_wrP_self (by rw [hsE1]; rfl) _
    have hsN3 : rdP m3 o t.sN = some (.u32 (UInt32.ofNat 0)) :=
      rdP_wrP_self (by rw [hsN2]; rfl) _
    have hcnt3 : rdP m3 o t.cnt = some (.u32 (UInt32.ofNat 0)) := by
      rw [rdP_wrP_fld _ _ hcnt_sN, rdP_wrP_fld _ _ hcnt_sE]; exact hcnt1
    have hRep3 : t.Rep m3 o [] :=
      ⟨0, [], hsN3, hcnt3, Or.inl ⟨rfl, hsE3, rfl⟩, (fun _ h => by cases h), List.Pairwise.nil, hsep, hlen⟩
    have hpw1 : PWrites (t.opW m o (· ∈ [])) m m1 :=
      ThashC.PWrites.free (PWrites.refl _ _) (Or.inr (Or.inr ⟨b, hsEb, rfl⟩))
    have hpw2 : PWrites (t.opW m o (· ∈ [])) m m2 :=
      hpw1.wrP (Or.inl ⟨t.sE, by simp [parFields], rfl⟩) _
    have hpw3 : PWrites (t.opW m o (· ∈ [])) m m3 :=
      hpw2.wrP (Or.inl ⟨t.sN, by simp [parFields], rfl⟩) _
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
      refine ex_cons hx2 (ex_cons hfree (ex_cons (x_set_pq h2par hsE1 rfl)
        (ex_cons (x_set_pq h2par hsN2 rfl) (ex_nil ⟨rfl, rfl⟩)))))
    rw [hm'] at hc
    exact ⟨m3, hc, hRep3, hsE3, hsN3, hcnt3, hpw3, hfr3, hal3, hnx3, by simp [hsEb, hah3]⟩

end Oh

end Amcc.Gen.OhashC
