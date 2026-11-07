import Amcc.Gen.TaryAllocN

/-!
# `Tary`: `AllocNAt` and `AllocAt` (card `tary-rest`)

`AllocNAt(k, at)` checks `at ≤ n` (else trap `trapBadIndex`), calls
`AllocN(k)` (`k` cleared rows at the end), then, when `k > 0`, moves rows
`at … n-1` up by `k`, last first (`shU`), and clears rows `at … at+k-1`
(`clr`): the rows are `es.take at ++ replicate k zrow ++ es.drop at`. It
returns `Find(at)`. `AllocAt(at)` is `AllocNAt(1, at)`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Lary (get_set_self' u32_sub u32_add u32_lt u32_le)
open Amcc.Gen.BheapC (pw_trans_fresh)

variable {c : FieldCtx} {structs : List StructDef}

/-! ## The lists -/

def shU {α : Type} [Inhabited α] (L : List α) (N k t : Nat) : List α :=
  (List.range L.length).map (fun j => if N + k - t ≤ j ∧ j < N + k then L[j - k]?.getD default else L[j]?.getD default)

def clr {α : Type} [Inhabited α] (L : List α) (z : α) (a t : Nat) : List α :=
  (List.range L.length).map (fun j => if a ≤ j ∧ j < a + t then z else L[j]?.getD default)

theorem shU_length {α : Type} [Inhabited α] (L : List α) (N k t : Nat) : (shU L N k t).length = L.length := by
  simp [shU]

theorem clr_length {α : Type} [Inhabited α] (L : List α) (z : α) (a t : Nat) : (clr L z a t).length = L.length := by
  simp [clr]

theorem shU_getElem {α : Type} [Inhabited α] (L : List α) (N k t j : Nat) (h : j < (shU L N k t).length) :
    (shU L N k t)[j] = if N + k - t ≤ j ∧ j < N + k then L[j - k]?.getD default else L[j]?.getD default := by
  simp [shU]

theorem clr_getElem {α : Type} [Inhabited α] (L : List α) (z : α) (a t j : Nat) (h : j < (clr L z a t).length) :
    (clr L z a t)[j] = if a ≤ j ∧ j < a + t then z else L[j]?.getD default := by
  simp [clr]

theorem shU_zero {α : Type} [Inhabited α] (L : List α) (N k : Nat) (h : L.length = N + k) : shU L N k 0 = L := by
  apply List.ext_getElem (shU_length _ _ _ _)
  intro j h1 h2
  rw [shU_getElem]; simp [h2]; omega

theorem shU_step {α : Type} [Inhabited α] (L : List α) (N k t : Nat) (hL : L.length = N + k) (hk : 0 < k)
    (ht : t < N) :
    (shU L N k t).set (N - 1 - t + k) ((shU L N k t)[N - 1 - t]'(by rw [shU_length]; omega)) = shU L N k (t + 1) := by
  apply List.ext_getElem (by simp [shU_length])
  intro j h1 h2
  simp only [List.getElem_set, shU_getElem]
  rw [shU_length] at h2
  split
  · subst_vars
    rw [if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  · split <;> split <;> first | rfl | omega

theorem clr_zero {α : Type} [Inhabited α] (L : List α) (z : α) (a : Nat) : clr L z a 0 = L := by
  apply List.ext_getElem (clr_length _ _ _ _)
  intro j h1 h2
  rw [clr_getElem]; simp [h2]; omega

theorem clr_step {α : Type} [Inhabited α] (L : List α) (z : α) (a t : Nat) :
    (clr L z a t).set (a + t) z = clr L z a (t + 1) := by
  apply List.ext_getElem (by simp [clr_length])
  intro j h1 h2
  simp only [List.getElem_set, clr_getElem]
  split
  · subst_vars; rw [if_pos (by omega)]
  · split <;> split <;> first | rfl | omega

theorem shift_final {α : Type} [Inhabited α] (es : List α) (z : α) (k a : Nat) (ha : a ≤ es.length) :
    clr (shU (es ++ List.replicate k z) es.length k (es.length - a)) z a k =
      es.take a ++ List.replicate k z ++ es.drop a := by
  apply List.ext_getElem (by simp [clr_length, shU_length]; omega)
  intro j h1 h2
  rw [clr_length, shU_length] at h1
  simp only [List.length_append, List.length_replicate] at h1
  simp only [clr_getElem]
  rw [List.getElem?_eq_getElem (by rw [shU_length]; simp; omega), Option.getD_some, shU_getElem]
  by_cases hj : j < a
  · rw [if_neg (by omega), if_neg (by omega), List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_append_left (by omega), List.getElem_take]
  · by_cases hj2 : j < a + k
    · rw [if_pos (by omega), List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    · rw [if_neg (by omega), if_pos (by omega), List.getElem_append_right (by simp; omega)]
      rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_append_left (by omega), List.getElem_drop]
      congr 1; simp; omega


/-! ## `AllocNAt` -/

theorem find_at {B : Option Nat} {n k a : Nat} (ha : a ≤ n) :
    (if a < n + k then atV B a else Value.null) = (if k = 0 ∧ a = n then .null else atV B a) := by
  by_cases h : k = 0 ∧ a = n
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-- **`AllocNAt(k, at)`**, `|es| + k ≤ 2^29`: a trap when `at > |es|`, or
when growth is needed and refused; otherwise `k` cleared rows inserted
before row `at`, `Find(at)` returned (`NULL` only when nothing follows it);
writes in `opW c m o`, any new block fresh. -/
theorem allocNAt_spec {p : Program} (hlk : lookupFun p (c.fn "AllocNAt") = .ok (allocNAtDef c structs))
    (hlkN : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (k a : UInt32)
    (hk : es.length + k.toNat ≤ 2 ^ 29) (d : Nat) :
    (es.length < a.toNat ∧ ∃ kt, callAt p (d + 4) m (c.fn "AllocNAt") (argsV c o ++ [.u32 k, .u32 a]) =
      .error (.trap kt)) ∨
    (a.toNat ≤ es.length ∧ ∃ kt nm, callAt p (d + 4) m (c.fn "AllocNAt") (argsV c o ++ [.u32 k, .u32 a]) =
      .error (.trap kt) ∧ m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + k.toNat) ∨
    (a.toNat ≤ es.length ∧ ∃ m' B' mx', callAt p (d + 4) m (c.fn "AllocNAt") (argsV c o ++ [.u32 k, .u32 a]) =
        .ok (m', some (if k.toNat = 0 ∧ a.toNat = es.length then .null else atV B' a.toNat)) ∧
      RepB c structs m' o B' mx' (es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat) ∧
      mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b')) := by
  have hfr := frame_fnPV (ps := [("n_elems", .scalar .u32), ("at", .scalar .u32)]) (vs := [.u32 k, .u32 a])
    (ls := [u32L "_n", u32L "_cnt", u32L "_t", u32L "_s", u32L "_d", ptrL "_r" c.elem, arrL c "_a"])
    (op := "AllocNAt") (r := some c.eT)
    (body := [ set (lv "_n") (c.rpf "n")
      , when (lt (rv "_n") (rv "at")) [.trap trapBadIndex]
      , callTo "_r" (c.fn "AllocN") (c.args ++ [rv "n_elems"])
      , when (lt (u32l 0) (rv "n_elems"))
        [ set (lv "_a") (c.rpf "elems")
        , set (lv "_cnt") (sub (rv "_n") (rv "at"))
        , .forN "_t" (.var "_cnt") (blk (shiftBody c structs))
        , .forN "_t" (.var "n_elems") (blk (clearBody c structs)) ]
      , callTo "_r" (c.fn "Find") (c.args ++ [rv "at"])
      , ret (rv "_r") ])
    hown (hr.glob hown) rfl (by simp [u32L, ptrL, arrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("n_elems", .scalar .u32), ("at", .scalar .u32)] [.u32 k, .u32 a]
    [u32L "_n", u32L "_cnt", u32L "_t", u32L "_s", u32L "_d", ptrL "_r" c.elem, arrL c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hav : loc0.get? "at" = some (.u32 a) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_n", "_cnt", "_t", "_s", "_d", "_r", "_a"], (loc0.get? y).isSome := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hlen := hr.len32
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p (d + 4)) hv0 (ev_pq hpar hr.n)
  generalize hl1 : loc0.set "_n" (.u32 (UInt32.ofNat es.length)) = loc1 at hx1
  have g1 : ∀ y, y ≠ "_n" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by
    rw [← hl1]; exact get_set_self' (hsome "_n" (by simp))
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [g1 _ (by decide)]; exact hpar
  have hbad : evalExpr (m.toStore loc1) (lt (rv "_n") (rv "at")) = .ok (.bool (decide (es.length < a.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1n) (ev_var (by rw [g1 _ (by decide)]; exact hav)) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hlen]
  by_cases hb : es.length < a.toNat
  · left
    refine ⟨hb, callAt_tp hlk hfr rfl (tp_cons hx1 (tp_when hbad ?_))⟩
    simp only [hb, decide_true, if_true, List.cons_append]
    exact tp_head rfl
  have hat : a.toNat ≤ es.length := by omega
  have hargsN : (c.args ++ [rv "n_elems"]).mapM (evalExpr (m.toStore loc1)) = .ok (argsV c o ++ [.u32 k]) :=
    args_eval_e (c := c) hpar1 (ev_var (by rw [g1 _ (by decide)]; exact hkv))
  have hnb : decide (es.length < a.toNat) = false := by simp; omega
  rcases allocN_spec hlkN hlkAl hlkR hlkA hlkF hz hown hr hfresh k hk d with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hmx1, hpw1, hfr1, hnew⟩
  · right; left
    refine ⟨hat, ?_⟩
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_cons hx1 (tp_when hbad (by
      simp only [hnb, Bool.false_eq_true, if_false, List.nil_append]; exact tp_call hargsN hc)))
    exact ⟨kt', nm, hc', hgr, hlt⟩
  right; right
  refine ⟨hat, ?_⟩
  -- what every path ends with: `Find(at)`, returned
  have hl1k : (es ++ List.replicate k.toNat (zrow c structs)).length = es.length + k.toNat := by simp
  have hfinL : (es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat).length =
      es.length + k.toNat := by simp; omega
  have fin : ∀ mF lF, RepB c structs mF o B1 mx1
        (es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat) →
      PWrites (opW c m1 o) m1 mF → mF.Fresh → lF.get? "parent" = some (.ptr o) → lF.get? "at" = some (.u32 a) →
      (lF.get? "_r").isSome →
      Ex p (cl p (d + 3 + 1)) [callTo "_r" (c.fn "Find") (c.args ++ [rv "at"]), ret (rv "_r")] (mF.toStore lF)
        (fun σ out => ∃ v, outV out = some v ∧
          (v = (if k.toNat = 0 ∧ a.toNat = es.length then .null else atV B1 a.toNat) ∧
          RepB c structs σ.toMem o B1 mx1 (es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat) ∧
          PWrites (opW c m1 o) m1 σ.toMem ∧ σ.toMem.Fresh)) := by
    intro mF lF hrF hpwF hfF hpF haF hrrF
    have hF := find_spec hlkF hown hrF a (d + 3)
    rw [hfinL] at hF
    refine ex_call_to hrrF (args_eval_e (c := c) hpF (ev_var haF)) hF ?_
    refine ex_ret (x_ret_some (ev_var (get_set_self' hrrF))) ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · exact find_at hat
    · rw [Mem.toStore_toMem]; exact hrF
    · rw [Mem.toStore_toMem]; exact hpwF
    · rw [Mem.toStore_toMem]; exact hfF
  obtain ⟨mf, vf, hcall, hvf, hRf, hpwf, hff⟩ := callAt_some (P := fun mf vf =>
      vf = (if k.toNat = 0 ∧ a.toNat = es.length then .null else atV B1 a.toNat) ∧
      RepB c structs mf o B1 mx1 (es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat) ∧
      PWrites (opW c m1 o) m1 mf ∧ mf.Fresh) hlk hfr rfl (by
    refine ex_cons hx1 (ex_when hbad ?_)
    simp only [hnb, Bool.false_eq_true, if_false, List.nil_append]
    refine ex_call_to (by rw [g1 _ (by decide)]; exact hsome "_r" (by simp)) hargsN hc ?_
    generalize hl2 : loc1.set "_r" (if k.toNat = 0 then Value.null else atV B1 es.length) = loc2
    have g2 : ∀ y, y ≠ "_r" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2r : (loc2.get? "_r").isSome := by
      rw [← hl2, get_set_self' (by rw [g1 _ (by decide)]; exact hsome "_r" (by simp))]; rfl
    have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [g2 _ (by decide)]; exact hpar1
    have hat2 : loc2.get? "at" = some (.u32 a) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact hav
    have hk2 : loc2.get? "n_elems" = some (.u32 k) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact hkv
    have hpos : evalExpr (m1.toStore loc2) (lt (u32l 0) (rv "n_elems")) = .ok (.bool (decide (0 < k.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) rfl (ev_var hk2) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt]
    refine ex_when hpos ?_
    by_cases hk0 : k.toNat = 0
    · simp only [show decide (0 < k.toNat) = false by simp [hk0], Bool.false_eq_true, if_false, List.nil_append]
      refine fin m1 loc2 ?_ (PWrites.refl _ m1) hfr1 hpar2 hat2 h2r
      have e : es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat =
          es ++ List.replicate k.toNat (zrow c structs) := by
        rw [hk0, List.replicate_zero, List.append_nil, List.append_nil, List.take_append_drop]
      rw [e]; exact hr1
    have hkp : 0 < k.toNat := by omega
    simp only [hkp, decide_true, if_true, List.cons_append, List.nil_append]
    obtain ⟨b, hB1⟩ := hr1.some_of_lt (i := es.length) (by rw [hl1k]; omega)
    subst hB1
    refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
      (ev_pq hpar2 (rd_elems hr1 rfl)) ?_
    generalize hl3 : loc2.set "_a" (.ptr ⟨.blk b, []⟩) = loc3
    have g3 : ∀ y, y ≠ "_a" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have h3a : loc3.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl3]; exact get_set_self' (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
    have hcnt : evalExpr (m1.toStore loc3) (sub (rv "_n") (rv "at")) = .ok (.u32 (UInt32.ofNat (es.length - a.toNat))) := by
      have a1 : loc3.get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by
        rw [g3 _ (by decide), g2 _ (by decide)]; exact h1n
      have a2 : loc3.get? "at" = some (.u32 a) := by rw [g3 _ (by decide)]; exact hat2
      refine ev_bin_ok (by decide) (by decide) (ev_var a1) (ev_var a2) ?_
      show Except.ok (Value.u32 (UInt32.ofNat es.length - a)) = _
      have e2 := u32_sub (a := es.length) (b := a.toNat) hat (by omega)
      rw [UInt32.ofNat_toNat] at e2
      rw [e2]
    refine s_var (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_cnt" (by simp)) hcnt ?_
    generalize hl4 : loc3.set "_cnt" (.u32 (UInt32.ofNat (es.length - a.toNat))) = loc4
    have g4 : ∀ y, y ≠ "_cnt" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4c : loc4.get? "_cnt" = some (.u32 (UInt32.ofNat (es.length - a.toNat))) := by
      rw [← hl4]; exact get_set_self' (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_cnt" (by simp))
    have h4a : loc4.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [g4 _ (by decide)]; exact h3a
    have h4n : loc4.get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by
      rw [g4 _ (by decide), g3 _ (by decide), g2 _ (by decide)]; exact h1n
    have h4k : loc4.get? "n_elems" = some (.u32 k) := by rw [g4 _ (by decide), g3 _ (by decide)]; exact hk2
    have h4at : loc4.get? "at" = some (.u32 a) := by rw [g4 _ (by decide), g3 _ (by decide)]; exact hat2
    have h4p : loc4.get? "parent" = some (.ptr o) := by rw [g4 _ (by decide), g3 _ (by decide)]; exact hpar2
    have h4r : (loc4.get? "_r").isSome := by rw [g4 _ (by decide), g3 _ (by decide)]; exact h2r
    have h4s : ∀ y ∈ ["_t", "_s", "_d"], (loc4.get? y).isSome := by
      intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;>
        (rw [g4 _ (by decide), g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome _ (by simp))
    have hblk : opW c m1 o ⟨.blk b, []⟩ := opW_blk hr1 rfl
    have hNk : es.length + k.toNat < 2 ^ 32 := by omega
    -- the shift
    let L := es ++ List.replicate k.toNat (zrow c structs)
    let I1 (t : Nat) (σ : CSubset.Store) : Prop :=
      ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o (some b) mx1 (shU L es.length k.toNat t) ∧
        PWrites (opW c m1 o) m1 mt ∧ mt.Fresh ∧ (∀ y, y ≠ "_t" → y ≠ "_s" → y ≠ "_d" → lE.get? y = loc4.get? y) ∧
        (lE.get? "_s").isSome ∧ (lE.get? "_d").isSome ∧ (lE.get? "_t").isSome
    refine ex_forN_inv (n := es.length - a.toNat)
      (by simp [evalIndex, Store.getLocal, Mem.toStore, h4c, u32_toNat (show es.length - a.toNat < 2 ^ 32 by omega)])
      I1 ?_ ?_ ?_
    · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hs, hd, htt⟩
      rw [toStore_setLocal]
      have hlenT : (shU L es.length k.toNat t).length = es.length + k.toNat := by rw [shU_length]; simp [L]
      show Ex _ _ ([set (lv "_s") (sub (sub (rv "_n") (rv "_t")) (u32l 1)), set (lv "_d") (add (rv "_s") (rv "n_elems"))]
        ++ copyAt structs (at_ "_a" "_d") (at_ "_a" "_s") (.strct c.elem)) _ _
      simp only [List.cons_append, List.nil_append]
      have hnL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by
        rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4n
      have htL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_t" = some (.u32 (UInt32.ofNat t)) := get_set_self' htt
      have hS : evalExpr (mt.toStore (lE.set "_t" (.u32 (UInt32.ofNat t)))) (sub (sub (rv "_n") (rv "_t")) (u32l 1)) =
          .ok (.u32 (UInt32.ofNat (es.length - 1 - t))) := by
        have e1 := ev_bin_ok (m := mt) (o := .sub) (by decide) (by decide) (ev_var hnL) (ev_var htL) rfl
        refine ev_bin_ok (by decide) (by decide) e1 rfl ?_
        show Except.ok (Value.u32 (UInt32.ofNat es.length - UInt32.ofNat t - Nat.toUInt32 1)) = _
        rw [u32_sub (by omega) (by omega), show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_sub (by omega) (by omega)]
        congr 3; omega
      refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hs) hS ?_
      generalize hm1 : (lE.set "_t" (.u32 (UInt32.ofNat t))).set "_s" (.u32 (UInt32.ofNat (es.length - 1 - t))) = l1
      have hsL : l1.get? "_s" = some (.u32 (UInt32.ofNat (es.length - 1 - t))) := by
        rw [← hm1]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hs)
      have hkL : l1.get? "n_elems" = some (.u32 k) := by
        rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide),
          hlE _ (by decide) (by decide) (by decide)]; exact h4k
      have hD : evalExpr (mt.toStore l1) (add (rv "_s") (rv "n_elems")) =
          .ok (.u32 (UInt32.ofNat (es.length - 1 - t + k.toNat))) := by
        refine ev_bin_ok (by decide) (by decide) (ev_var hsL) (ev_var hkL) ?_
        show Except.ok (Value.u32 (UInt32.ofNat (es.length - 1 - t) + k)) = _
        have e2 := u32_add (a := es.length - 1 - t) (b := k.toNat) (by omega)
        rw [UInt32.ofNat_toNat] at e2
        rw [e2]
      refine s_var (by rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hd) hD ?_
      generalize hm2 : l1.set "_d" (.u32 (UInt32.ofNat (es.length - 1 - t + k.toNat))) = l2
      have g12 : ∀ y, y ≠ "_t" → y ≠ "_s" → y ≠ "_d" → l2.get? y = lE.get? y := fun y a1 a2 a3 => by
        rw [← hm2, ← hm1, Env.get?_set_ne _ a3, Env.get?_set_ne _ a2, Env.get?_set_ne _ a1]
      have haL : l2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
        rw [g12 _ (by decide) (by decide) (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4a
      have hsL2 : l2.get? "_s" = some (.u32 (UInt32.ofNat (es.length - 1 - t))) := by
        rw [← hm2, Env.get?_set_ne _ (by decide)]; exact hsL
      have hdL2 : l2.get? "_d" = some (.u32 (UInt32.ofNat (es.length - 1 - t + k.toNat))) := by
        rw [← hm2]; exact get_set_self' (by rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hd)
      have hxS := (hrt.arr b rfl).1 (es.length - 1 - t) (by have := hrt.le; omega)
      rw [← List.append_nil (copyAt structs _ _ _)]
      refine copy_row hz.1 hrt (d := es.length - 1 - t + k.toNat) (by omega) (resolve_at_n (by omega) haL hdL2)
        (resolve_at_n (by omega) haL hsL2) (fun s u => elem_disj (by omega) u s) (fun w hw => hxS.2 w hw)
        (fun m' hr' hpw' hf' _ => ex_nil ⟨rfl, m', l2, rfl, ?_, ?_, hf' hft, fun y a1 a2 a3 => by
          rw [g12 y a1 a2 a3]; exact hlE y a1 a2 a3, by rw [hsL2]; rfl, by rw [hdL2]; rfl, by
            rw [← hm2, ← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), htL]; rfl⟩)
      · rw [hrt.rows b rfl (es.length - 1 - t) (by omega)] at hr'
        rw [← shU_step L es.length k.toNat t (by simp [L]) hkp (by omega)]
        exact hr'
      · exact hpwt.trans ((PWrites.rowW_blk hpw').mono (fun w e => e ▸ hblk))
    · refine ⟨m1, loc4, rfl, by rw [shU_zero _ _ _ (by simp [L])]; exact hr1, PWrites.refl _ m1, hfr1,
        fun y _ _ _ => rfl, h4s _ (by simp), h4s _ (by simp), h4s _ (by simp)⟩
    · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, -, hd, htt⟩
      rw [toStore_setLocal]
      -- the clearing
      generalize hS0 : shU L es.length k.toNat (es.length - a.toNat) = S0 at hrt
      have hS0l : S0.length = es.length + k.toNat := by rw [← hS0, shU_length]; simp [L]
      generalize hlT : lE.set "_t" (.u32 (UInt32.ofNat (es.length - a.toNat))) = lT
      have gT : ∀ y, y ≠ "_t" → y ≠ "_s" → y ≠ "_d" → lT.get? y = loc4.get? y := fun y a1 a2 a3 => by
        rw [← hlT, Env.get?_set_ne _ a1]; exact hlE y a1 a2 a3
      let I2 (t : Nat) (σ : CSubset.Store) : Prop :=
        ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o (some b) mx1 (clr S0 (zrow c structs) a.toNat t) ∧
          PWrites (opW c m1 o) m1 mt ∧ mt.Fresh ∧ (∀ y, y ≠ "_t" → y ≠ "_s" → y ≠ "_d" → lE.get? y = loc4.get? y) ∧
          (lE.get? "_d").isSome ∧ (lE.get? "_t").isSome
      have hkT : lT.get? "n_elems" = some (.u32 k) := by rw [gT _ (by decide) (by decide) (by decide)]; exact h4k
      refine ex_forN_inv (n := k.toNat) (by simp [evalIndex, Store.getLocal, Mem.toStore, hkT])
        I2 ?_ ?_ ?_
      · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hd, htt⟩
        rw [toStore_setLocal]
        show Ex _ _ ([set (lv "_d") (add (rv "at") (rv "_t"))] ++ zeroAt structs (at_ "_a" "_d") (.strct c.elem)) _ _
        simp only [List.cons_append, List.nil_append]
        have haL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "at" = some (.u32 a) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4at
        have htL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_t" = some (.u32 (UInt32.ofNat t)) := get_set_self' htt
        have hD : evalExpr (mt.toStore (lE.set "_t" (.u32 (UInt32.ofNat t)))) (add (rv "at") (rv "_t")) =
            .ok (.u32 (UInt32.ofNat (a.toNat + t))) := by
          refine ev_bin_ok (by decide) (by decide) (ev_var haL) (ev_var htL) ?_
          show Except.ok (Value.u32 (a + UInt32.ofNat t)) = _
          have e2 := u32_add (a := a.toNat) (b := t) (by omega)
          rw [UInt32.ofNat_toNat] at e2
          rw [e2]
        refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hd) hD ?_
        generalize hm1 : (lE.set "_t" (.u32 (UInt32.ofNat t))).set "_d" (.u32 (UInt32.ofNat (a.toNat + t))) = l1
        have hdL : l1.get? "_d" = some (.u32 (UInt32.ofNat (a.toNat + t))) := by
          rw [← hm1]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hd)
        have haL1 : l1.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
          rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide),
            hlE _ (by decide) (by decide) (by decide)]; exact h4a
        rw [← List.append_nil (zeroAt structs _ _)]
        refine zero_row hz.1 hrt (d := a.toNat + t) (by rw [clr_length]; omega) (resolve_at_n (by omega) haL1 hdL)
          (fun m' hr' hpw' hf' _ => ex_nil ⟨rfl, m', l1, rfl, ?_, ?_, hf' hft, fun y a1 a2 a3 => ?_, by rw [hdL]; rfl,
            by rw [← hm1, Env.get?_set_ne _ (by decide), htL]; rfl⟩)
        · rw [clr_step] at hr'; exact hr'
        · exact hpwt.trans ((PWrites.rowW_blk hpw').mono (fun w e => e ▸ hblk))
        · rw [← hm1, Env.get?_set_ne _ a3, Env.get?_set_ne _ a1]; exact hlE y a1 a2 a3
      · refine ⟨mt, lT, rfl, by rw [clr_zero]; exact hrt, hpwt, hft, gT, ?_, ?_⟩
        · rw [← hlT, Env.get?_set_ne _ (by decide)]; exact hd
        · rw [← hlT, get_set_self' htt]; rfl
      · rintro σ'' ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, -, -⟩
        rw [toStore_setLocal]
        have hfinal : clr S0 (zrow c structs) a.toNat k.toNat =
            es.take a.toNat ++ List.replicate k.toNat (zrow c structs) ++ es.drop a.toNat := by
          rw [← hS0]; exact shift_final es (zrow c structs) k.toNat a.toNat hat
        rw [hfinal] at hrt
        refine fin mt _ hrt hpwt hft ?_ ?_ ?_
        · rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4p
        · rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4at
        · rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide) (by decide)]; exact h4r)
  exact ⟨mf, B1, mx1, by rw [hcall, hvf], hRf, hmx1, pw_trans_fresh hfresh hpw1 hpwf (opW_next hr hr1 hnew),
    hff, hnew⟩

/-! ## `AllocAt` -/

/-- **`AllocAt(at)`**, `|es| < 2^29`: `AllocNAt(1, at)`: a trap when
`at > |es|` or growth is refused; otherwise a cleared row inserted before
row `at` and returned. -/
theorem allocAt_spec {p : Program} (hlk : lookupFun p (c.fn "AllocAt") = .ok (allocAtDef c))
    (hlkNA : lookupFun p (c.fn "AllocNAt") = .ok (allocNAtDef c structs))
    (hlkN : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (a : UInt32)
    (hlen : es.length < 2 ^ 29) (d : Nat) :
    (∃ kt, callAt p (d + 5) m (c.fn "AllocAt") (argsV c o ++ [.u32 a]) = .error (.trap kt) ∧
      (es.length < a.toNat ∨ ∃ nm, m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx ≤ es.length)) ∨
    (a.toNat ≤ es.length ∧ ∃ m' B' mx', callAt p (d + 5) m (c.fn "AllocAt") (argsV c o ++ [.u32 a]) =
        .ok (m', some (atV B' a.toNat)) ∧
      RepB c structs m' o B' mx' (es.take a.toNat ++ [zrow c structs] ++ es.drop a.toNat) ∧
      mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b')) := by
  obtain ⟨loc, hfr, h_r, hav, hp⟩ : ∃ loc, buildFrame m (allocAtDef c) (argsV c o ++ [.u32 a]) = .ok loc ∧
      (loc.get? "_r").isSome ∧ loc.get? "at" = some (.u32 a) ∧ (c.glob = none → loc.get? "parent" = some (.ptr o)) := by
    cases hc : c.glob with
    | none =>
      have h := frame_fnPV (ps := [("at", .scalar .u32)]) (vs := [.u32 a]) (ls := [ptrL "_r" c.elem])
        (op := "AllocAt") (r := some c.eT)
        (body := [callTo "_r" (c.fn "AllocNAt") (c.args ++ [u32l 1, rv "at"]), ret (rv "_r")])
        hown (hr.glob hown) (by simp [FieldCtx.args, hc, blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, callTo, rv])
        (by simp [ptrL, nul, ConstInit]) rfl
      exact ⟨_, h, by simp [frameOfV, hc, Env.get?, bp, nlv, ptrL, initV],
        by simp [frameOfV, hc, Env.get?, bp, nlv, ptrL, initV], fun _ => by simp [frameOfV, hc, Env.get?]⟩
    | some g =>
      refine ⟨[("at", .u32 a), ("_r", .null)], ?_, rfl, rfl, fun h => by cases h⟩
      have hg : c.args = [] := by simp [FieldCtx.args, hc]
      simp [buildFrame, allocAtDef, FieldCtx.fnP, FieldCtx.params, hg, hc, argsV,
        blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, callTo, ret, rv, u32l, nul, ptrL,
        bindParams, List.foldlM, evalExpr]
      rfl
  have hargs : (c.args ++ [u32l 1, rv "at"]).mapM (evalExpr (m.toStore loc)) =
      .ok (argsV c o ++ [.u32 (Nat.toUInt32 1), .u32 a]) := by
    unfold FieldCtx.args argsV
    cases hc : c.glob with
    | none => exact mapM_evalExpr_cons (ev_var (hp hc)) (mapM_evalExpr_cons rfl (mapM_evalExpr_cons (ev_var hav) rfl))
    | some _ => exact mapM_evalExpr_cons rfl (mapM_evalExpr_cons (ev_var hav) rfl)
  have h1 : (Nat.toUInt32 1).toNat = 1 := rfl
  rcases allocNAt_spec hlkNA hlkN hlkAl hlkR hlkA hlkF hz hown hr hfresh (Nat.toUInt32 1) a
      (by rw [h1]; omega) d with
    ⟨hb, kt, hc⟩ | ⟨-, kt, nm, hc, hgr, hlt⟩ | ⟨hat, m', B', mx', hc, hr', hmx, hpw, hf, hnew⟩
  · left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_call hargs hc)
    exact ⟨kt', hc', Or.inl hb⟩
  · left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_call hargs hc)
    exact ⟨kt', hc', Or.inr ⟨nm, hgr, by rw [h1] at hlt; omega⟩⟩
  · right
    rw [h1] at hc hr'
    simp only [Nat.one_ne_zero, false_and, if_false, List.replicate_one] at hc hr'
    refine ⟨hat, m', B', mx', ?_, hr', hmx, hpw, hf, hnew⟩
    obtain ⟨m'', v, hc', e1, e2⟩ := callAt_some (P := fun m'' v => m'' = m' ∧ v = atV B' a.toNat) hlk hfr
      (ss := [callTo "_r" (c.fn "AllocNAt") (c.args ++ [u32l 1, rv "at"]), ret (rv "_r")]) rfl
      (ex_call_to h_r hargs hc (ex_ret (x_ret_some (ev_var (get_set_self' h_r)))
        ⟨_, rfl, by rw [Mem.toStore_toMem], rfl⟩))
    rw [e1, e2] at hc'; exact hc'

end Amcc.Gen.Tary
