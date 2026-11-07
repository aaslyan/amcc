import Amcc.Gen.TaryWrite
import Amcc.Gen.LaryC

/-!
# `Tary`: the readers, `RemoveLast`, and the steps the other functions share (card `tary-rest`)

* `emptyQ_spec`, `max_spec`, `last_spec`, `qLast_spec`: what they return,
  memory unchanged.
* `RepB.wrN`: writing `n := k ≤ |es|` keeps the first `k` rows;
  `removeLast_spec` is its `k = |es| - 1`.
* `copy_row`: copying an element's leaves from a source `S` (apart from the
  element) into row `d` of the block makes row `d` what `S` holds, every
  other row and the owner's fields unchanged. `zero_row`: clearing row `d`
  makes it `zrow`. The shifts (`Remove`, `AllocNAt`) and the copies
  (`AllocNVal`, `Setary`) are loops of these.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Lary (get_set_self' u32_sub u32_add u32_lt u32_le)

variable {c : FieldCtx} {structs : List StructDef}

theorem RepB.len32 {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) : (UInt32.ofNat es.length).toNat = es.length :=
  u32_toNat (by have := hr.le; have := hr.bound; omega)

/-! ## Readers -/

/-- **`EmptyQ()`**: whether there are no rows; memory unchanged. -/
theorem emptyQ_spec {p : Program} (hlk : lookupFun p (c.fn "EmptyQ") = .ok (emptyQDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p d m (c.fn "EmptyQ") (argsV c o) = .ok (m, some (.bool (decide (es.length = 0)))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "EmptyQ")
    (r := some (.scalar .bool)) (body := [ret (eq (c.rpf "n") (u32l 0))]) rfl
  refine callAt_ret_read hlk hfr rfl ((ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) rfl rfl).trans ?_) d
  have h32 := hr.len32
  congr 2
  by_cases h : es.length = 0
  · simp [h]
  · simp only [h, decide_false]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have := congrArg UInt32.toNat e
    rw [h32] at this
    exact h (by simpa using this)

/-- **`Max()`**: the capacity; memory unchanged. -/
theorem max_spec {p : Program} (hlk : lookupFun p (c.fn "Max") = .ok (maxDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p d m (c.fn "Max") (argsV c o) = .ok (m, some (.u32 (UInt32.ofNat mx))) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "Max")
    (r := some (.scalar .u32)) (body := [ret (c.rpf "max")]) rfl
  exact callAt_ret_read hlk hfr rfl (ev_pq hpar hr.max) d

theorem ev_n_sub1 {m : Mem} {loc : Env} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hpar : loc.get? "parent" = some (.ptr o)) :
    evalExpr (m.toStore loc) (sub (c.rpf "n") (u32l 1)) = .ok (.u32 (UInt32.ofNat es.length - Nat.toUInt32 1)) :=
  ev_bin_ok (by decide) (by decide) (ev_pq hpar hr.n) rfl rfl

theorem n_sub1 {B : Option Nat} {es : List Row} {m : Mem} {o : Path} {mx : Nat}
    (hr : RepB c structs m o B mx es) (h : 0 < es.length) :
    UInt32.ofNat es.length - Nat.toUInt32 1 = UInt32.ofNat (es.length - 1) :=
  u32_sub h (by have := hr.le; have := hr.bound; omega)

/-- **`Last()`**: the last row's element, `NULL` when empty; memory unchanged. -/
theorem last_spec {p : Program} (hlk : lookupFun p (c.fn "Last") = .ok (lastDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p (d + 1) m (c.fn "Last") (argsV c o) =
      .ok (m, some (if es.length = 0 then .null else atV B (es.length - 1))) := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem])
    (op := "Last") (r := some c.eT)
    (body := [callTo "_r" (c.fn "Find") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, sub, callTo]) (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to h_r (args_eval_e (c := c) hpar (ev_n_sub1 hr hpar)) (find_spec hlkF hown hr _ d) ?_
  refine ex_ret (x_ret_some (ev_var (get_set_self' h_r))) ⟨rfl, ?_⟩
  simp only [outV, Option.some.injEq]
  by_cases he : es.length = 0
  · simp [he]
  · have hl : 0 < es.length := by omega
    rw [n_sub1 hr hl, u32_toNat (by have := hr.le; have := hr.bound; omega)]
    simp [he]; omega

/-- **`qLast()`**, `es ≠ []`: the last row's element; memory unchanged. -/
theorem qLast_spec {p : Program} (hlk : lookupFun p (c.fn "qLast") = .ok (qLastDef c))
    (hlkQ : lookupFun p (c.fn "qFind") = .ok (qFindDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (hne : es ≠ []) (d : Nat) :
    callAt p (d + 1) m (c.fn "qLast") (argsV c o) = .ok (m, some (atV B (es.length - 1))) := by
  have hfr := frame_fnPV (ps := []) (vs := []) (ls := [ptrL "_r" c.elem])
    (op := "qLast") (r := some c.eT)
    (body := [callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, sub, callTo]) (by simp [ptrL, nul, ConstInit]) rfl
  rw [List.append_nil] at hfr
  generalize hloc : frameOfV c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have h_r : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hl : 0 < es.length := List.length_pos_iff.mpr hne
  have hN : (UInt32.ofNat (es.length - 1)).toNat = es.length - 1 :=
    u32_toNat (by have := hr.le; have := hr.bound; omega)
  have hsub := ev_n_sub1 hr hpar
  rw [n_sub1 hr hl] at hsub
  have hq := qFind_spec hlkQ hown hr (UInt32.ofNat (es.length - 1)) (by rw [hN]; omega) d
  rw [hN] at hq
  refine callAt_val hlk hfr rfl ?_
  refine ex_call_to h_r (args_eval_e (c := c) hpar hsub) hq ?_
  exact ex_ret (x_ret_some (ev_var (get_set_self' h_r))) ⟨rfl, rfl⟩

/-! ## Writing `n` -/

/-- **Writing `n := k ≤ |es|`** keeps the first `k` rows (the block and
`max` stay). -/
theorem RepB.wrN {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {k : Nat} (hk : k ≤ es.length) :
    RepB c structs (wrP m o (nF c) (.u32 (UInt32.ofNat k))) o B mx (es.take k) := by
  have hw : PWrites (· = fldPath o (nF c)) m (wrP m o (nF c) (.u32 (UInt32.ofNat k))) :=
    (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _
  have hkeep : ∀ r, r.overlaps (fldPath o (nF c)) = false → (readMem m r).isSome →
      readMem (wrP m o (nF c) (.u32 (UInt32.ofNat k))) r = readMem m r := fun r hr' hs =>
    hw.2 r (fun w e => by subst e; rw [overlaps_symm]; exact hr') hs
  have hne : ∀ f, f ≠ nF c → rdP (wrP m o (nF c) (.u32 (UInt32.ofNat k))) o f = rdP m o f :=
    fun f hf => rdP_wrP_fld m o hf _
  refine ⟨?_, ?_, ?_, by simp; have := hr.le; omega, hr.bound, hr.none, fun b hb => ?_, fun b hb i hi => ?_⟩
  · have e := rdP_wrP_self (m := m) (q := o) (f := nF c) (by rw [hr.n]; rfl) (.u32 (UInt32.ofNat k))
    rw [e, List.length_take, Nat.min_eq_left hk]
  · rw [hne _ (Ne.symm (nF_ne_mF c))]; exact hr.max
  · rw [hne _ (Ne.symm (nF_ne_eF c))]; exact hr.elems
  · obtain ⟨hrd, hroot⟩ := hr.arr b hb
    have hov : ∀ s, (⟨.blk b, s⟩ : Path).overlaps (fldPath o (nF c)) = false := fun s =>
      overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hroot)
    refine ⟨fun i hi => ⟨?_, fun w hw' => ?_⟩, hroot⟩
    · have h1 := (hrd i hi).1
      rw [hkeep (elemP b i) (hov _) h1]; exact h1
    · have e : pathApp (elemP b i) w.1 = ⟨.blk b, [.idx i] ++ w.1⟩ := rfl
      have h1 := (hrd i hi).2 w hw'
      rw [e] at h1 ⊢
      rw [hkeep _ (hov _) h1]; exact h1
  · obtain ⟨hrd, hroot⟩ := hr.arr b hb
    simp only [List.length_take] at hi
    have hi' : i < es.length := by omega
    have hix : i < mx := by have := hr.le; omega
    have hov : ∀ s, (⟨.blk b, s⟩ : Path).overlaps (fldPath o (nF c)) = false := fun s =>
      overlaps_of_root_ne (by simpa [fldPath] using Ne.symm hroot)
    rw [List.getElem_take, ← hr.rows b hb i hi']
    refine List.map_congr_left (fun w hw' => ?_)
    have e : pathApp (elemP b i) w.1 = ⟨.blk b, [.idx i] ++ w.1⟩ := rfl
    have h1 := (hrd i hix).2 w hw'
    rw [e] at h1 ⊢
    exact hkeep _ (hov _) h1

/-- **`RemoveLast()`**: the last row goes (none when empty); only `n` is written. -/
theorem removeLast_spec {p : Program} (hlk : lookupFun p (c.fn "RemoveLast") = .ok (removeLastDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o) = .ok (m', none) ∧
      RepB c structs m' o B mx es.dropLast ∧ PWrites (· = fldPath o (nF c)) m m' := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "RemoveLast") (r := none)
    (body := [when (lt (u32l 0) (c.rpf "n")) [set (c.pf "n") (sub (c.rpf "n") (u32l 1))]]) rfl
  change buildFrame m (removeLastDef c) (argsV c o) = .ok loc at hfr
  refine callAt_none (P := fun m' => RepB c structs m' o B mx es.dropLast ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  have hpos : evalExpr (m.toStore loc) (lt (u32l 0) (c.rpf "n")) = .ok (.bool (decide (0 < es.length))) := by
    refine (ev_bin_ok (by decide) (by decide) rfl (ev_pq hpar hr.n) rfl).trans ?_
    have := hr.len32
    congr 2
    exact decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, this]; simp)
  refine ex_when hpos ?_
  by_cases h : 0 < es.length
  · simp only [h, decide_true, if_true, List.cons_append, List.nil_append]
    have hs := ev_n_sub1 hr hpar
    rw [n_sub1 hr h] at hs
    refine ex_cons (x_set_pq hpar hr.n hs) (ex_nil ⟨rfl, ?_, ?_⟩)
    · rw [Mem.toStore_toMem, List.dropLast_eq_take]; exact hr.wrN (by omega)
    · rw [Mem.toStore_toMem]; exact (PWrites.refl (· = fldPath o (nF c)) m).wrP (q := o) (f := nF c) rfl _
  · have he : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst he
    simp only [List.length_nil, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, by simpa using hr, PWrites.refl _ m⟩

/-! ## One row rewritten -/

/-- The leaves of row `d` of block `b`. -/
def rowW (b d : Nat) : Path → Prop := fun r => ∃ w ∈ Tpool.Zw structs c.elem, r = pathApp (elemP b d) w.1

theorem elem_disj {b d j : Nat} (h : j ≠ d) (q s : List PathStep) :
    (pathApp (elemP b d) s).overlaps (pathApp (elemP b j) q) = false := by
  simp only [pathApp, elemP, Path.overlaps]
  simp [List.isPrefixOf, h, Ne.symm h]

/-- **A change within row `d`'s leaves** that leaves them readable: row `d`
is what it now holds, the rest as it was. -/
theorem RepB.leafW {m m' : Mem} {o : Path} {b mx : Nat} {L : List Row}
    (hr : RepB c structs m o (some b) mx L) {d : Nat} (hd : d < L.length)
    (hpw : PWrites (rowW (c := c) (structs := structs) b d) m m')
    (hrd : ∀ w ∈ Tpool.Zw structs c.elem, (readMem m' (pathApp (elemP b d) w.1)).isSome) :
    RepB c structs m' o (some b) mx (L.set d (leaves c structs m' (elemP b d))) := by
  obtain ⟨hA, hroot⟩ := hr.arr b rfl
  have hdx : d < mx := by have := hr.le; omega
  have hkeepj : ∀ j, j ≠ d → ∀ q, (readMem m (pathApp (elemP b j) q)).isSome →
      readMem m' (pathApp (elemP b j) q) = readMem m (pathApp (elemP b j) q) := fun j hj q hq =>
    hpw.2 _ (fun r ⟨w, _, e⟩ => e ▸ elem_disj hj q w.1) hq
  refine hr.row_frame hd (fun f hf => ?_) (fun j hj hjd => ⟨?_, fun w hw => ?_⟩) ⟨?_, hrd⟩
  · have hs : (rdP m o f).isSome := by
      rcases hf with rfl | rfl | rfl
      · rw [hr.n]; rfl
      · rw [hr.max]; rfl
      · rw [hr.elems]; rfl
    exact hpw.2 _ (fun r ⟨w, _, e⟩ => e ▸ overlaps_of_root_ne (by simpa [pathApp, elemP, fldPath] using Ne.symm hroot)) hs
  · have h0 := (hA j hj).1
    have e := hkeepj j hjd [] (by simpa [pathApp_nil] using h0)
    rwa [pathApp_nil] at e
  · exact hkeepj j hjd _ ((hA j hj).2 w hw)
  · by_cases hZ : Tpool.Zw structs c.elem = []
    · have e := hpw.2 (elemP b d) (fun r ⟨w, hw, _⟩ => by rw [hZ] at hw; cases hw) (hA d hdx).1
      rw [e]; exact (hA d hdx).1
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hZ
      have hl := hrd w hw
      have : pathApp (elemP b d) w.1 = ⟨.blk b, [.idx d] ++ w.1⟩ := rfl
      rw [this] at hl
      exact readMem_prefix hl

/-- **Copying into row `d`** from `S` (whose leaves can be read and are apart
from the row's): row `d` holds what `S` held, the rest unchanged; only row
`d`'s leaves are written. -/
theorem copy_row {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    (hz : (Tpool.Zw structs c.elem).Pairwise (fun a b => Disj a.1 b.1))
    {m : Mem} {o : Path} {b mx : Nat} {L : List Row}
    (hr : RepB c structs m o (some b) mx L) {d : Nat} (hd : d < L.length)
    {loc : Env} {dl sl : LVal} {S : Path}
    (hdl : ∀ (m : Mem) fs, (readMem m (pathApp (elemP b d) fs)).isSome →
      resolve (m.toStore loc) (chainFrom dl fs) = .ok (.glb (pathApp (elemP b d) fs)))
    (hsl : ∀ (m : Mem) fs, (readMem m (pathApp S fs)).isSome →
      resolve (m.toStore loc) (chainFrom sl fs) = .ok (.glb (pathApp S fs)))
    (hSD : ∀ s t, (pathApp (elemP b d) s).overlaps (pathApp S t) = false)
    (hSr : ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp S w.1)).isSome)
    (k : ∀ m', RepB c structs m' o (some b) mx (L.set d (leaves c structs m S)) →
      PWrites (rowW (c := c) (structs := structs) b d) m m' → (m.Fresh → m'.Fresh) → m'.next = m.next →
      Ex prog cc as (m'.toStore loc) Q) :
    Ex prog cc (copyAt structs dl sl (.strct c.elem) ++ as) (m.toStore loc) Q := by
  have hdx : d < mx := by have := hr.le; omega
  obtain ⟨hA, -⟩ := hr.arr b rfl
  rw [copyAt_eq]
  refine ex_copies hdl hsl hSD _ m hz (fun w hw => (hA d hdx).2 w hw) hSr (fun m' hv hpw hfr hnx => ?_)
  have hrow : leaves c structs m' (elemP b d) = leaves c structs m S :=
    List.map_congr_left (fun w hw => hv w hw)
  refine k m' ?_ hpw hfr hnx
  rw [← hrow]
  exact hr.leafW hd hpw (fun w hw => by rw [hv w hw]; exact hSr w hw)

/-- **Clearing row `d`**: it becomes `zrow`, the rest unchanged; only row
`d`'s leaves are written. -/
theorem zero_row {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    (hz : (Tpool.Zw structs c.elem).Pairwise (fun a b => Disj a.1 b.1))
    {m : Mem} {o : Path} {b mx : Nat} {L : List Row}
    (hr : RepB c structs m o (some b) mx L) {d : Nat} (hd : d < L.length)
    {loc : Env} {dl : LVal}
    (hdl : ∀ (m : Mem) fs, (readMem m (pathApp (elemP b d) fs)).isSome →
      resolve (m.toStore loc) (chainFrom dl fs) = .ok (.glb (pathApp (elemP b d) fs)))
    (k : ∀ m', RepB c structs m' o (some b) mx (L.set d (zrow c structs)) →
      PWrites (rowW (c := c) (structs := structs) b d) m m' → (m.Fresh → m'.Fresh) → m'.next = m.next →
      Ex prog cc as (m'.toStore loc) Q) :
    Ex prog cc (zeroAt structs dl (.strct c.elem) ++ as) (m.toStore loc) Q := by
  have hdx : d < mx := by have := hr.le; omega
  obtain ⟨hA, -⟩ := hr.arr b rfl
  rw [zeroAt_eq]
  refine ex_writesL hdl _ m hz (fun w hw => (hA d hdx).2 w hw) (fun w hw σ => zw_eval structs _ _ w hw σ)
    (fun m' hv hpw hfr hnx => ?_)
  have hrow : leaves c structs m' (elemP b d) = zrow c structs :=
    List.map_congr_left (fun w hw => hv w hw)
  refine k m' ?_ hpw hfr hnx
  rw [← hrow]
  exact hr.leafW hd hpw (fun w hw => by rw [hv w hw]; rfl)

/-- Row writes are writes in the block. -/
theorem PWrites.rowW_blk {m m' : Mem} {b d : Nat} (h : PWrites (rowW (c := c) (structs := structs) b d) m m') :
    PWrites (fun w => w = ⟨.blk b, []⟩) m m' := by
  refine ⟨h.1, fun r hr hs => h.2 r (fun w ⟨w', _, e⟩ => ?_) hs⟩
  have h0 := hr _ rfl
  subst e
  apply overlaps_of_root_ne
  intro e; simp [Path.overlaps, pathApp, elemP] at h0 e; exact h0 e

/-- The block the owner holds is in `opW`. -/
theorem opW_blk {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {b : Nat} (hB : B = some b) : opW c m o ⟨.blk b, []⟩ :=
  Or.inr (Or.inr (Or.inr ⟨b, rd_elems hr hB, rfl⟩))

/-! ## `Remove` -/

def shD {α : Type} [Inhabited α] (es : List α) (i t : Nat) : List α :=
  (List.range es.length).map (fun j => if i ≤ j ∧ j < i + t then es[j+1]?.getD default else es[j]?.getD default)

theorem shD_length {α : Type} [Inhabited α] (es : List α) (i t : Nat) : (shD es i t).length = es.length := by
  simp [shD]

theorem shD_getElem {α : Type} [Inhabited α] (es : List α) (i t j : Nat) (h : j < (shD es i t).length) :
    (shD es i t)[j] = if i ≤ j ∧ j < i + t then es[j+1]?.getD default else es[j]?.getD default := by
  simp [shD]

theorem shD_zero {α : Type} [Inhabited α] (es : List α) (i : Nat) : shD es i 0 = es := by
  apply List.ext_getElem (shD_length _ _ _)
  intro j h1 h2
  rw [shD_getElem]; simp [h2]; omega

theorem shD_step {α : Type} [Inhabited α] (es : List α) (i t : Nat) (h : i + t + 1 < es.length) :
    (shD es i t).set (i + t) ((shD es i t)[i + t + 1]'(by rw [shD_length]; exact h)) = shD es i (t + 1) := by
  apply List.ext_getElem (by simp [shD_length])
  intro j h1 h2
  simp only [List.getElem_set, shD_getElem]
  split
  · subst_vars; simp; omega
  · split <;> split <;> first | rfl | omega

theorem shD_final {α : Type} [Inhabited α] (es : List α) (i : Nat) (h : i < es.length) :
    (shD es i (es.length - i - 1)).take (es.length - 1) = es.eraseIdx i := by
  apply List.ext_getElem (by simp [shD_length, List.length_eraseIdx, h])
  intro j h1 h2
  simp only [List.getElem_take, shD_getElem, List.getElem_eraseIdx]
  simp [List.length_eraseIdx, h] at h2
  split
  · split
    · omega
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
  · split
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · omega


theorem resolve_at_n {loc : Env} {a x : Ident} {b d : Nat} (hd : d < 2 ^ 32)
    (ha : loc.get? a = some (.ptr ⟨.blk b, []⟩)) (hx : loc.get? x = some (.u32 (UInt32.ofNat d))) :
    ∀ (M : Mem) fs, (readMem M (pathApp (elemP b d) fs)).isSome →
      resolve (M.toStore loc) (chainFrom (at_ a x) fs) = .ok (.glb (pathApp (elemP b d) fs)) := by
  intro M fs h
  have e := u32_toNat hd
  rw [← e] at h ⊢
  exact resolve_at_chain fs ha hx h

/-- **`Remove(i)`**: row `i` goes and the later ones move down one
(`es.eraseIdx i`: nothing when `i ≥ |es|`); only the owner's `n` and the
block are written. -/
theorem remove_spec {p : Program} (hlk : lookupFun p (c.fn "Remove") = .ok (removeDef c structs))
    (hz : Tpool.ZOk c structs p) {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (i : UInt32) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Remove") (argsV c o ++ [.u32 i]) = .ok (m', none) ∧
      RepB c structs m' o B mx (es.eraseIdx i.toNat) ∧ PWrites (opW c m o) m m' ∧ (m.Fresh → m'.Fresh) := by
  have hfr := frame_fnPV (ps := [("i", .scalar .u32)]) (vs := [.u32 i])
    (ls := [u32L "_n", u32L "_k", u32L "_t", u32L "_d", u32L "_s", arrL c "_a"]) (op := "Remove") (r := none)
    (body := [ set (lv "_n") (c.rpf "n")
      , when (lt (rv "i") (rv "_n"))
        [ set (lv "_a") (c.rpf "elems")
        , set (lv "_k") (sub (sub (rv "_n") (rv "i")) (u32l 1))
        , .forN "_t" (.var "_k") (blk (removeBody c structs))
        , set (c.pf "n") (sub (rv "_n") (u32l 1)) ] ])
    hown (hr.glob hown) rfl (by simp [u32L, arrL, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("i", .scalar .u32)] [.u32 i]
    [u32L "_n", u32L "_k", u32L "_t", u32L "_d", u32L "_s", arrL c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hiv : loc0.get? "i" = some (.u32 i) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_n", "_k", "_t", "_d", "_s", "_a"], (loc0.get? y).isSome := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hlen := hr.len32
  have hbig : es.length < 2 ^ 30 + 1 := by have := hr.le; have := hr.bound; omega
  refine callAt_none (P := fun m' => RepB c structs m' o B mx (es.eraseIdx i.toNat) ∧
    PWrites (opW c m o) m m' ∧ (m.Fresh → m'.Fresh)) hlk hfr rfl ?_
  refine s_var (hsome "_n" (by simp)) (ev_pq hpar hr.n) ?_
  generalize hl1 : loc0.set "_n" (.u32 (UInt32.ofNat es.length)) = loc1
  have g1 : ∀ y, y ≠ "_n" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by rw [← hl1]; exact get_set_self' (hsome "_n" (by simp))
  have hlt : evalExpr (m.toStore loc1) (lt (rv "i") (rv "_n")) = .ok (.bool (decide (i.toNat < es.length))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var (by rw [g1 _ (by decide)]; exact hiv)) (ev_var h1n) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hlen]
  refine ex_when hlt ?_
  by_cases hi' : es.length ≤ i.toNat
  · simp only [show decide (i.toNat < es.length) = false by simp; omega, Bool.false_eq_true, if_false,
      List.nil_append]
    refine ex_nil ⟨rfl, ?_, PWrites.refl _ m, id⟩
    rw [Mem.toStore_toMem, List.eraseIdx_of_length_le hi']; exact hr
  have hi : i.toNat < es.length := by omega
  simp only [hi, decide_true, if_true, List.cons_append, List.nil_append]
  obtain ⟨b, hB⟩ := hr.some_of_lt hi
  subst hB
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [g1 _ (by decide)]; exact hpar
  refine s_var (by rw [g1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq hpar1 (rd_elems hr rfl)) ?_
  generalize hl2 : loc1.set "_a" (.ptr ⟨.blk b, []⟩) = loc2
  have g2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2a : loc2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl2]; exact get_set_self' (by rw [g1 _ (by decide)]; exact hsome "_a" (by simp))
  have hK : evalExpr (m.toStore loc2) (sub (sub (rv "_n") (rv "i")) (u32l 1)) =
      .ok (.u32 (UInt32.ofNat (es.length - i.toNat - 1))) := by
    have a1 : loc2.get? "_n" = some (.u32 (UInt32.ofNat es.length)) := by rw [g2 _ (by decide)]; exact h1n
    have a2 : loc2.get? "i" = some (.u32 i) := by rw [g2 _ (by decide), g1 _ (by decide)]; exact hiv
    have e1 := ev_bin_ok (m := m) (o := .sub) (by decide) (by decide) (ev_var a1) (ev_var a2) rfl
    refine ev_bin_ok (by decide) (by decide) e1 rfl ?_
    show Except.ok (Value.u32 (UInt32.ofNat es.length - i - Nat.toUInt32 1)) = _
    have e2 := u32_sub (a := es.length) (b := i.toNat) (by omega) (by omega)
    rw [UInt32.ofNat_toNat] at e2
    rw [e2, show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_sub (by omega) (by omega)]
  refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_k" (by simp)) hK ?_
  generalize hl3 : loc2.set "_k" (.u32 (UInt32.ofNat (es.length - i.toNat - 1))) = loc3
  have g3 : ∀ y, y ≠ "_k" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
  have h3k : loc3.get? "_k" = some (.u32 (UInt32.ofNat (es.length - i.toNat - 1))) := by
    rw [← hl3]; exact get_set_self' (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_k" (by simp))
  -- the invariant: after `t` moves, the rows are `shD es i.toNat t`
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o (some b) mx (shD es i.toNat t) ∧ PWrites (opW c m o) m mt ∧
      (m.Fresh → mt.Fresh) ∧ (∀ y, y ≠ "_t" → y ≠ "_d" → y ≠ "_s" → lE.get? y = loc3.get? y) ∧
      (lE.get? "_d").isSome ∧ (lE.get? "_s").isSome ∧ (lE.get? "_t").isSome
  have hK32 : (UInt32.ofNat (es.length - i.toNat - 1)).toNat = es.length - i.toNat - 1 := u32_toNat (by omega)
  have hloc3 : ∀ y, y ≠ "_k" → y ≠ "_a" → y ≠ "_n" → loc3.get? y = loc0.get? y := fun y h1 h2 h3 => by
    rw [g3 _ h1, g2 _ h2, g1 _ h3]
  refine ex_forN_inv (n := es.length - i.toNat - 1)
    (by simp [evalIndex, Store.getLocal, Mem.toStore, h3k, hK32]) I ?_ ?_ ?_
  · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlt, hd, hs, htt⟩
    rw [toStore_setLocal]
    have hlenT : (shD es i.toNat t).length = es.length := shD_length _ _ _
    have hdl : i.toNat + t + 1 < es.length := by omega
    show Ex _ _ ([set (lv "_d") (add (rv "i") (rv "_t")), set (lv "_s") (add (rv "_d") (u32l 1))]
      ++ copyAt structs (at_ "_a" "_d") (at_ "_a" "_s") (.strct c.elem)) _ _
    simp only [List.cons_append, List.nil_append]
    have hiL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "i" = some (.u32 i) := by
      rw [Env.get?_set_ne _ (by decide), hlt _ (by decide) (by decide) (by decide), hloc3 _ (by decide) (by decide) (by decide)]
      exact hiv
    have htL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_t" = some (.u32 (UInt32.ofNat t)) := get_set_self' htt
    have hD : evalExpr (mt.toStore (lE.set "_t" (.u32 (UInt32.ofNat t)))) (add (rv "i") (rv "_t")) =
        .ok (.u32 (UInt32.ofNat (i.toNat + t))) := by
      refine ev_bin_ok (by decide) (by decide) (ev_var hiL) (ev_var htL) ?_
      show Except.ok (Value.u32 (i + UInt32.ofNat t)) = _
      have e2 := u32_add (a := i.toNat) (b := t) (by omega)
      rw [UInt32.ofNat_toNat] at e2
      rw [e2]
    refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hd) hD ?_
    generalize hm1 : (lE.set "_t" (.u32 (UInt32.ofNat t))).set "_d" (.u32 (UInt32.ofNat (i.toNat + t))) = l1
    have hdL : l1.get? "_d" = some (.u32 (UInt32.ofNat (i.toNat + t))) := by
      rw [← hm1]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hd)
    have hS : evalExpr (mt.toStore l1) (add (rv "_d") (u32l 1)) = .ok (.u32 (UInt32.ofNat (i.toNat + t + 1))) := by
      refine ev_bin_ok (by decide) (by decide) (ev_var hdL) rfl ?_
      show Except.ok (Value.u32 (UInt32.ofNat (i.toNat + t) + Nat.toUInt32 1)) = _
      rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_add (by omega)]
    refine s_var (by rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs) hS ?_
    generalize hm2 : l1.set "_s" (.u32 (UInt32.ofNat (i.toNat + t + 1))) = l2
    have g12 : ∀ y, y ≠ "_t" → y ≠ "_d" → y ≠ "_s" → l2.get? y = lE.get? y := fun y a1 a2 a3 => by
      rw [← hm2, ← hm1, Env.get?_set_ne _ a3, Env.get?_set_ne _ a2, Env.get?_set_ne _ a1]
    have haL : l2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [g12 _ (by decide) (by decide) (by decide), hlt _ (by decide) (by decide) (by decide), g3 _ (by decide)]
      exact h2a
    have hdL2 : l2.get? "_d" = some (.u32 (UInt32.ofNat (i.toNat + t))) := by
      rw [← hm2, Env.get?_set_ne _ (by decide)]; exact hdL
    have hsL2 : l2.get? "_s" = some (.u32 (UInt32.ofNat (i.toNat + t + 1))) := by
      rw [← hm2]; exact get_set_self' (by rw [← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs)
    have hxS := (hrt.arr b rfl).1 (i.toNat + t + 1) (by have := hrt.le; omega)
    rw [← List.append_nil (copyAt structs _ _ _)]
    refine copy_row hz.1 hrt (d := i.toNat + t) (by omega) (resolve_at_n (by omega) haL hdL2)
      (resolve_at_n (by omega) haL hsL2) (fun s u => elem_disj (by omega) u s) (fun w hw => hxS.2 w hw)
      (fun m' hr' hpw' hf' _ => ex_nil ⟨rfl, m', l2, rfl, ?_, ?_, fun h => hf' (hft h), fun y a1 a2 a3 => by
        rw [g12 y a1 a2 a3]; exact hlt y a1 a2 a3, by rw [hdL2]; rfl, by rw [hsL2]; rfl, by
          rw [← hm2, ← hm1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), htL]; rfl⟩)
    · rw [hrt.rows b rfl (i.toNat + t + 1) (by omega)] at hr'
      rw [← shD_step es i.toNat t hdl]
      exact hr'
    · exact hpwt.trans ((PWrites.rowW_blk hpw').mono (fun w e => e ▸ opW_blk hr rfl))
  · refine ⟨m, loc3, rfl, by rw [shD_zero]; exact hr, PWrites.refl _ m, id, fun y _ _ _ => rfl, ?_, ?_, ?_⟩ <;>
      rw [hloc3 _ (by decide) (by decide) (by decide)] <;> exact hsome _ (by simp)
  · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, hlt, -, -, -⟩
    rw [toStore_setLocal]
    have hparT : (lE.set "_t" (.u32 (UInt32.ofNat (es.length - i.toNat - 1)))).get? "parent" = some (.ptr o) := by
      rw [Env.get?_set_ne _ (by decide), hlt _ (by decide) (by decide) (by decide),
        hloc3 _ (by decide) (by decide) (by decide)]; exact hpar
    have hnT : (lE.set "_t" (.u32 (UInt32.ofNat (es.length - i.toNat - 1)))).get? "_n" =
        some (.u32 (UInt32.ofNat es.length)) := by
      rw [Env.get?_set_ne _ (by decide), hlt _ (by decide) (by decide) (by decide), g3 _ (by decide),
        g2 _ (by decide)]; exact h1n
    have hsub : evalExpr (mt.toStore (lE.set "_t" (.u32 (UInt32.ofNat (es.length - i.toNat - 1))))) (sub (rv "_n") (u32l 1)) =
        .ok (.u32 (UInt32.ofNat (es.length - 1))) := by
      refine ev_bin_ok (by decide) (by decide) (ev_var hnT) rfl ?_
      show Except.ok (Value.u32 (UInt32.ofNat es.length - Nat.toUInt32 1)) = _
      rw [show Nat.toUInt32 1 = UInt32.ofNat 1 from rfl, u32_sub (by omega) (by omega)]
    have hlenT : (shD es i.toNat (es.length - i.toNat - 1)).length = es.length := shD_length _ _ _
    have hn := hrt.n
    rw [hlenT] at hn
    refine ex_cons (x_set_pq hparT hn hsub) (ex_nil ⟨rfl, ?_, ?_, ?_⟩)
    · rw [Mem.toStore_toMem, ← shD_final es i.toNat hi]
      have := hrt.wrN (k := es.length - 1) (by omega)
      exact this
    · rw [Mem.toStore_toMem]; exact hpwt.wrP (Or.inr (Or.inl rfl)) _
    · rw [Mem.toStore_toMem, wrP_eq_wrAt]; exact fun h => wrAt_fresh (hft h) _ _

end Amcc.Gen.Tary
