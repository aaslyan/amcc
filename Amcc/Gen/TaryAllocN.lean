import Amcc.Gen.TaryRest
import Amcc.Gen.BheapIns

/-!
# `Tary`: `AllocN` and `AllocNVal` (card `tary-rest`)

`AllocN(k)` is `Reserve(k)` and then `k` calls of `Alloc`, each of which has
room (`alloc_room`): it appends `k` cleared rows, and growth, if any, is the
one `Reserve` does. `AllocNVal(k, val)` copies `*val` into each new row
(`copy_row`). Both return `Find(old n)`: the first new row, `NULL` when
`k = 0`.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Lary (get_set_self' u32_sub u32_add u32_lt u32_le)
open Amcc.Gen.BheapC (pw_trans_fresh)

variable {c : FieldCtx} {structs : List StructDef}

/-- `opW` depends on the memory only through the owner's `elems`. -/
theorem opW_congr {m m' : Mem} {o : Path} (h : rdP m' o (eF c) = rdP m o (eF c)) : opW c m' o = opW c m o := by
  funext w; simp only [opW, h]

/-- What a call writes after a `Reserve`: the old footprint, or the new block. -/
theorem opW_next {m m1 : Mem} {o : Path} {B B1 : Option Nat} {mx mx1 : Nat} {es es1 : List Row}
    (hr : RepB c structs m o B mx es) (hr1 : RepB c structs m1 o B1 mx1 es1)
    (hB : B1 = B ∨ ∀ b', B1 = some b' → m.next ≤ b') :
    ∀ w, opW c m1 o w → opW c m o w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩ := by
  rintro w (h | h | h | ⟨b, hb, rfl⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · rw [hr1.elems] at hb
    have hB1 : B1 = some b := by
      cases B1 with
      | none => simp [blkV] at hb
      | some b' => simp [blkV] at hb; rw [hb]
    rcases hB with e | hf
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨b, by rw [hr.elems, ← e, hB1]; rfl, rfl⟩)))
    · exact Or.inr ⟨b, hf b hB1, rfl⟩

theorem find_old {B : Option Nat} {n k : Nat} :
    (if n < n + k then atV B n else Value.null) = (if k = 0 then .null else atV B n) := by
  by_cases h : k = 0 <;> simp [h] <;> omega

/-- **`AllocN(k)`**, `|es| + k ≤ 2^29`: a trap only when growth is needed
(`max < |es| + k`) and refused; otherwise `k` cleared rows at the end, the
first returned (`NULL` when `k = 0`); writes in `opW c m o`, any new block
fresh. -/
theorem allocN_spec {p : Program} (hlk : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (k : UInt32)
    (hk : es.length + k.toNat ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 3) m (c.fn "AllocN") (argsV c o ++ [.u32 k]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + k.toNat) ∨
    ∃ m' B' mx', callAt p (d + 3) m (c.fn "AllocN") (argsV c o ++ [.u32 k]) =
        .ok (m', some (if k.toNat = 0 then .null else atV B' es.length)) ∧
      RepB c structs m' o B' mx' (es ++ List.replicate k.toNat (zrow c structs)) ∧ mx ≤ mx' ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hfr := frame_fnPV (ps := [("n_elems", .scalar .u32)]) (vs := [.u32 k])
    (ls := [u32L "_old", u32L "_i", ptrL "_r" c.elem]) (op := "AllocN") (r := some c.eT)
    (body := [ call (c.fn "Reserve") (c.args ++ [rv "n_elems"])
      , set (lv "_old") (c.rpf "n")
      , .forN "_i" (.var "n_elems") (blk [callTo "_r" (c.fn "Alloc") c.args])
      , callTo "_r" (c.fn "Find") (c.args ++ [rv "_old"])
      , ret (rv "_r") ])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, set, lv, call, callTo]) (by simp [u32L, ptrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("n_elems", .scalar .u32)] [.u32 k]
    [u32L "_old", u32L "_i", ptrL "_r" c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; frame_get hown
  have hso : (loc0.get? "_old").isSome := by rw [← hloc]; frame_get hown
  have hsi : (loc0.get? "_i").isSome := by rw [← hloc]; frame_get hown
  have hsr : (loc0.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hargsR : (c.args ++ [rv "n_elems"]).mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o ++ [.u32 k]) :=
    args_eval_e (c := c) hpar (ev_var hkv)
  rcases reserve_spec hlkR hlkA hz hown hr hfresh k hk (d + 1) with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hroom, hmx1, hpw1, hfr1, -, hnew⟩
  · left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_call hargsR hc)
    exact ⟨kt', nm, hc', hgr, hlt⟩
  right
  have hlen1 := hr1.len32
  -- the loop: after `t` calls, `t` cleared rows appended
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o B1 mx1 (es ++ List.replicate t (zrow c structs)) ∧
      PWrites (opW c m1 o) m1 mt ∧ mt.Fresh ∧
      (∀ y, y ≠ "_i" → y ≠ "_r" → lE.get? y = (loc0.set "_old" (.u32 (UInt32.ofNat es.length))).get? y) ∧
      (lE.get? "_r").isSome
  obtain ⟨mf, vf, hcall, hvf, hRf, hpwf, hff⟩ : ∃ mf vf,
      callAt p (d + 3) m (c.fn "AllocN") (argsV c o ++ [.u32 k]) = .ok (mf, some vf) ∧
      vf = (if k.toNat = 0 then .null else atV B1 es.length) ∧
      RepB c structs mf o B1 mx1 (es ++ List.replicate k.toNat (zrow c structs)) ∧
      PWrites (opW c m1 o) m1 mf ∧ mf.Fresh := by
    obtain ⟨mf, vf, hc', hP⟩ := callAt_some (P := fun mf vf =>
      vf = (if k.toNat = 0 then .null else atV B1 es.length) ∧
      RepB c structs mf o B1 mx1 (es ++ List.replicate k.toNat (zrow c structs)) ∧
      PWrites (opW c m1 o) m1 mf ∧ mf.Fresh) hlk hfr rfl (by
      refine ex_call (d := d + 2) hargsR hc ?_
      refine s_var hso (ev_pq hpar hr1.n) ?_
      refine ex_forN_inv (n := k.toNat)
        (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "n_elems" ≠ "_old" by decide), hkv])
        I ?_ ?_ ?_
      · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hrr⟩
        rw [toStore_setLocal]
        have hparT : (lE.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]
          exact hpar
        have hlt : (es ++ List.replicate t (zrow c structs)).length < mx1 := by simp; omega
        obtain ⟨m', hc', hr', hpw', hf'⟩ := alloc_room hlkAl hlkR hlkA hz hown hrt hft
          (by simp; omega) hlt d
        refine ex_call_to (by rw [Env.get?_set_ne _ (by decide)]; exact hrr)
          (Tpool.args_eval0 hown hparT) hc' (ex_nil ⟨rfl, m', _, rfl, ?_, ?_, hf', fun y h1 h2 => ?_, ?_⟩)
        · rw [List.replicate_succ', ← List.append_assoc]; exact hr'
        · rw [opW_congr (m := m1) (m' := mt) (by rw [hrt.elems, hr1.elems])] at hpw'
          exact hpwt.trans hpw'
        · rw [Env.get?_set_ne _ h2, Env.get?_set_ne _ h1]; exact hlE y h1 h2
        · rw [get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hrr)]; rfl
      · refine ⟨m1, _, rfl, by simpa using hr1, PWrites.refl _ m1, hfr1, fun y _ _ => rfl, ?_⟩
        rw [Env.get?_set_ne _ (by decide)]; exact hsr
      · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hrr⟩
        rw [toStore_setLocal]
        have hparT : (lE.set "_i" (.u32 (UInt32.ofNat k.toNat))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]
          exact hpar
        have holdT : (lE.set "_i" (.u32 (UInt32.ofNat k.toNat))).get? "_old" = some (.u32 (UInt32.ofNat es.length)) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide)]; exact get_set_self' hso
        have hF := find_spec hlkF hown hrt (UInt32.ofNat es.length) (d + 2)
        rw [u32_toNat (by omega)] at hF
        refine ex_call_to (by rw [Env.get?_set_ne _ (by decide)]; exact hrr)
          (args_eval_e (c := c) hparT (ev_var holdT)) hF ?_
        refine ex_ret (x_ret_some (ev_var (get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hrr))))
          ⟨_, rfl, ?_, hrt, hpwt, hft⟩
        simp only [Mem.toStore_toMem, List.length_append, List.length_replicate]
        exact find_old)
    exact ⟨mf, vf, hc', hP⟩
  refine ⟨mf, B1, mx1, by rw [hcall, hvf], hRf, hmx1, pw_trans_fresh hfresh hpw1 hpwf (opW_next hr hr1 hnew),
    hff, hnew⟩

theorem set_last {α : Type} (L : List α) (z x : α) : (L ++ [z]).set L.length x = L ++ [x] := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem resolve_deref_chain {loc : Env} {x : Ident} {P : Path} (hx : loc.get? x = some (.ptr P)) :
    ∀ (M : Mem) fs, (readMem M (pathApp P fs)).isSome →
      resolve (M.toStore loc) (chainFrom (.deref x) fs) = .ok (.glb (pathApp P fs)) := by
  intro M fs h
  refine resolve_chainFrom fs _ P ?_ h
  have h0 : (readMem M P).isSome := by
    have e : pathApp P fs = ⟨P.root, P.steps ++ fs⟩ := rfl
    rw [e] at h; exact readMem_prefix h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h0
  have hrv : ((M.toStore loc).rootVal P.root).isSome := by
    have h1 := readPath_of_readMem (loc := loc) hv
    unfold Store.readPath at h1
    cases hq : (M.toStore loc).rootVal P.root with
    | none => rw [hq] at h1; cases h1
    | some _ => rfl
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hrv
  have hg : (M.toStore loc).getLocal x = some (.ptr P) := by simp [Store.getLocal, Mem.toStore, hx]
  simp only [resolve, hg, hw]

/-- A row `q` apart from the owner and its block is apart from `opW`. -/
theorem qW_apart {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) {q : Path} (hqo : q.root ≠ o.root) (hqB : ∀ b, B = some b → q.root ≠ .blk b)
    (s : List PathStep) : ∀ w, opW c m o w → w.overlaps (pathApp q s) = false := by
  rintro w (rfl | rfl | rfl | ⟨b, hb, rfl⟩)
  · exact overlaps_of_root_ne (by simpa [fldPath, pathApp] using Ne.symm hqo)
  · exact overlaps_of_root_ne (by simpa [fldPath, pathApp] using Ne.symm hqo)
  · exact overlaps_of_root_ne (by simpa [fldPath, pathApp] using Ne.symm hqo)
  · rw [hr.elems] at hb
    have hB : B = some b := by
      cases B with
      | none => simp [blkV] at hb
      | some b' => simp [blkV] at hb; rw [hb]
    exact overlaps_of_root_ne (by simpa [pathApp] using Ne.symm (hqB b hB))

/-- **`AllocNVal(k, val)`**, `val` pointing at a row `q` that can be read,
apart from the owner and its block: as `allocN_spec`, each new row holding
what `q` holds. -/
theorem allocNVal_spec {p : Program} (hlk : lookupFun p (c.fn "AllocNVal") = .ok (allocNValDef c structs))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (k : UInt32)
    (hk : es.length + k.toNat ≤ 2 ^ 29) {q : Path}
    (hq0 : (readMem m q).isSome) (hq : ∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp q w.1)).isSome)
    (hqo : q.root ≠ o.root) (hqB : ∀ b, B = some b → q.root ≠ .blk b) (d : Nat) :
    (∃ kt nm, callAt p (d + 3) m (c.fn "AllocNVal") (argsV c o ++ [.u32 k, .ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + k.toNat) ∨
    ∃ m' B' mx', callAt p (d + 3) m (c.fn "AllocNVal") (argsV c o ++ [.u32 k, .ptr q]) =
        .ok (m', some (if k.toNat = 0 then .null else atV B' es.length)) ∧
      RepB c structs m' o B' mx' (es ++ List.replicate k.toNat (leaves c structs m q)) ∧ mx ≤ mx' ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') := by
  have hfr := frame_fnPV (ps := [("n_elems", .scalar .u32), ("val", c.eT)]) (vs := [.u32 k, .ptr q])
    (ls := [u32L "_old", u32L "_i", ptrL "_r" c.elem]) (op := "AllocNVal") (r := some c.eT)
    (body := [ call (c.fn "Reserve") (c.args ++ [rv "n_elems"])
      , set (lv "_old") (c.rpf "n")
      , .forN "_i" (.var "n_elems") (blk (allocNValBody c structs))
      , callTo "_r" (c.fn "Find") (c.args ++ [rv "_old"])
      , ret (rv "_r") ])
    hown (hr.glob hown) (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf,
      FieldCtx.pf, fx, set, lv, call, callTo, allocNValBody]) (by simp [u32L, ptrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("n_elems", .scalar .u32), ("val", c.eT)] [.u32 k, .ptr q]
    [u32L "_old", u32L "_i", ptrL "_r" c.elem] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; frame_get hown
  have hval : loc0.get? "val" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hso : (loc0.get? "_old").isSome := by rw [← hloc]; frame_get hown
  have hsi : (loc0.get? "_i").isSome := by rw [← hloc]; frame_get hown
  have hsr : (loc0.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hargsR : (c.args ++ [rv "n_elems"]).mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o ++ [.u32 k]) :=
    args_eval_e (c := c) hpar (ev_var hkv)
  rcases reserve_spec hlkR hlkA hz hown hr hfresh k hk (d + 1) with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hroom, hmx1, hpw1, hfr1, -, hnew⟩
  · left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_call hargsR hc)
    exact ⟨kt', nm, hc', hgr, hlt⟩
  right
  have hlen1 := hr1.len32
  -- the loop: after `t` calls, `t` cleared rows appended
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o B1 mx1 (es ++ List.replicate t (leaves c structs m q)) ∧
      PWrites (opW c m1 o) m1 mt ∧ mt.Fresh ∧
      (∀ y, y ≠ "_i" → y ≠ "_r" → lE.get? y = (loc0.set "_old" (.u32 (UInt32.ofNat es.length))).get? y) ∧
      (lE.get? "_r").isSome
  obtain ⟨mf, vf, hcall, hvf, hRf, hpwf, hff⟩ : ∃ mf vf,
      callAt p (d + 3) m (c.fn "AllocNVal") (argsV c o ++ [.u32 k, .ptr q]) = .ok (mf, some vf) ∧
      vf = (if k.toNat = 0 then .null else atV B1 es.length) ∧
      RepB c structs mf o B1 mx1 (es ++ List.replicate k.toNat (leaves c structs m q)) ∧
      PWrites (opW c m1 o) m1 mf ∧ mf.Fresh := by
    obtain ⟨mf, vf, hc', hP⟩ := callAt_some (P := fun mf vf =>
      vf = (if k.toNat = 0 then .null else atV B1 es.length) ∧
      RepB c structs mf o B1 mx1 (es ++ List.replicate k.toNat (leaves c structs m q)) ∧
      PWrites (opW c m1 o) m1 mf ∧ mf.Fresh) hlk hfr rfl (by
      refine ex_call (d := d + 2) hargsR hc ?_
      refine s_var hso (ev_pq hpar hr1.n) ?_
      refine ex_forN_inv (n := k.toNat)
        (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "n_elems" ≠ "_old" by decide), hkv])
        I ?_ ?_ ?_
      · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hrr⟩
        rw [toStore_setLocal]
        have hparT : (lE.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]
          exact hpar
        have hlt : (es ++ List.replicate t (leaves c structs m q)).length < mx1 := by simp; omega
        obtain ⟨m', hc', hr', hpw', hf'⟩ := alloc_room hlkAl hlkR hlkA hz hown hrt hft
          (by simp; omega) hlt d
        obtain ⟨b, hB1⟩ := hr'.some_of_lt (i := (es ++ List.replicate t (leaves c structs m q)).length)
          (by simp)
        subst hB1
        have hqb : q.root ≠ .blk b := by
          rcases hnew with e | hf
          · exact hqB b e.symm
          · intro e
            have h0 : (readMem m ⟨.blk b, q.steps⟩).isSome := by rw [← e]; exact hq0
            have h1 := readMem_prefix (s := []) (t := q.steps) (r := .blk b) (by simpa using h0)
            rw [readMem_blk_root] at h1
            have := hfresh.lt h1
            have := hf b rfl
            omega
        have hpwm : PWrites (opW c m o) m m' := pw_trans_fresh hfresh (pw_trans_fresh hfresh hpw1 hpwt
          (opW_next hr hr1 hnew)) (by rw [opW_congr (m := m1) (m' := mt) (by rw [hrt.elems, hr1.elems])] at hpw'; exact hpw')
          (opW_next hr hr1 hnew)
        have hqfix : ∀ s, (readMem m (pathApp q s)).isSome → readMem m' (pathApp q s) = readMem m (pathApp q s) :=
          fun s hs => hpwm.2 _ (qW_apart hr hqo hqB s) hs
        have hlq : leaves c structs m' q = leaves c structs m q :=
          List.map_congr_left (fun w hw => hqfix _ (hq w hw))
        generalize hj : (es ++ List.replicate t (leaves c structs m q)).length = j at hr' hc'
        generalize hl1 : (lE.set "_i" (.u32 (UInt32.ofNat t))).set "_r" (atV (some b) j) = l1
        have hjL : j < (es ++ List.replicate t (leaves c structs m q) ++ [zrow c structs]).length := by
          rw [← hj]; simp
        have hrL : l1.get? "_r" = some (.ptr (elemP b j)) := by
          rw [← hl1]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hrr)
        have hvL : l1.get? "val" = some (.ptr q) := by
          rw [← hl1, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide),
            Env.get?_set_ne _ (by decide)]; exact hval
        refine ex_call_to (by rw [Env.get?_set_ne _ (by decide)]; exact hrr) (Tpool.args_eval0 hown hparT) hc' ?_
        rw [hl1]
        show Ex _ _ ([] ++ copyAt structs (.deref "_r") (.deref "val") (.strct c.elem)) _ _
        rw [List.nil_append, ← List.append_nil (copyAt structs _ _ _)]
        refine copy_row hz.1 hr' hjL (resolve_deref_chain hrL) (resolve_deref_chain hvL)
          (fun s u => overlaps_of_root_ne (by simpa [pathApp, elemP] using Ne.symm hqb))
          (fun w hw => by rw [hqfix _ (hq w hw)]; exact hq w hw)
          (fun m'' hr'' hpw'' hf'' _ => ex_nil ⟨rfl, m'', l1, rfl, ?_, ?_, hf'' hf', fun y h1 h2 => ?_, by rw [hrL]; rfl⟩)
        · rw [← hj, set_last, hlq] at hr''
          rw [List.replicate_succ', ← List.append_assoc]; exact hr''
        · rw [opW_congr (m := m1) (m' := mt) (by rw [hrt.elems, hr1.elems])] at hpw'
          exact (hpwt.trans hpw').trans ((PWrites.rowW_blk hpw'').mono (fun w e => e ▸ opW_blk hr1 rfl))
        · rw [← hl1, Env.get?_set_ne _ h2, Env.get?_set_ne _ h1]; exact hlE y h1 h2
      · refine ⟨m1, _, rfl, by simpa using hr1, PWrites.refl _ m1, hfr1, fun y _ _ => rfl, ?_⟩
        rw [Env.get?_set_ne _ (by decide)]; exact hsr
      · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hrr⟩
        rw [toStore_setLocal]
        have hparT : (lE.set "_i" (.u32 (UInt32.ofNat k.toNat))).get? "parent" = some (.ptr o) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]
          exact hpar
        have holdT : (lE.set "_i" (.u32 (UInt32.ofNat k.toNat))).get? "_old" = some (.u32 (UInt32.ofNat es.length)) := by
          rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide)]; exact get_set_self' hso
        have hF := find_spec hlkF hown hrt (UInt32.ofNat es.length) (d + 2)
        rw [u32_toNat (by omega)] at hF
        refine ex_call_to (by rw [Env.get?_set_ne _ (by decide)]; exact hrr)
          (args_eval_e (c := c) hparT (ev_var holdT)) hF ?_
        refine ex_ret (x_ret_some (ev_var (get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hrr))))
          ⟨_, rfl, ?_, hrt, hpwt, hft⟩
        simp only [Mem.toStore_toMem, List.length_append, List.length_replicate]
        exact find_old)
    exact ⟨mf, vf, hc', hP⟩
  refine ⟨mf, B1, mx1, by rw [hcall, hvf], hRf, hmx1, pw_trans_fresh hfresh hpw1 hpwf (opW_next hr hr1 hnew),
    hff, hnew⟩

end Amcc.Gen.Tary
