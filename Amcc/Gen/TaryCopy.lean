import Amcc.Gen.TaryAllocN
import Amcc.Gen.ThashInsert

/-!
# `Tary`: `Setary` (card `tary-rest`)

`Setary(rhs)`, for a row-owned field: `RemoveAll`, `Reserve(rhs.n)`, then
for each of `rhs`'s rows an `Alloc` (with room) and a copy of the row into
it. With `rhs` another owner, apart from this one, the array ends holding
`rhs`'s rows and `rhs`'s array is unchanged (`setary_spec`); with `rhs` the
owner itself, `RemoveAll` runs first and the array ends empty, as in `amc`
(`setary_self`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Lary (get_set_self' u32_sub u32_add u32_lt u32_le)
open Amcc.Gen.BheapC (pw_trans_fresh)

variable {c : FieldCtx} {structs : List StructDef}

/-- Another owner `r`, its fields and block apart from owner `o`'s. -/
structure SepT (o : Path) (B : Option Nat) (r : Path) (Br : Option Nat) : Prop where
  root : r.root ≠ o.root
  blk : ∀ b, B = some b → r.root ≠ .blk b ∧ Br ≠ some b
  rblk : ∀ b, Br = some b → o.root ≠ .blk b

/-- What `opW c m o` writes leaves `r`'s fields and block alone. -/
theorem sepT_keep {m M : Mem} {o r : Path} {B Br : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hs : SepT o B r Br) (hpw : PWrites (opW c m o) m M) {P : Path}
    (hP : P.root = r.root ∨ ∃ br, Br = some br ∧ P.root = .blk br) (hrd : (readMem m P).isSome) :
    readMem M P = readMem m P := by
  refine hpw.2 P (fun w hw => ?_) hrd
  have hro : ∀ q : Path, q.root = o.root → q.overlaps P = false := fun q hq => by
    apply overlaps_of_root_ne; rw [hq]
    rcases hP with e | ⟨br, hbr, e⟩
    · rw [e]; exact Ne.symm hs.root
    · rw [e]; exact hs.rblk br hbr
  rcases hw with rfl | rfl | rfl | ⟨b, hb, rfl⟩
  · exact hro _ rfl
  · exact hro _ rfl
  · exact hro _ rfl
  · rw [hr.elems] at hb
    have hB : B = some b := by
      cases B with
      | none => simp [blkV] at hb
      | some b' => simp [blkV] at hb; rw [hb]
    apply overlaps_of_root_ne
    show Root.blk b ≠ P.root
    rcases hP with e | ⟨br, hbr, e⟩
    · rw [e]; exact Ne.symm (hs.blk b hB).1
    · rw [e]; intro e'; cases e'; exact (hs.blk b hB).2 hbr

/-- `r`'s array, through a change that leaves `r`'s fields and block alone. -/
theorem rep_keep {m M : Mem} {r : Path} {Br : Option Nat} {mxr : Nat} {esr : List Row}
    (hrr : RepB c structs m r Br mxr esr)
    (hk : ∀ P : Path, (P.root = r.root ∨ ∃ br, Br = some br ∧ P.root = .blk br) → (readMem m P).isSome →
      readMem M P = readMem m P) :
    RepB c structs M r Br mxr esr := by
  refine rep_reads r Br mxr esr m M (fun P hP => ?_) hrr
  rcases hP with rfl | rfl | rfl | ⟨b, hb, i, hi, rfl | ⟨w, hw, rfl⟩⟩
  · exact hk _ (Or.inl rfl) (by show (rdP m r (nF c)).isSome; rw [hrr.n]; rfl)
  · exact hk _ (Or.inl rfl) (by show (rdP m r (mF c)).isSome; rw [hrr.max]; rfl)
  · exact hk _ (Or.inl rfl) (by show (rdP m r (eF c)).isSome; rw [hrr.elems]; rfl)
  · exact hk _ (Or.inr ⟨b, hb, rfl⟩) ((hrr.arr b hb).1 i hi).1
  · exact hk _ (Or.inr ⟨b, hb, rfl⟩) (((hrr.arr b hb).1 i hi).2 w hw)

theorem take_set_last {α : Type} (L : List α) (t : Nat) (ht : t < L.length) (z : α) :
    (L.take t ++ [z]).set t L[t] = L.take (t + 1) := by
  have e := set_last (L.take t) z L[t]
  rw [List.length_take, Nat.min_eq_left (by omega)] at e
  rw [e, List.take_succ_eq_append_getElem ht]

/-- **`Setary(rhs)`**, `rhs` another owner `r` apart from this one, `|esr| ≤
2^29`: a trap only when growth is refused; otherwise this array holds
`rhs`'s rows, `rhs`'s array is unchanged, and the writes are in
`opW c m o`. -/
theorem setary_spec {p : Program} (hglob : c.glob = none)
    (hlk : lookupFun p (c.fn "Setary") = .ok (setaryDef c structs))
    (hlkRA : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o r : Path} {B Br : Option Nat} {mx mxr : Nat} {es esr : List Row}
    (hr : RepB c structs m o B mx es) (hrr : RepB c structs m r Br mxr esr) (hs : SepT o B r Br)
    (hfresh : m.Fresh) (hk : esr.length ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 3) m (c.fn "Setary") (argsV c o ++ [.ptr r]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < esr.length) ∨
    ∃ m' B' mx', callAt p (d + 3) m (c.fn "Setary") (argsV c o ++ [.ptr r]) = .ok (m', none) ∧
      RepB c structs m' o B' mx' esr ∧ RepB c structs m' r Br mxr esr ∧ mx ≤ mx' ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh := by
  have hown : OwnerAt c o := by unfold OwnerAt; rw [hglob]; trivial
  have hfr := frame_fnPV (ps := [("rhs", ptrT c.owner)]) (vs := [.ptr r])
    (ls := [u32L "_k", u32L "_i", ptrL "_r" c.elem, arrL c "_rb"]) (op := "Setary") (r := none)
    (body := [ call (c.fn "RemoveAll") c.args
      , set (lv "_k") (rf "rhs" (c.pfN "n"))
      , call (c.fn "Reserve") (c.args ++ [rv "_k"])
      , set (lv "_rb") (rf "rhs" (c.pfN "elems"))
      , .forN "_i" (.var "_k") (blk (setaryBody c structs)) ])
    hown (hr.glob hown) (by simp [FieldCtx.args, hglob, blk, Stmt.block, stmtMentions, exprMentions,
      lvalMentions, call, rv])
    (by simp [u32L, ptrL, arrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("rhs", ptrT c.owner)] [.ptr r]
    [u32L "_k", u32L "_i", ptrL "_r" c.elem, arrL c "_rb"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some (.ptr r) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_k", "_i", "_r", "_rb"], (loc0.get? y).isSome := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [arrL]
    rcases hy with rfl | rfl | rfl | rfl <;> frame_get hown
  -- `RemoveAll`
  obtain ⟨hc0, hr0, hpw0⟩ := removeAll_spec hlkRA hown hr (d + 2)
  generalize hm0 : wrP m o (nF c) (.u32 (UInt32.ofNat 0)) = m0 at hc0 hr0 hpw0
  have hpw0' : PWrites (opW c m o) m m0 := hpw0.mono (fun w e => Or.inr (Or.inl e))
  have hel0 : rdP m0 o (eF c) = rdP m o (eF c) := by rw [hr0.elems, hr.elems]
  have hfr0 : m0.Fresh := by rw [← hm0, wrP_eq_wrAt]; exact wrAt_fresh hfresh _ _
  have hrr0 : RepB c structs m0 r Br mxr esr := rep_keep hrr (fun P hP h => sepT_keep hr hs hpw0' hP h)
  have hn0 : evalExpr (m0.toStore loc0) (rf "rhs" (c.pfN "n")) = .ok (.u32 (UInt32.ofNat esr.length)) :=
    ev_pq hrhs hrr0.n
  have hargs0 : c.args.mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o) := Tpool.args_eval0 hown hpar
  obtain ⟨vk, hvk⟩ := Option.isSome_iff_exists.mp (hsome "_k" (by simp))
  have hxk := x_set_var (p := p) (c := cl p (d + 3)) hvk hn0
  generalize hl1 : loc0.set "_k" (.u32 (UInt32.ofNat esr.length)) = loc1 at hxk
  have g1 : ∀ y, y ≠ "_k" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1k : loc1.get? "_k" = some (.u32 (UInt32.ofNat esr.length)) := by
    rw [← hl1]; exact get_set_self' (hsome "_k" (by simp))
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [g1 _ (by decide)]; exact hpar
  have hargsR : (c.args ++ [rv "_k"]).mapM (evalExpr (m0.toStore loc1)) =
      .ok (argsV c o ++ [.u32 (UInt32.ofNat esr.length)]) := args_eval_e (c := c) hpar1 (ev_var h1k)
  have hlr : (UInt32.ofNat esr.length).toNat = esr.length := u32_toNat (by omega)
  rcases reserve_spec hlkR hlkA hz hown hr0 hfr0 (UInt32.ofNat esr.length) (by simp only [List.length_nil, hlr]; omega)
      (d + 1) with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hroom, hmx1, hpw1, hfr1, -, hnew⟩
  · left
    have h0 : execAt p (cl p (d + 3)) (call (c.fn "RemoveAll") c.args) (m.toStore loc0) =
        .ok (m0.toStore loc0, .normal) := x_call_none hargs0 hc0
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_cons h0 (tp_cons hxk (tp_call hargsR hc)))
    refine ⟨kt', nm, hc', ?_, ?_⟩
    · rw [← hm0, (ThashC.G.wrP_al_ah m o (nF c) _).1, (ThashC.G.wrP_al_ah m o (nF c) _).2] at hgr; exact hgr
    · simpa [hlr] using hlt
  right
  simp only [List.length_nil, Nat.zero_add, hlr] at hroom
  rw [opW_congr hel0] at hpw1
  have hpwm1 : PWrites (opW c m o) m m1 := hpw0'.trans hpw1
  have hnew' : B1 = B ∨ ∀ b', B1 = some b' → m.next ≤ b' := by
    rcases hnew with e | h
    · exact Or.inl e
    · exact Or.inr (fun b' hb' => by have := h b' hb'; rw [← hm0, wrP_next] at this; exact this)
  have hrr1 : RepB c structs m1 r Br mxr esr := rep_keep hrr (fun P hP h => sepT_keep hr hs hpwm1 hP h)
  have hrb : evalExpr (m1.toStore loc1) (rf "rhs" (c.pfN "elems")) = .ok (blkV Br) :=
    ev_pq (by rw [g1 _ (by decide)]; exact hrhs) hrr1.elems
  -- the loop: after `t` rows, `esr.take t`
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mt lE, σ = mt.toStore lE ∧ RepB c structs mt o B1 mx1 (esr.take t) ∧ PWrites (opW c m1 o) m1 mt ∧
      mt.Fresh ∧ (∀ y, y ≠ "_i" → y ≠ "_r" → lE.get? y = (loc1.set "_rb" (blkV Br)).get? y) ∧ (lE.get? "_r").isSome ∧
      (lE.get? "_i").isSome
  obtain ⟨mf, hcall, hRf, hpwf, hff⟩ : ∃ mf, callAt p (d + 3) m (c.fn "Setary") (argsV c o ++ [.ptr r]) =
      .ok (mf, none) ∧ RepB c structs mf o B1 mx1 esr ∧ PWrites (opW c m1 o) m1 mf ∧ mf.Fresh := by
    refine callAt_none (P := fun mf => RepB c structs mf o B1 mx1 esr ∧ PWrites (opW c m1 o) m1 mf ∧ mf.Fresh)
      hlk hfr rfl ?_
    refine ex_call (d := d + 2) hargs0 hc0 (ex_cons hxk (ex_call (d := d + 2) hargsR hc ?_))
    refine s_var (by rw [g1 _ (by decide)]; exact hsome "_rb" (by simp)) hrb ?_
    refine ex_forN_inv (n := esr.length)
      (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "_k" ≠ "_rb" by decide), h1k, hlr])
      I ?_ ?_ ?_
    · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hrr', hii⟩
      rw [toStore_setLocal]
      have hparT : (lE.set "_i" (.u32 (UInt32.ofNat t))).get? "parent" = some (.ptr o) := by
        rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide), Env.get?_set_ne _ (by decide)]
        exact hpar1
      have hlenT : (esr.take t).length = t := by rw [List.length_take]; omega
      obtain ⟨m', hc', hr', hpw', hf'⟩ := alloc_room hlkAl hlkR hlkA hz hown hrt hft
        (by rw [hlenT]; omega) (by rw [hlenT]; omega) d
      rw [hlenT] at hc'
      obtain ⟨b, hB1⟩ := hr'.some_of_lt (i := t) (by simp; omega)
      subst hB1
      obtain ⟨br, hBr⟩ := hrr.some_of_lt ht
      subst hBr
      rw [opW_congr (m := m1) (m' := mt) (by rw [hrt.elems, hr1.elems])] at hpw'
      have hpwm : PWrites (opW c m o) m m' := pw_trans_fresh hfresh hpwm1 (hpwt.trans hpw') (opW_next hr hr1 hnew')
      have hbb : b ≠ br := by
        rcases hnew' with e | hf
        · intro e'; subst e'; exact (hs.blk b e.symm).2 rfl
        · intro e'; subst e'
          have h0 := ((hrr.arr b rfl).1 t (by have := hrr.le; omega)).1
          have h1 := readMem_prefix (s := []) (t := [.idx t]) (r := .blk b) (by simpa [elemP] using h0)
          rw [readMem_blk_root] at h1
          have := hfresh.lt h1; have := hf b rfl; omega
      have hkeepS : ∀ s, (readMem m (pathApp (elemP br t) s)).isSome →
          readMem m' (pathApp (elemP br t) s) = readMem m (pathApp (elemP br t) s) := fun s h =>
        sepT_keep hr hs hpwm (Or.inr ⟨br, rfl, rfl⟩) h
      have hSm := ((hrr.arr br rfl).1 t (by have := hrr.le; omega)).2
      have hrow : leaves c structs m' (elemP br t) = esr[t] := by
        rw [← hrr.rows br rfl t ht]
        exact List.map_congr_left (fun w hw => hkeepS _ (hSm w hw))
      generalize hl2 : (lE.set "_i" (.u32 (UInt32.ofNat t))).set "_r" (atV (some b) t) = l2
      have hrL : l2.get? "_r" = some (.ptr (elemP b t)) := by
        rw [← hl2]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hrr')
      have hrbL : l2.get? "_rb" = some (.ptr ⟨.blk br, []⟩) := by
        rw [← hl2, Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide)]
        exact get_set_self' (by rw [g1 _ (by decide)]; exact hsome "_rb" (by simp))
      have hiL : l2.get? "_i" = some (.u32 (UInt32.ofNat t)) := by
        rw [← hl2, Env.get?_set_ne _ (by decide)]
        exact get_set_self' hii
      refine ex_call_to (by rw [Env.get?_set_ne _ (by decide)]; exact hrr') (Tpool.args_eval0 hown hparT) hc' ?_
      rw [hl2]
      show Ex _ _ ([] ++ copyAt structs (.deref "_r") (at_ "_rb" "_i") (.strct c.elem)) _ _
      rw [List.nil_append, ← List.append_nil (copyAt structs _ _ _)]
      refine copy_row hz.1 hr' (d := t) (by simp; omega) (resolve_deref_chain hrL)
        (resolve_at_n (by omega) hrbL hiL)
        (fun s u => overlaps_of_root_ne (by simp [pathApp, elemP, hbb]))
        (fun w hw => by rw [hkeepS _ (hSm w hw)]; exact hSm w hw)
        (fun m'' hr'' hpw'' hf'' _ => ex_nil ⟨rfl, m'', l2, rfl, ?_, ?_, hf'' hf', fun y h1 h2 => ?_, by rw [hrL]; rfl,
          by rw [hiL]; rfl⟩)
      · rw [hrow, take_set_last esr t ht] at hr''
        exact hr''
      · exact (hpwt.trans hpw').trans ((PWrites.rowW_blk hpw'').mono (fun w e => e ▸ opW_blk hr1 rfl))
      · rw [← hl2, Env.get?_set_ne _ h2, Env.get?_set_ne _ h1]; exact hlE y h1 h2
    · refine ⟨m1, _, rfl, by simpa using hr1, PWrites.refl _ m1, hfr1, fun y _ _ => rfl, ?_, ?_⟩
      · rw [Env.get?_set_ne _ (by decide), g1 _ (by decide)]; exact hsome "_r" (by simp)
      · rw [Env.get?_set_ne _ (by decide), g1 _ (by decide)]; exact hsome "_i" (by simp)
    · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, -, -, -⟩
      refine ex_nil ⟨rfl, ?_, ?_, ?_⟩ <;> rw [toStore_setLocal, Mem.toStore_toMem]
      · rw [List.take_length] at hrt; exact hrt
      · exact hpwt
      · exact hft
  have hpwT : PWrites (opW c m o) m mf := pw_trans_fresh hfresh hpwm1 hpwf (opW_next hr hr1 hnew')
  exact ⟨mf, B1, mx1, hcall, hRf, rep_keep hrr (fun P hP h => sepT_keep hr hs hpwT hP h),
    hmx1, hpwT, hff⟩

/-- **`Setary(parent)`**: `RemoveAll` runs first, so `rhs.n` is then `0` and
the array ends empty (as in `amc`); only `n` is written. -/
theorem setary_self {p : Program} (hglob : c.glob = none)
    (hlk : lookupFun p (c.fn "Setary") = .ok (setaryDef c structs))
    (hlkRA : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hfresh : m.Fresh) (d : Nat) :
    ∃ m', callAt p (d + 3) m (c.fn "Setary") (argsV c o ++ [.ptr o]) = .ok (m', none) ∧
      RepB c structs m' o B mx [] ∧ PWrites (· = fldPath o (nF c)) m m' := by
  have hown : OwnerAt c o := by unfold OwnerAt; rw [hglob]; trivial
  have hfr := frame_fnPV (ps := [("rhs", ptrT c.owner)]) (vs := [.ptr o])
    (ls := [u32L "_k", u32L "_i", ptrL "_r" c.elem, arrL c "_rb"]) (op := "Setary") (r := none)
    (body := [ call (c.fn "RemoveAll") c.args
      , set (lv "_k") (rf "rhs" (c.pfN "n"))
      , call (c.fn "Reserve") (c.args ++ [rv "_k"])
      , set (lv "_rb") (rf "rhs" (c.pfN "elems"))
      , .forN "_i" (.var "_k") (blk (setaryBody c structs)) ])
    hown (hr.glob hown) (by simp [FieldCtx.args, hglob, blk, Stmt.block, stmtMentions, exprMentions,
      lvalMentions, call, rv])
    (by simp [u32L, ptrL, arrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("rhs", ptrT c.owner)] [.ptr o]
    [u32L "_k", u32L "_i", ptrL "_r" c.elem, arrL c "_rb"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some (.ptr o) := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hsk : (loc0.get? "_k").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  have hsb : (loc0.get? "_rb").isSome := by rw [← hloc]; simp only [arrL]; frame_get hown
  obtain ⟨hc0, hr0, hpw0⟩ := removeAll_spec hlkRA hown hr (d + 2)
  generalize hm0 : wrP m o (nF c) (.u32 (UInt32.ofNat 0)) = m0 at hc0 hr0 hpw0
  have hfr0 : m0.Fresh := by rw [← hm0, wrP_eq_wrAt]; exact wrAt_fresh hfresh _ _
  have hargs0 : c.args.mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o) := Tpool.args_eval0 hown hpar
  refine callAt_none (P := fun m' => RepB c structs m' o B mx [] ∧ PWrites (· = fldPath o (nF c)) m m')
    hlk hfr rfl ?_
  refine ex_call (d := d + 2) hargs0 hc0 ?_
  refine s_var hsk (ev_pq hrhs hr0.n) ?_
  have h1k : (loc0.set "_k" (.u32 (UInt32.ofNat ([] : List Row).length))).get? "_k" = some (.u32 (UInt32.ofNat 0)) :=
    get_set_self' hsk
  have hpar1 : (loc0.set "_k" (.u32 (UInt32.ofNat ([] : List Row).length))).get? "parent" = some (.ptr o) := by
    rw [Env.get?_set_ne _ (by decide)]; exact hpar
  rcases reserve_spec hlkR hlkA hz hown hr0 hfr0 (UInt32.ofNat 0) (by simp) (d + 1) with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, -, -, -, -, hsame, -⟩
  · simp at hlt
  obtain ⟨e1, -, -⟩ := hsame (by simp)
  rw [e1] at hc
  refine ex_call (d := d + 2) (args_eval_e (c := c) hpar1 (ev_var h1k)) hc ?_
  refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hsb)
    (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hrhs) hr0.elems) ?_
  have h1k' : (loc0.set "_k" (.u32 0)).get? "_k" = some (.u32 0) := get_set_self' hsk
  refine ex_forN_inv (n := 0)
    (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "_k" ≠ "_rb" by decide), h1k'])
    (fun _ σ => ∃ lE, σ = m0.toStore lE) (fun t σ ht => by omega) ⟨_, rfl⟩ ?_
  rintro σ' ⟨lE, rfl⟩
  refine ex_nil ⟨rfl, ?_, ?_⟩ <;> rw [toStore_setLocal, Mem.toStore_toMem]
  · exact hr0
  · exact hpw0

end Amcc.Gen.Tary
