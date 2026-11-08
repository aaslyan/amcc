import Amcc.Gen.TaryShift
import Amcc.Gen.TaryCopy

/-!
# `Tary`: element spans (card `tier3-last`)

`amc`'s `algo::aryptr<E>` is passed as two values: a pointer to an element
array (`E (*)[…]`, what `Getary` returns: an owner's `elems`) and a count.

* `Src m br esr`: block `br` holds the rows `esr` at its first positions,
  every leaf readable. `SrcV m o rv esr`: the pointer `rv` is such a block
  (apart from the owner `o`), or `NULL` with no rows.
* `getary_spec`: `Getary()` returns `blkV B`; with `N()` and `RepB.srcV` it
  is a source.
* `addary_spec`: `Addary(rhs, |esr|)` is `AllocN(|esr|)` then the copy of the
  source's rows into the new ones (`fill_loop`): the array ends `es ++ esr`.
* `insary_spec`: `Insary(rhs, |esr|, at)` is `AllocNAt` then the same copy:
  `es.take at ++ esr ++ es.drop at`.
* `setary2_spec`: `Setary2(rhs, |esr|)` (row-owned) is `RemoveAll` then
  `Addary`: the array ends `esr`.
* `addary_alias`, `insary_alias`, `setary2_alias`: a non-empty source that is
  the array's own block traps (`amc`'s `tary_alias`).

The source is left as it was in every case.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Tary

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Lary (get_set_self' u32_sub u32_add u32_lt u32_le)
open Amcc.Gen.BheapC (pw_trans_fresh)

variable (c : FieldCtx) (structs : List StructDef)

/-- **A source**: block `br` holds the rows `esr` at its first positions,
every leaf readable. -/
def Src (m : Mem) (br : Nat) (esr : List Row) : Prop :=
  ∀ i (h : i < esr.length), (readMem m (elemP br i)).isSome ∧
    (∀ w ∈ Tpool.Zw structs c.elem, (readMem m (pathApp (elemP br i) w.1)).isSome) ∧
    leaves c structs m (elemP br i) = esr[i]

/-- **A source pointer** for owner `o`: `NULL` with no rows, or a block apart
from `o` holding the rows. -/
def SrcV (m : Mem) (o : Path) (rv : Value) (esr : List Row) : Prop :=
  (rv = .null ∧ esr = []) ∨ ∃ br, rv = .ptr ⟨.blk br, []⟩ ∧ Src c structs m br esr ∧ o.root ≠ .blk br

variable {c structs}

/-! ## Sources -/

/-- A source, through a change that leaves its block alone. -/
theorem Src.keep {m M : Mem} {br : Nat} {esr : List Row} (h : Src c structs m br esr)
    (hk : ∀ P : Path, P.root = .blk br → (readMem m P).isSome → readMem M P = readMem m P) :
    Src c structs M br esr := by
  intro i hi
  obtain ⟨h0, h1, h2⟩ := h i hi
  refine ⟨by rw [hk _ rfl h0]; exact h0, fun w hw => by rw [hk _ rfl (h1 w hw)]; exact h1 w hw, ?_⟩
  rw [← h2]
  exact List.map_congr_left (fun w hw => hk _ rfl (h1 w hw))

/-- Writes within another block leave a source alone. -/
theorem Src.blk {m M : Mem} {b br : Nat} {esr : List Row} (h : Src c structs m br esr)
    (hpw : PWrites (fun w => w = ⟨.blk b, []⟩) m M) (hbb : b ≠ br) : Src c structs M br esr :=
  h.keep (fun P hP hs => hpw.2 P (fun w e => by
    subst e; apply overlaps_of_root_ne; rw [hP]; intro e; cases e; exact hbb rfl) hs)

/-- The writes of an operation on owner `o` (`opW c m o`) leave a source
apart from `o` and from its block alone. -/
theorem Src.opW {m M : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} {br : Nat}
    {esr : List Row} (h : Src c structs m br esr) (hr : RepB c structs m o B mx es)
    (hob : o.root ≠ .blk br) (hal : B ≠ some br) (hpw : PWrites (opW c m o) m M) : Src c structs M br esr :=
  h.keep (fun P hP hs => hpw.2 P (fun w hw => by
    apply overlaps_of_root_ne; rw [hP]
    rcases hw with rfl | rfl | rfl | ⟨b, hb, rfl⟩
    · exact hob
    · exact hob
    · exact hob
    · rw [hr.elems] at hb
      cases B with
      | none => simp [blkV] at hb
      | some b' =>
        simp [blkV] at hb; subst hb
        intro e; cases e; exact hal rfl) hs)

/-- **Another owner's array is a source** (`Getary` of it, with `N`). -/
theorem RepB.srcV {m : Mem} {o r : Path} {Br : Option Nat} {mxr : Nat} {esr : List Row}
    (hrr : RepB c structs m r Br mxr esr) (hob : ∀ br, Br = some br → o.root ≠ .blk br) :
    SrcV c structs m o (blkV Br) esr := by
  cases hB : Br with
  | none =>
    have := hrr.none hB; have := hrr.le
    exact Or.inl ⟨rfl, List.eq_nil_of_length_eq_zero (by omega)⟩
  | some br =>
    refine Or.inr ⟨br, rfl, fun i hi => ?_, hob br hB⟩
    have hA := (hrr.arr br hB).1 i (by have := hrr.le; omega)
    exact ⟨hA.1, hA.2, hrr.rows br hB i hi⟩

/-! ## The copy loop -/

theorem fill_step {α : Type} (pre esr post : List α) (z : α) (t : Nat) (ht : t < esr.length) :
    (pre ++ (esr.take t ++ List.replicate (esr.length - t) z) ++ post).set (pre.length + t) esr[t] =
      pre ++ (esr.take (t + 1) ++ List.replicate (esr.length - (t + 1)) z) ++ post := by
  have hl : (esr.take t).length = t := by rw [List.length_take]; omega
  have e1 : List.replicate (esr.length - t) z = z :: List.replicate (esr.length - (t + 1)) z := by
    rw [show esr.length - t = (esr.length - (t + 1)) + 1 by omega, List.replicate_succ]
  rw [e1, List.take_succ_eq_append_getElem ht]
  simp only [List.append_assoc]
  rw [List.set_append_right _ _ (show pre.length ≤ pre.length + t by omega), Nat.add_sub_cancel_left,
    List.set_append_right _ _ (show (List.take t esr).length ≤ t by omega), hl, Nat.sub_self]
  simp

/-- **The copy loop** (`Addary`'s and `Insary`'s): with the array's block `b`
holding `pre`, `|esr|` cleared rows, `post`, and the source block `br`
holding `esr`, the loop copies `esr` into the cleared rows; it writes only
block `b`. -/
theorem fill_loop {prog : Program} {cc : Cl} {Q : CSubset.Store → Outcome → Prop} {as : List Stmt}
    (hz : (Tpool.Zw structs c.elem).Pairwise (fun a b => Disj a.1 b.1))
    {m1 : Mem} {o : Path} {b br mx1 : Nat} {pre post esr : List Row}
    (hr1 : RepB c structs m1 o (some b) mx1 (pre ++ List.replicate esr.length (zrow c structs) ++ post))
    (hsrc : Src c structs m1 br esr) (hbb : b ≠ br) (hfit : pre.length + esr.length < 2 ^ 32)
    {loc : Env} (hA : loc.get? "_a" = some (.ptr ⟨.blk b, []⟩)) (hR : loc.get? "rhs" = some (.ptr ⟨.blk br, []⟩))
    (hAt : loc.get? "_at" = some (.u32 (UInt32.ofNat pre.length)))
    (hK : loc.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)))
    (hT : (loc.get? "_t").isSome) (hD : (loc.get? "_d").isSome)
    (k : ∀ mf lf, RepB c structs mf o (some b) mx1 (pre ++ esr ++ post) →
      PWrites (fun w => w = ⟨.blk b, []⟩) m1 mf → (m1.Fresh → mf.Fresh) →
      (∀ y, y ≠ "_t" → y ≠ "_d" → lf.get? y = loc.get? y) → Ex prog cc as (mf.toStore lf) Q) :
    Ex prog cc (.forN "_t" (.var "n_elems") (blk (fillBody c structs)) :: as) (m1.toStore loc) Q := by
  let z := zrow c structs
  let I (t : Nat) (σ : CSubset.Store) : Prop :=
    ∃ mt lE, σ = mt.toStore lE ∧
      RepB c structs mt o (some b) mx1 (pre ++ (esr.take t ++ List.replicate (esr.length - t) z) ++ post) ∧
      PWrites (fun w => w = ⟨.blk b, []⟩) m1 mt ∧ (m1.Fresh → mt.Fresh) ∧
      (∀ y, y ≠ "_t" → y ≠ "_d" → lE.get? y = loc.get? y) ∧ (lE.get? "_d").isSome ∧ (lE.get? "_t").isSome
  refine ex_forN_inv (n := esr.length)
    (by simp [evalIndex, Store.getLocal, Mem.toStore, hK, u32_toNat (show esr.length < 2 ^ 32 by omega)]) I ?_ ?_ ?_
  · rintro t σ ht ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, hd, htt⟩
    rw [toStore_setLocal]
    show Ex _ _ ([set (lv "_d") (add (rv "_at") (rv "_t"))] ++
      copyAt structs (at_ "_a" "_d") (at_ "rhs" "_t") (.strct c.elem)) _ _
    simp only [List.cons_append, List.nil_append]
    have haL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_at" = some (.u32 (UInt32.ofNat pre.length)) := by
      rw [Env.get?_set_ne _ (by decide), hlE _ (by decide) (by decide)]; exact hAt
    have htL : (lE.set "_t" (.u32 (UInt32.ofNat t))).get? "_t" = some (.u32 (UInt32.ofNat t)) := get_set_self' htt
    have hDe : evalExpr (mt.toStore (lE.set "_t" (.u32 (UInt32.ofNat t)))) (add (rv "_at") (rv "_t")) =
        .ok (.u32 (UInt32.ofNat (pre.length + t))) := by
      refine ev_bin_ok (by decide) (by decide) (ev_var haL) (ev_var htL) ?_
      show Except.ok (Value.u32 (UInt32.ofNat pre.length + UInt32.ofNat t)) = _
      rw [u32_add (by omega)]
    refine s_var (by rw [Env.get?_set_ne _ (by decide)]; exact hd) hDe ?_
    generalize hm1 : (lE.set "_t" (.u32 (UInt32.ofNat t))).set "_d" (.u32 (UInt32.ofNat (pre.length + t))) = l1
    have hdL : l1.get? "_d" = some (.u32 (UInt32.ofNat (pre.length + t))) := by
      rw [← hm1]; exact get_set_self' (by rw [Env.get?_set_ne _ (by decide)]; exact hd)
    have g1 : ∀ y, y ≠ "_t" → y ≠ "_d" → l1.get? y = loc.get? y := fun y a1 a2 => by
      rw [← hm1, Env.get?_set_ne _ a2, Env.get?_set_ne _ a1]; exact hlE y a1 a2
    have haL1 : l1.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by rw [g1 _ (by decide) (by decide)]; exact hA
    have hrL1 : l1.get? "rhs" = some (.ptr ⟨.blk br, []⟩) := by rw [g1 _ (by decide) (by decide)]; exact hR
    have htL1 : l1.get? "_t" = some (.u32 (UInt32.ofNat t)) := by
      rw [← hm1, Env.get?_set_ne _ (by decide)]; exact htL
    have hst := hsrc.blk hpwt hbb
    obtain ⟨-, hSr, hSl⟩ := hst t ht
    have hlenT : (pre ++ (esr.take t ++ List.replicate (esr.length - t) z) ++ post).length =
        pre.length + esr.length + post.length := by simp; omega
    rw [← List.append_nil (copyAt structs _ _ _)]
    refine copy_row hz hrt (d := pre.length + t) (by rw [hlenT]; omega) (resolve_at_n (by omega) haL1 hdL)
      (resolve_at_n (by omega) hrL1 htL1) (fun s u => overlaps_of_root_ne (by simp [pathApp, elemP, hbb]))
      hSr (fun m' hr' hpw' hf' _ => ex_nil ⟨rfl, m', l1, rfl, ?_, ?_, fun h => hf' (hft h), g1, by rw [hdL]; rfl,
        by rw [htL1]; rfl⟩)
    · rw [hSl, fill_step pre esr post z t ht] at hr'
      exact hr'
    · exact hpwt.trans (PWrites.rowW_blk hpw')
  · refine ⟨m1, loc, rfl, ?_, PWrites.refl _ m1, id, fun y _ _ => rfl, hD, hT⟩
    simpa using hr1
  · rintro σ' ⟨mt, lE, rfl, hrt, hpwt, hft, hlE, -, -⟩
    rw [toStore_setLocal]
    rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil] at hrt
    exact k mt _ hrt hpwt hft (fun y a1 a2 => by rw [Env.get?_set_ne _ a1]; exact hlE y a1 a2)

/-! ## The alias check -/

theorem x_alias {prog : Program} {cc : Cl} {σ : CSubset.Store} {β : Bool}
    (hk : evalExpr σ (lt (u32l 0) (rv "n_elems")) = .ok (.bool β))
    (hne : β = true → evalExpr σ (eq (rv "rhs") (c.rpf "elems")) = .ok (.bool false)) :
    execAt prog cc (aliasChk c) σ = .ok (σ, .normal) := by
  unfold aliasChk when
  cases β
  · exact x_when_false hk
  · rw [x_when_true hk]
    show execAt prog cc (Stmt.block [Stmt.when _ _]) σ = _
    rw [x_block_cons (x_when_false (hne rfl))]; rfl

theorem tp_alias {prog : Program} {cc : Cl} {as : List Stmt} {m : Mem} {loc : Env}
    (hk : evalExpr (m.toStore loc) (lt (u32l 0) (rv "n_elems")) = .ok (.bool true))
    (he : evalExpr (m.toStore loc) (eq (rv "rhs") (c.rpf "elems")) = .ok (.bool true)) :
    Tp prog cc (aliasChk c :: as) (m.toStore loc) := by
  unfold aliasChk
  refine tp_when hk ?_
  simp only [if_true, List.cons_append, List.nil_append]
  refine tp_when he ?_
  simp only [if_true, List.cons_append, List.nil_append]
  exact tp_head rfl

theorem ev_pos {m : Mem} {loc : Env} {k : UInt32} (hk : loc.get? "n_elems" = some (.u32 k)) :
    evalExpr (m.toStore loc) (lt (u32l 0) (rv "n_elems")) = .ok (.bool (decide (0 < k.toNat))) := by
  refine (ev_bin_ok (by decide) (by decide) rfl (ev_var hk) rfl).trans ?_
  simp [UInt32.lt_iff_toNat_lt]

/-- The alias test, on a source that is not the block. -/
theorem ev_noalias {m : Mem} {loc : Env} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} {br : Nat}
    (hr : RepB c structs m o B mx es) (hpar : loc.get? "parent" = some (.ptr o))
    (hrhs : loc.get? "rhs" = some (.ptr ⟨.blk br, []⟩)) (hal : B ≠ some br) :
    evalExpr (m.toStore loc) (eq (rv "rhs") (c.rpf "elems")) = .ok (.bool false) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hrhs) (ev_pq hpar hr.elems) ?_
  cases B with
  | none => rfl
  | some b =>
    have hb : br ≠ b := fun e => hal (by rw [e])
    simp [evalBin, blkV, hb]

/-- The alias test, on the block itself. -/
theorem ev_alias {m : Mem} {loc : Env} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hpar : loc.get? "parent" = some (.ptr o))
    (hrhs : loc.get? "rhs" = some (blkV B)) :
    evalExpr (m.toStore loc) (eq (rv "rhs") (c.rpf "elems")) = .ok (.bool true) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hrhs) (ev_pq hpar hr.elems) ?_
  cases B <;> simp [evalBin, blkV]

/-! ## `Getary` -/

/-- **`Getary()`**: the block (`NULL` before the first growth); nothing is written. -/
theorem getary_spec {p : Program} (hlk : lookupFun p (c.fn "Getary") = .ok (getaryDef c))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (d : Nat) :
    callAt p d m (c.fn "Getary") (argsV c o) = .ok (m, some (blkV B)) := by
  obtain ⟨loc, hfr, hpar⟩ := reader_frame (c := c) hown (hr.glob hown) (op := "Getary") (r := some (spanT c))
    (body := [ret (c.rpf "elems")]) rfl
  obtain ⟨m', v, hc, e1, e2⟩ := callAt_some (P := fun m' v => m' = m ∧ v = blkV B) hlk hfr rfl
    (ex_ret (x_ret_some (ev_pq hpar hr.elems)) ⟨_, rfl, by rw [Mem.toStore_toMem], rfl⟩)
  rw [e1, e2] at hc; exact hc

/-! ## `Addary` -/

def addarySS : List Stmt :=
  [ aliasChk c
  , set (lv "_at") (c.rpf "n")
  , callTo "_r" (c.fn "AllocN") (c.args ++ [rv "n_elems"])
  , set (lv "_a") (c.rpf "elems")
  , .forN "_t" (.var "n_elems") (blk (fillBody c structs))
  , ret (rv "_r") ]

theorem addary_body : (addaryDef c structs).body = Stmt.block (addarySS (c := c) (structs := structs)) := rfl

/-- The frame `Addary` and `Insary` start from. -/
theorem span_frame {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) {op : String} {ps : List (Ident × ValTy)} {r : Option ValTy}
    {body : List Stmt} (hm : stmtMentions "parent" (blk body) = true) {vs : List Value}
    (hlen : ps.length = vs.length) :
    buildFrame m (c.fnP op ps r (spanLs c) body) (argsV c o ++ vs) = .ok (frameOfV c o ps vs (spanLs c)) :=
  frame_fnPV hown (hr.glob hown) hm (by simp [spanLs, u32L, ptrL, arrL, nul, LocalDef.zeroed, ConstInit]) hlen

/-- **`Addary(rhs, n)` on its own block** (`n > 0`): a trap. -/
theorem addary_alias {p : Program} (hlk : lookupFun p (c.fn "Addary") = .ok (addaryDef c structs))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (k : UInt32) (hk : 0 < k.toNat) (d : Nat) :
    ∃ kt, callAt p d m (c.fn "Addary") (argsV c o ++ [blkV B, .u32 k]) = .error (.trap kt) := by
  have hfr := span_frame (op := "Addary") (ps := [("rhs", spanT c), ("n_elems", .scalar .u32)])
    (r := some c.eT) (body := addarySS (c := c) (structs := structs)) (vs := [blkV B, .u32 k]) hown hr rfl rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32)] [blkV B, .u32 k] (spanLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some (blkV B) := by rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hpos := ev_pos (m := m) hkv
  rw [show decide (0 < k.toNat) = true by simp [hk]] at hpos
  exact callAt_tp hlk hfr addary_body (tp_alias hpos (ev_alias hr hpar hrhs))

/-- **`Addary(rhs, |esr|)`**, `rhs` a source apart from this array (`SrcV`;
not its own block unless `esr = []`), `|es| + |esr| ≤ 2^29`: a trap only when
growth is refused; otherwise the array ends `es ++ esr`, the result is the
first new element (`NULL` when none), the source is unchanged, and the
writes are in `opW c m o`. -/
theorem addary_spec {p : Program} (hlk : lookupFun p (c.fn "Addary") = .ok (addaryDef c structs))
    (hlkN : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh)
    {sv : Value} {esr : List Row} (hsrc : SrcV c structs m o sv esr) (hal : esr = [] ∨ sv ≠ blkV B)
    (hk : es.length + esr.length ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 4) m (c.fn "Addary") (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length)]) =
      .error (.trap kt) ∧ m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + esr.length) ∨
    ∃ m' B' mx', callAt p (d + 4) m (c.fn "Addary") (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length)]) =
        .ok (m', some (if esr.length = 0 then .null else atV B' es.length)) ∧
      RepB c structs m' o B' mx' (es ++ esr) ∧ mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') ∧ (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs m' br esr) := by
  have hfr := span_frame (op := "Addary") (ps := [("rhs", spanT c), ("n_elems", .scalar .u32)])
    (r := some c.eT) (body := addarySS (c := c) (structs := structs))
    (vs := [sv, .u32 (UInt32.ofNat esr.length)]) hown hr rfl rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32)]
    [sv, .u32 (UInt32.ofNat esr.length)] (spanLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some sv := by rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)) := by
    rw [← hloc]; simp only [spanLs, arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_at", "_t", "_d", "_r", "_a"], (loc0.get? y).isSome := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [spanLs, arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hKn : (UInt32.ofNat esr.length).toNat = esr.length := u32_toNat (by omega)
  have hlen := hr.len32
  -- the alias check passes
  have hx0 : ∀ cc, execAt p cc (aliasChk c) (m.toStore loc0) = .ok (m.toStore loc0, .normal) := fun cc =>
    x_alias (ev_pos hkv) (fun h => by
      rw [hKn] at h
      rcases hsrc with ⟨-, rfl⟩ | ⟨br, rfl, -, -⟩
      · simp at h
      · refine ev_noalias hr hpar hrhs (fun e => ?_)
        rcases hal with rfl | hne
        · simp at h
        · exact hne (by rw [e]; rfl))
  -- `_at = n`
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hsome "_at" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p (d + 4)) hv0 (ev_pq hpar hr.n)
  generalize hl1 : loc0.set "_at" (.u32 (UInt32.ofNat es.length)) = loc1 at hx1
  have g1 : ∀ y, y ≠ "_at" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [g1 _ (by decide)]; exact hpar
  have hargsN : (c.args ++ [rv "n_elems"]).mapM (evalExpr (m.toStore loc1)) =
      .ok (argsV c o ++ [.u32 (UInt32.ofNat esr.length)]) :=
    args_eval_e (c := c) hpar1 (ev_var (by rw [g1 _ (by decide)]; exact hkv))
  rcases allocN_spec hlkN hlkAl hlkR hlkA hlkF hz hown hr hfresh (UInt32.ofNat esr.length) (by rw [hKn]; exact hk) d with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hmx1, hpw1, hfr1, hnew⟩
  · left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr addary_body
      (tp_cons (hx0 _) (tp_cons hx1 (tp_call hargsN hc)))
    exact ⟨kt', nm, hc', hgr, by rw [hKn] at hlt; exact hlt⟩
  right
  rw [hKn] at hc hr1
  -- the source after `AllocN`
  have hsrc1 : ∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs m1 br esr := by
    intro br e
    rcases hsrc with ⟨e', rfl⟩ | ⟨br', e', hs, hob⟩
    · intro i hi; simp at hi
    · rw [e] at e'; cases e'
      by_cases he : esr = []
      · subst he; intro i hi; simp at hi
      have hal' : B ≠ some br := by
        rcases hal with h | h
        · exact absurd h he
        · intro hB; exact h (by rw [e, hB]; rfl)
      exact hs.opW hr hob hal' hpw1
  generalize hR1 : (if esr.length = 0 then Value.null else atV B1 es.length) = r1 at hc
  obtain ⟨mf, vf, hcall, hvf, hRf, hpwf, hff, hsf⟩ := callAt_some (P := fun mf vf =>
      vf = r1 ∧ RepB c structs mf o B1 mx1 (es ++ esr) ∧ PWrites (opW c m1 o) m1 mf ∧ mf.Fresh ∧
        (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs mf br esr)) hlk hfr addary_body (by
    refine ex_cons (hx0 _) (ex_cons hx1 ?_)
    refine ex_call_to (by rw [g1 _ (by decide)]; exact hsome "_r" (by simp)) hargsN hc ?_
    generalize hl2 : loc1.set "_r" r1 = loc2
    have g2 : ∀ y, y ≠ "_r" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2r : loc2.get? "_r" = some r1 := by
      rw [← hl2]; exact get_set_self' (by rw [g1 _ (by decide)]; exact hsome "_r" (by simp))
    have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [g2 _ (by decide)]; exact hpar1
    -- the end: `return _r`
    have fin : ∀ mF lF, RepB c structs mF o B1 mx1 (es ++ esr) → PWrites (opW c m1 o) m1 mF → mF.Fresh →
        (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs mF br esr) → lF.get? "_r" = some r1 →
        Ex p (cl p (d + 4)) [ret (rv "_r")] (mF.toStore lF) (fun σ out => ∃ v, outV out = some v ∧
          (v = r1 ∧ RepB c structs σ.toMem o B1 mx1 (es ++ esr) ∧ PWrites (opW c m1 o) m1 σ.toMem ∧
            σ.toMem.Fresh ∧ (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs σ.toMem br esr))) := by
      intro mF lF hrF hpwF hfF hsF hrr
      refine ex_ret (x_ret_some (ev_var hrr)) ⟨_, rfl, rfl, ?_⟩
      rw [Mem.toStore_toMem]; exact ⟨hrF, hpwF, hfF, hsF⟩
    by_cases hk0 : esr = []
    · subst hk0
      cases B1 with
      | none =>
        refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
          (ev_pq hpar2 hr1.elems) ?_
        refine ex_forN_inv (n := 0)
          (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "n_elems" ≠ "_a" by decide),
            g2 _ (show "n_elems" ≠ "_r" by decide), g1 _ (show "n_elems" ≠ "_at" by decide), hkv])
          (fun _ σ => ∃ lE, σ = m1.toStore lE ∧ lE.get? "_r" = some r1) (fun t σ ht => by omega)
          ⟨_, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact h2r⟩ ?_
        rintro σ' ⟨lE, rfl, hlr⟩
        rw [toStore_setLocal]
        exact fin m1 (lE.set "_t" (.u32 (UInt32.ofNat 0))) hr1 (PWrites.refl _ m1) hfr1
          (fun br e i hi => by simp at hi) (by rw [Env.get?_set_ne _ (by decide)]; exact hlr)
      | some b =>
        refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
          (ev_pq hpar2 hr1.elems) ?_
        refine ex_forN_inv (n := 0)
          (by simp [evalIndex, Store.getLocal, Mem.toStore, Env.get?_set_ne _ (show "n_elems" ≠ "_a" by decide),
            g2 _ (show "n_elems" ≠ "_r" by decide), g1 _ (show "n_elems" ≠ "_at" by decide), hkv])
          (fun _ σ => ∃ lE, σ = m1.toStore lE ∧ lE.get? "_r" = some r1) (fun t σ ht => by omega)
          ⟨_, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact h2r⟩ ?_
        rintro σ' ⟨lE, rfl, hlr⟩
        rw [toStore_setLocal]
        exact fin m1 (lE.set "_t" (.u32 (UInt32.ofNat 0))) hr1 (PWrites.refl _ m1) hfr1
          (fun br e i hi => by simp at hi) (by rw [Env.get?_set_ne _ (by decide)]; exact hlr)
    -- a non-empty source: a block
    obtain ⟨br, rfl, hs0, hob⟩ : ∃ br, sv = .ptr ⟨.blk br, []⟩ ∧ Src c structs m br esr ∧ o.root ≠ .blk br := by
      rcases hsrc with ⟨-, h⟩ | h
      · exact absurd h hk0
      · exact h
    have hs1 := hsrc1 br rfl
    obtain ⟨b, hB1⟩ := hr1.some_of_lt (i := es.length) (by simp; exact List.length_pos_iff.mpr hk0)
    subst hB1
    have hbb : b ≠ br := by
      rcases hnew with e | hf
      · intro e'; subst e'
        rcases hal with h | h
        · exact hk0 h
        · exact h (by rw [← e]; rfl)
      · intro e'; subst e'
        have h0 := (hs0 0 (List.length_pos_iff.mpr hk0)).1
        have h1 := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk b) (by simpa [elemP] using h0)
        rw [readMem_blk_root] at h1
        have := hfresh.lt h1; have := hf b rfl; omega
    refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
      (ev_pq hpar2 (rd_elems hr1 rfl)) ?_
    generalize hl3 : loc2.set "_a" (.ptr ⟨.blk b, []⟩) = loc3
    have g3 : ∀ y, y ≠ "_a" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have hblk : opW c m1 o ⟨.blk b, []⟩ := opW_blk hr1 rfl
    refine fill_loop (pre := es) (post := []) hz.1 (by simpa using hr1) hs1 hbb (by omega)
      (by rw [← hl3]; exact get_set_self' (by
        rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp)))
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hrhs)
      (by rw [g3 _ (by decide), g2 _ (by decide), ← hl1]; exact get_set_self' (hsome "_at" (by simp)))
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hkv)
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_t" (by simp))
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_d" (by simp)) ?_
    intro mF lF hrF hpwF hfF hlF
    rw [List.append_nil] at hrF
    exact fin mF lF hrF (hpwF.mono (fun w e => e ▸ hblk)) (hfF hfr1)
      (fun br' e => by cases e; exact hs1.blk hpwF hbb)
      (by rw [hlF _ (by decide) (by decide), g3 _ (by decide)]; exact h2r))
  rw [hvf] at hcall
  rw [← hR1] at hcall
  exact ⟨mf, B1, mx1, hcall, hRf, hmx1, pw_trans_fresh hfresh hpw1 hpwf (opW_next hr hr1 hnew), hff, hnew, hsf⟩

/-! ## `Insary` -/

def insarySS : List Stmt :=
  [ aliasChk c
  , set (lv "_at") (rv "at")
  , call (c.fn "AllocNAt") (c.args ++ [rv "n_elems", rv "at"])
  , set (lv "_a") (c.rpf "elems")
  , .forN "_t" (.var "n_elems") (blk (fillBody c structs)) ]

theorem insary_body : (insaryDef c structs).body = Stmt.block (insarySS (c := c) (structs := structs)) := rfl

/-- **`Insary(rhs, n, at)` on its own block** (`n > 0`): a trap. -/
theorem insary_alias {p : Program} (hlk : lookupFun p (c.fn "Insary") = .ok (insaryDef c structs))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row} (hown : OwnerAt c o)
    (hr : RepB c structs m o B mx es) (k a : UInt32) (hk : 0 < k.toNat) (d : Nat) :
    ∃ kt, callAt p d m (c.fn "Insary") (argsV c o ++ [blkV B, .u32 k, .u32 a]) = .error (.trap kt) := by
  have hfr := frame_fnPV (ps := [("rhs", spanT c), ("n_elems", .scalar .u32), ("at", .scalar .u32)])
    (ls := insaryLs c) (op := "Insary") (r := none) (body := insarySS (c := c) (structs := structs))
    (vs := [blkV B, .u32 k, .u32 a]) hown (hr.glob hown) rfl
    (by simp [insaryLs, u32L, arrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32), ("at", .scalar .u32)]
    [blkV B, .u32 k, .u32 a] (insaryLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some (blkV B) := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hpos := ev_pos (m := m) hkv
  rw [show decide (0 < k.toNat) = true by simp [hk]] at hpos
  exact callAt_tp hlk hfr insary_body (tp_alias hpos (ev_alias hr hpar hrhs))

/-- **`Insary(rhs, |esr|, at)`**, `rhs` a source as for `Addary`: a trap when
`at > |es|` or growth is refused; otherwise the array ends
`es.take at ++ esr ++ es.drop at`, the source unchanged, the writes in
`opW c m o`. -/
theorem insary_spec {p : Program} (hlk : lookupFun p (c.fn "Insary") = .ok (insaryDef c structs))
    (hlkNA : lookupFun p (c.fn "AllocNAt") = .ok (allocNAtDef c structs))
    (hlkN : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hown : OwnerAt c o) (hr : RepB c structs m o B mx es) (hfresh : m.Fresh)
    {sv : Value} {esr : List Row} (hsrc : SrcV c structs m o sv esr) (hal : esr = [] ∨ sv ≠ blkV B)
    (a : UInt32) (hk : es.length + esr.length ≤ 2 ^ 29) (d : Nat) :
    (es.length < a.toNat ∧ ∃ kt, callAt p (d + 5) m (c.fn "Insary")
      (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length), .u32 a]) = .error (.trap kt)) ∨
    (a.toNat ≤ es.length ∧ ∃ kt nm, callAt p (d + 5) m (c.fn "Insary")
      (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length), .u32 a]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < es.length + esr.length) ∨
    (a.toNat ≤ es.length ∧ ∃ m' B' mx', callAt p (d + 5) m (c.fn "Insary")
        (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length), .u32 a]) = .ok (m', none) ∧
      RepB c structs m' o B' mx' (es.take a.toNat ++ esr ++ es.drop a.toNat) ∧ mx ≤ mx' ∧
      PWrites (opW c m o) m m' ∧ m'.Fresh ∧ (B' = B ∨ ∀ b', B' = some b' → m.next ≤ b') ∧
      (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs m' br esr)) := by
  have hfr := frame_fnPV (ps := [("rhs", spanT c), ("n_elems", .scalar .u32), ("at", .scalar .u32)])
    (ls := insaryLs c) (op := "Insary") (r := none) (body := insarySS (c := c) (structs := structs))
    (vs := [sv, .u32 (UInt32.ofNat esr.length), .u32 a]) hown (hr.glob hown) rfl
    (by simp [insaryLs, u32L, arrL, nul, LocalDef.zeroed, ConstInit]) rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32), ("at", .scalar .u32)]
    [sv, .u32 (UInt32.ofNat esr.length), .u32 a] (insaryLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hrhs : loc0.get? "rhs" = some sv := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)) := by
    rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hav : loc0.get? "at" = some (.u32 a) := by rw [← hloc]; simp only [insaryLs, arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_at", "_t", "_d", "_a"], (loc0.get? y).isSome := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [insaryLs, arrL]
    rcases hy with rfl | rfl | rfl | rfl <;> frame_get hown
  have hKn : (UInt32.ofNat esr.length).toNat = esr.length := u32_toNat (by omega)
  have hx0 : ∀ cc, execAt p cc (aliasChk c) (m.toStore loc0) = .ok (m.toStore loc0, .normal) := fun cc =>
    x_alias (ev_pos hkv) (fun h => by
      rw [hKn] at h
      rcases hsrc with ⟨-, rfl⟩ | ⟨br, rfl, -, -⟩
      · simp at h
      · refine ev_noalias hr hpar hrhs (fun e => ?_)
        rcases hal with rfl | hne
        · simp at h
        · exact hne (by rw [e]; rfl))
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hsome "_at" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p (d + 5)) hv0 (ev_var (m := m) hav)
  generalize hl1 : loc0.set "_at" (.u32 a) = loc1 at hx1
  have g1 : ∀ y, y ≠ "_at" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have hpar1 : loc1.get? "parent" = some (.ptr o) := by rw [g1 _ (by decide)]; exact hpar
  have hargsN : (c.args ++ [rv "n_elems", rv "at"]).mapM (evalExpr (m.toStore loc1)) =
      .ok (argsV c o ++ [.u32 (UInt32.ofNat esr.length), .u32 a]) := by
    have e1 := ev_var (m := m) (show loc1.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)) by
      rw [g1 _ (by decide)]; exact hkv)
    have e2 := ev_var (m := m) (show loc1.get? "at" = some (.u32 a) by rw [g1 _ (by decide)]; exact hav)
    unfold FieldCtx.args argsV
    cases c.glob with
    | none => exact mapM_evalExpr_cons (ev_var hpar1) (mapM_evalExpr_cons e1 (mapM_evalExpr_cons e2 rfl))
    | some _ => exact mapM_evalExpr_cons e1 (mapM_evalExpr_cons e2 rfl)
  rcases allocNAt_spec hlkNA hlkN hlkAl hlkR hlkA hlkF hz hown hr hfresh (UInt32.ofNat esr.length) a
      (by rw [hKn]; exact hk) d with
    ⟨hb, kt, hc⟩ | ⟨hat, kt, nm, hc, hgr, hlt⟩ | ⟨hat, m1, B1, mx1, hc, hr1, hmx1, hpw1, hfr1, hnew⟩
  · left
    exact ⟨hb, callAt_tp hlk hfr insary_body (tp_cons (hx0 _) (tp_cons hx1 (tp_call hargsN hc)))⟩
  · right; left
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr insary_body (tp_cons (hx0 _) (tp_cons hx1 (tp_call hargsN hc)))
    exact ⟨hat, kt', nm, hc', hgr, by rw [hKn] at hlt; exact hlt⟩
  right; right
  refine ⟨hat, ?_⟩
  rw [hKn] at hr1
  have hsrc1 : ∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs m1 br esr := by
    intro br e
    rcases hsrc with ⟨e', rfl⟩ | ⟨br', e', hs, hob⟩
    · intro i hi; simp at hi
    · rw [e] at e'; cases e'
      by_cases he : esr = []
      · subst he; intro i hi; simp at hi
      have hal' : B ≠ some br := by
        rcases hal with h | h
        · exact absurd h he
        · intro hB; exact h (by rw [e, hB]; rfl)
      exact hs.opW hr hob hal' hpw1
  let R := es.take a.toNat ++ esr ++ es.drop a.toNat
  obtain ⟨mf, hcall, hRf, hpwf, hff, hsf⟩ := callAt_none (P := fun mf =>
      RepB c structs mf o B1 mx1 R ∧ PWrites (opW c m1 o) m1 mf ∧ mf.Fresh ∧
        (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs mf br esr)) hlk hfr insary_body (by
    refine ex_cons (hx0 _) (ex_cons hx1 ?_)
    refine ex_call (d := d + 4) hargsN hc ?_
    generalize hl2 : loc1 = loc2
    have g2 : ∀ y, y ≠ "_r" → loc2.get? y = loc1.get? y := fun y _ => by rw [hl2]
    have hpar2 : loc2.get? "parent" = some (.ptr o) := by rw [g2 _ (by decide)]; exact hpar1
    refine s_var (by rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp))
      (ev_pq hpar2 hr1.elems) ?_
    generalize hl3 : loc2.set "_a" (blkV B1) = loc3
    have g3 : ∀ y, y ≠ "_a" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have hk3 : loc3.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)) := by
      rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hkv
    by_cases hk0 : esr = []
    · subst hk0
      refine ex_forN_inv (n := 0) (by simp [evalIndex, Store.getLocal, Mem.toStore, hk3])
        (fun _ σ => ∃ lE, σ = m1.toStore lE) (fun t σ ht => by omega) ⟨_, rfl⟩ ?_
      rintro σ' ⟨lE, rfl⟩
      rw [toStore_setLocal]
      refine ex_nil ⟨rfl, ?_⟩
      rw [Mem.toStore_toMem]
      refine ⟨?_, PWrites.refl _ m1, hfr1, fun br e i hi => by simp at hi⟩
      have e : R = es.take a.toNat ++ List.replicate ([] : List Row).length (zrow c structs) ++ es.drop a.toNat := by
        simp [R]
      rw [e]; exact hr1
    obtain ⟨br, rfl, hs0, hob⟩ : ∃ br, sv = .ptr ⟨.blk br, []⟩ ∧ Src c structs m br esr ∧ o.root ≠ .blk br := by
      rcases hsrc with ⟨-, h⟩ | h
      · exact absurd h hk0
      · exact h
    have hs1 := hsrc1 br rfl
    have hpre : (es.take a.toNat).length = a.toNat := by rw [List.length_take]; omega
    obtain ⟨b, hB1⟩ := hr1.some_of_lt (i := a.toNat) (by simp; have := List.length_pos_iff.mpr hk0; omega)
    subst hB1
    have hbb : b ≠ br := by
      rcases hnew with e | hf
      · intro e'; subst e'
        rcases hal with h | h
        · exact hk0 h
        · exact h (by rw [← e]; rfl)
      · intro e'; subst e'
        have h0 := (hs0 0 (List.length_pos_iff.mpr hk0)).1
        have h1 := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk b) (by simpa [elemP] using h0)
        rw [readMem_blk_root] at h1
        have := hfresh.lt h1; have := hf b rfl; omega
    have hblk : opW c m1 o ⟨.blk b, []⟩ := opW_blk hr1 rfl
    refine fill_loop (pre := es.take a.toNat) (post := es.drop a.toNat) hz.1 hr1 hs1 hbb (by rw [hpre]; omega)
      (by rw [← hl3]; exact get_set_self' (by
        rw [g2 _ (by decide), g1 _ (by decide)]; exact hsome "_a" (by simp)))
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hrhs)
      (by rw [g3 _ (by decide), g2 _ (by decide), ← hl1, hpre, UInt32.ofNat_toNat]
          exact get_set_self' (hsome "_at" (by simp)))
      hk3
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_t" (by simp))
      (by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact hsome "_d" (by simp)) ?_
    intro mF lF hrF hpwF hfF hlF
    refine ex_nil ⟨rfl, ?_⟩
    rw [Mem.toStore_toMem]
    exact ⟨hrF, hpwF.mono (fun w e => e ▸ hblk), hfF hfr1, fun br' e => by cases e; exact hs1.blk hpwF hbb⟩)
  exact ⟨mf, B1, mx1, hcall, hRf, hmx1, pw_trans_fresh hfresh hpw1 hpwf (opW_next hr hr1 hnew), hff, hnew, hsf⟩

/-! ## `Setary2` -/

/-- **`Setary2(rhs, n)` on its own block** (`n > 0`): `RemoveAll`, then
`Addary`'s trap. -/
theorem setary2_alias {p : Program} (hglob : c.glob = none)
    (hlk : lookupFun p (c.fn "Setary2") = .ok (setary2Def c))
    (hlkRA : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    (hlkAd : lookupFun p (c.fn "Addary") = .ok (addaryDef c structs))
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (k : UInt32) (hk : 0 < k.toNat) (d : Nat) :
    ∃ kt, callAt p (d + 2) m (c.fn "Setary2") (argsV c o ++ [blkV B, .u32 k]) = .error (.trap kt) := by
  have hown : OwnerAt c o := by unfold OwnerAt; rw [hglob]; trivial
  have hfr := frame_fnPV (ps := [("rhs", spanT c), ("n_elems", .scalar .u32)]) (vs := [blkV B, .u32 k])
    (ls := []) (op := "Setary2") (r := none)
    (body := [call (c.fn "RemoveAll") c.args, call (c.fn "Addary") (c.args ++ [rv "rhs", rv "n_elems"])])
    hown (hr.glob hown) (by simp [FieldCtx.args, hglob, blk, Stmt.block, stmtMentions, exprMentions,
      lvalMentions, call, rv]) (by simp) rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32)] [blkV B, .u32 k] [] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrhs : loc0.get? "rhs" = some (blkV B) := by rw [← hloc]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 k) := by rw [← hloc]; frame_get hown
  obtain ⟨hc0, hr0, -⟩ := removeAll_spec hlkRA hown hr (d + 1)
  have hargs0 : c.args.mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o) := Tpool.args_eval0 hown hpar
  obtain ⟨kt, hc1⟩ := addary_alias hlkAd hown hr0 k hk (d + 1)
  have hargs1 : (c.args ++ [rv "rhs", rv "n_elems"]).mapM
      (evalExpr ((wrP m o (nF c) (.u32 (UInt32.ofNat 0))).toStore loc0)) = .ok (argsV c o ++ [blkV B, .u32 k]) := by
    unfold FieldCtx.args argsV
    rw [hglob]
    exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons (ev_var hrhs) (mapM_evalExpr_cons (ev_var hkv) rfl))
  have h0 : execAt p (cl p (d + 2)) (call (c.fn "RemoveAll") c.args) (m.toStore loc0) =
      .ok ((wrP m o (nF c) (.u32 (UInt32.ofNat 0))).toStore loc0, .normal) := x_call_none hargs0 hc0
  exact callAt_tp hlk hfr rfl (tp_cons h0 (tp_call hargs1 hc1))

/-- **`Setary2(rhs, |esr|)`**, row-owned, `rhs` a source as for `Addary`,
`|esr| ≤ 2^29`: `RemoveAll`, then `Addary`: a trap only when growth is
refused; otherwise the array holds `esr`, the source unchanged, the writes in
`opW c m o`. -/
theorem setary2_spec {p : Program} (hglob : c.glob = none)
    (hlk : lookupFun p (c.fn "Setary2") = .ok (setary2Def c))
    (hlkRA : lookupFun p (c.fn "RemoveAll") = .ok (removeAllDef c))
    (hlkAd : lookupFun p (c.fn "Addary") = .ok (addaryDef c structs))
    (hlkN : lookupFun p (c.fn "AllocN") = .ok (allocNDef c))
    (hlkAl : lookupFun p (c.fn "Alloc") = .ok (allocDef c structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (absReserveDef c structs))
    (hlkF : lookupFun p (c.fn "Find") = .ok (findDef c)) (hz : Tpool.ZOk c structs p)
    {m : Mem} {o : Path} {B : Option Nat} {mx : Nat} {es : List Row}
    (hr : RepB c structs m o B mx es) (hfresh : m.Fresh)
    {sv : Value} {esr : List Row} (hsrc : SrcV c structs m o sv esr) (hal : esr = [] ∨ sv ≠ blkV B)
    (hk : esr.length ≤ 2 ^ 29) (d : Nat) :
    (∃ kt nm, callAt p (d + 5) m (c.fn "Setary2") (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length)]) =
      .error (.trap kt) ∧ m.al.grant m.ah ⟨.strct c.elem, some nm⟩ = false ∧ mx < esr.length) ∨
    ∃ m' B' mx', callAt p (d + 5) m (c.fn "Setary2") (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length)]) =
        .ok (m', none) ∧
      RepB c structs m' o B' mx' esr ∧ mx ≤ mx' ∧ PWrites (opW c m o) m m' ∧ m'.Fresh ∧
      (∀ br, sv = .ptr ⟨.blk br, []⟩ → Src c structs m' br esr) := by
  have hown : OwnerAt c o := by unfold OwnerAt; rw [hglob]; trivial
  have hfr := frame_fnPV (ps := [("rhs", spanT c), ("n_elems", .scalar .u32)])
    (vs := [sv, .u32 (UInt32.ofNat esr.length)]) (ls := []) (op := "Setary2") (r := none)
    (body := [call (c.fn "RemoveAll") c.args, call (c.fn "Addary") (c.args ++ [rv "rhs", rv "n_elems"])])
    hown (hr.glob hown) (by simp [FieldCtx.args, hglob, blk, Stmt.block, stmtMentions, exprMentions,
      lvalMentions, call, rv]) (by simp) rfl
  generalize hloc : frameOfV c o [("rhs", spanT c), ("n_elems", .scalar .u32)]
    [sv, .u32 (UInt32.ofNat esr.length)] [] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrhs : loc0.get? "rhs" = some sv := by rw [← hloc]; frame_get hown
  have hkv : loc0.get? "n_elems" = some (.u32 (UInt32.ofNat esr.length)) := by rw [← hloc]; frame_get hown
  obtain ⟨hc0, hr0, hpw0⟩ := removeAll_spec hlkRA hown hr (d + 4)
  generalize hm0 : wrP m o (nF c) (.u32 (UInt32.ofNat 0)) = m0 at hc0 hr0 hpw0
  have hpw0' : PWrites (opW c m o) m m0 := hpw0.mono (fun w e => Or.inr (Or.inl e))
  have hel0 : rdP m0 o (eF c) = rdP m o (eF c) := by rw [hr0.elems, hr.elems]
  have hfr0 : m0.Fresh := by rw [← hm0, wrP_eq_wrAt]; exact wrAt_fresh hfresh _ _
  have hsrc0 : SrcV c structs m0 o sv esr := by
    rcases hsrc with h | ⟨br, e, hs, hob⟩
    · exact Or.inl h
    · refine Or.inr ⟨br, e, ?_, hob⟩
      by_cases he : esr = []
      · subst he; intro i hi; simp at hi
      have hal' : B ≠ some br := by
        rcases hal with h | h
        · exact absurd h he
        · intro hB; exact h (by rw [e, hB]; rfl)
      exact hs.opW hr hob hal' hpw0'
  have hargs0 : c.args.mapM (evalExpr (m.toStore loc0)) = .ok (argsV c o) := Tpool.args_eval0 hown hpar
  have hargs1 : (c.args ++ [rv "rhs", rv "n_elems"]).mapM (evalExpr (m0.toStore loc0)) =
      .ok (argsV c o ++ [sv, .u32 (UInt32.ofNat esr.length)]) := by
    unfold FieldCtx.args argsV
    rw [hglob]
    exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons (ev_var hrhs) (mapM_evalExpr_cons (ev_var hkv) rfl))
  rcases addary_spec hlkAd hlkN hlkAl hlkR hlkA hlkF hz hown hr0 hfr0 hsrc0 hal (by simpa using hk) d with
    ⟨kt, nm, hc, hgr, hlt⟩ | ⟨m1, B1, mx1, hc, hr1, hmx1, hpw1, hfr1, hnew, hs1⟩
  · left
    have h0 : execAt p (cl p (d + 5)) (call (c.fn "RemoveAll") c.args) (m.toStore loc0) =
        .ok (m0.toStore loc0, .normal) := x_call_none hargs0 hc0
    obtain ⟨kt', hc'⟩ := callAt_tp hlk hfr rfl (tp_cons h0 (tp_call hargs1 hc))
    refine ⟨kt', nm, hc', ?_, by simpa using hlt⟩
    rw [← hm0, (ThashC.G.wrP_al_ah m o (nF c) _).1, (ThashC.G.wrP_al_ah m o (nF c) _).2] at hgr; exact hgr
  right
  rw [List.nil_append] at hr1
  rw [opW_congr hel0] at hpw1
  obtain ⟨mf, hcall, e⟩ := callAt_none (P := fun mf => mf = m1) hlk hfr rfl
    (ex_call (d := d + 4) hargs0 hc0 (ex_call (d := d + 4) hargs1 hc (ex_nil ⟨rfl, by rw [Mem.toStore_toMem]⟩)))
  subst e
  exact ⟨mf, B1, mx1, hcall, hr1, hmx1, hpw0'.trans hpw1, hfr1, hs1⟩

end Amcc.Gen.Tary
