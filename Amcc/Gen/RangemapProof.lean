import Amcc.Gen.Rangemap
import Amcc.Gen.RbtreeRest

/-!
# `amcc.rangemap`: call specifications (card `rangemap`)

Proved once for any valid `Rangemap.Cfg` (`c`, `lofld`, `hifld`, `vt`, `del`):

* `RRep cfg m o lo hi zs`: the `Rbtree` `cfg.toTr` holds `zs` in order of `lo`, every row
  `q ∈ zs` has `hifld` decoding to `hi q`, and `Disj lo hi zs`.
* `findCover_spec`: returns `zs.find? (covers lo hi x)` (`NULL` if none), memory unchanged.
* `firstOverlap_spec`: returns `zs.find? (meets lo hi a b)` (`NULL` if none), memory unchanged.
* `insertMaybe_ok`: `lo q < hi q` and no row meets `q` → returns `true`, establishes `RRep` on
  `insertByLo lo q zs`, writing only `cfg.toTr.sideFp o (q :: zs)`.
* `insertMaybe_refused`: `hi q ≤ lo q` or some row meets `q` → returns `false`, memory unchanged.
* `insertMerge_after`: given `Delete` taking `I m (pre ++ cur :: suf)` to `I m' (pre ++ suf)`,
  absorbs and deletes every row meeting or touching `q`, widens `q` to `[mergeLo, mergeHi)`,
  and inserts `q` into the tree.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Rangemap

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.Rbtree Amcc.Gen.RbtreeC Amcc.Containers
open Amcc.Gen.Rbtree.Tree (Node keyOf)
open Amcc.Gen.Rbtree.Side (insertBy)

/-! ## Configuration, validity, and representation -/

/-- The underlying `RbtreeC.Tr` sorted by `lofld`. -/
def Cfg.toTr (cfg : Cfg) : RbtreeC.Tr :=
  { c := cfg.c, key := cfg.lofld, kt := cfg.vt }

/-- Structural validity of a `Rangemap.Cfg` (decidable per field). -/
def Cfg.Valid (cfg : Cfg) : Prop :=
  cfg.vt ≠ .bool ∧ cfg.toTr.Valid ∧
  cfg.hifld ∉ cfg.toTr.rowFields ∧ cfg.hifld ∉ cfg.toTr.parFields

instance (cfg : Cfg) : Decidable cfg.Valid := by unfold Cfg.Valid; infer_instance

/-- Row `q`'s `hifld` decodes as scalar integer `v` of type `cfg.vt`. -/
def HasHi (cfg : Cfg) (m : Mem) (q : Path) (v : Nat) : Prop :=
  decKey cfg.vt (rdP m q cfg.hifld) = some v

/-- Row `q`'s `lofld` decodes as scalar integer `v` of type `cfg.vt`. -/
def HasLo (cfg : Cfg) (m : Mem) (q : Path) (v : Nat) : Prop :=
  decKey cfg.vt (rdP m q cfg.lofld) = some v

/-- Representation invariant of a disjoint range map over `cfg.toTr`. -/
structure RRep (cfg : Cfg) (m : Mem) (o : Path) (lo hi : Path → Nat) (zs : List Path) : Prop where
  tree : cfg.toTr.Rep m o zs
  los  : ∀ q ∈ zs, keyOf (node cfg.toTr m) q = lo q
  his  : ∀ q ∈ zs, HasHi cfg m q (hi q)
  disj : Disj lo hi zs

/-! ## Helpers -/

private theorem gss {e : Env} {x : Ident} {v : Value} (h : (e.get? x).isSome) :
    (e.set x v).get? x = some v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [Env.get?_set_self, hw]; rfl

private theorem hasHi_read {cfg : Cfg} {m : Mem} {q : Path} {v : Nat} (h : HasHi cfg m q v) :
    ∃ w, rdP m q cfg.hifld = some w ∧ decKey cfg.vt (some w) = some v := by
  unfold HasHi at h
  cases hrd : rdP m q cfg.hifld with
  | none => rw [hrd] at h; cases hvt : cfg.vt <;> simp [decKey, hvt] at h
  | some w => exact ⟨w, rfl, hrd ▸ h⟩

private theorem hasLo_read {cfg : Cfg} {m : Mem} {q : Path} {v : Nat} (h : HasLo cfg m q v) :
    ∃ w, rdP m q cfg.lofld = some w ∧ decKey cfg.vt (some w) = some v := by
  unfold HasLo at h
  cases hrd : rdP m q cfg.lofld with
  | none => rw [hrd] at h; cases hvt : cfg.vt <;> simp [decKey, hvt] at h
  | some w => exact ⟨w, rfl, hrd ▸ h⟩

private theorem eval_le_decKey {vt : ScalarTy} (hvt : vt ≠ .bool) {va vb : Value} {a b : Nat}
    (ha : decKey vt (some va) = some a) (hb : decKey vt (some vb) = some b) :
    evalBin .le va vb = .ok (.bool (decide (a ≤ b))) := by
  cases vt with
  | bool => exact absurd rfl hvt
  | u8 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt8.le_iff_toNat_le]
  | u32 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt32.le_iff_toNat_le]
  | u64 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt64.le_iff_toNat_le]

private theorem eval_lt_decKey {vt : ScalarTy} (hvt : vt ≠ .bool) {va vb : Value} {a b : Nat}
    (ha : decKey vt (some va) = some a) (hb : decKey vt (some vb) = some b) :
    evalBin .lt va vb = .ok (.bool (decide (a < b))) := by
  cases vt with
  | bool => exact absurd rfl hvt
  | u8 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt8.lt_iff_toNat_lt]
  | u32 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt32.lt_iff_toNat_lt]
  | u64 =>
    cases va <;> simp [decKey] at ha
    cases vb <;> simp [decKey] at hb
    subst ha hb; simp [evalBin, UInt64.lt_iff_toNat_lt]

private theorem eval_eq_decKey {vt : ScalarTy} (hvt : vt ≠ .bool) {va vb : Value} {a b : Nat}
    (ha : decKey vt (some va) = some a) (hb : decKey vt (some vb) = some b) :
    evalBin .eq va vb = .ok (.bool (decide (a = b))) := by
  cases vt with
  | bool => exact absurd rfl hvt
  | u8 =>
    cases va with
    | u8 x =>
      cases vb with
      | u8 y =>
        simp [decKey] at ha hb; subst ha hb
        by_cases h : x = y <;> simp [evalBin, h, UInt8.toNat_inj]
      | _ => simp [decKey] at hb
    | _ => simp [decKey] at ha
  | u32 =>
    cases va with
    | u32 x =>
      cases vb with
      | u32 y =>
        simp [decKey] at ha hb; subst ha hb
        by_cases h : x = y <;> simp [evalBin, h, UInt32.toNat_inj]
      | _ => simp [decKey] at hb
    | _ => simp [decKey] at ha
  | u64 =>
    cases va with
    | u64 x =>
      cases vb with
      | u64 y =>
        simp [decKey] at ha hb; subst ha hb
        by_cases h : x = y <;> simp [evalBin, h, UInt64.toNat_inj]
      | _ => simp [decKey] at hb
    | _ => simp [decKey] at ha

private theorem c_args_one_eval {c : FieldCtx} {m : Mem} {loc : Env} {o : Path} {x : Ident} {vx : Value}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o))
    (hx : loc.get? x = some vx) :
    (c.args ++ [rv x]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [vx]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons (ev_var hx) rfl)
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons (ev_var hx) rfl

private theorem c_args_two_eval {c : FieldCtx} {m : Mem} {loc : Env} {o : Path}
    {e1 e2 : Expr} {v1 v2 : Value}
    (hpar : c.glob = none → loc.get? "parent" = some (.ptr o))
    (h1 : evalExpr (m.toStore loc) e1 = .ok v1) (h2 : evalExpr (m.toStore loc) e2 = .ok v2) :
    (c.args ++ [e1, e2]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v1, v2]) := by
  unfold FieldCtx.args argsV
  cases hc : c.glob with
  | none =>
    simp only [List.cons_append, List.nil_append]
    exact mapM_evalExpr_cons (ev_var (hpar hc)) (mapM_evalExpr_cons h1 (mapM_evalExpr_cons h2 rfl))
  | some _ =>
    simp only [List.nil_append]
    exact mapM_evalExpr_cons h1 (mapM_evalExpr_cons h2 rfl)

/-! ## Pure list lemmas linking `FirstGe` + `Prev`/`Last` to `covers` and `meets` -/

section listLemmas

variable {α : Type} [DecidableEq α] (lo hi : α → Nat)

private theorem find?_eq_some_iff_split {p : α → Bool} {zs : List α} {a : α} :
    zs.find? p = some a ↔ ∃ pre suf, zs = pre ++ a :: suf ∧ (∀ r ∈ pre, p r = false) ∧ p a = true := by
  induction zs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.find?_cons]
    cases hpx : p x with
    | true =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨[], xs, rfl, by simp, hpx⟩
      · rintro ⟨pre, suf, heq, hpre, _⟩
        cases pre with
        | nil => cases heq; rfl
        | cons y ys => cases heq; exact absurd hpx (by rw [hpre x List.mem_cons_self]; decide)
    | false =>
      rw [ih]
      constructor
      · rintro ⟨pre, suf, rfl, hpre, hpa⟩
        exact ⟨x :: pre, suf, rfl, fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hm
          · exact hpx
          · exact hpre r hm, hpa⟩
      · rintro ⟨pre, suf, heq, hpre, hpa⟩
        cases pre with
        | nil => cases heq; exact absurd hpa (by rw [hpx]; decide)
        | cons y ys =>
          cases heq
          exact ⟨ys, suf, rfl, fun r hr => hpre r (List.mem_cons_of_mem _ hr), hpa⟩

private theorem prevB_split : ∀ {pre suf : List α} {a : α}, (pre ++ a :: suf).Nodup →
    prevB none (pre ++ a :: suf) a = pre.getLast? := by
  intro pre suf a hnd
  have haux : ∀ (b : Option α) (xs : List α), (xs ++ a :: suf).Nodup →
      prevB b (xs ++ a :: suf) a = (xs.getLast?).or b := fun b xs => by
    induction xs generalizing b with
    | nil => intro _; simp [prevB]
    | cons x rest ih =>
      intro hnd'
      have hne : x ≠ a := fun e => (List.nodup_cons.mp hnd').1 (e ▸ List.mem_append_right rest List.mem_cons_self)
      simp only [List.cons_append, prevB, hne, ↓reduceIte]
      rw [ih (some x) (List.nodup_cons.mp hnd').2]
      cases rest with
      | nil => simp
      | cons y ys =>
        simp only [List.getLast?_cons_cons]
        cases hgl : (y :: ys).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.cons_ne_nil y ys)
        | some z => rfl
  have := haux none pre hnd
  simpa using this

private theorem eq_append_last_of_getLast? {xs : List α} {b : α} (h : xs.getLast? = some b) :
    ∃ pre, xs = pre ++ [b] := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    cases rest with
    | nil => simp at h; subst h; exact ⟨[], rfl⟩
    | cons y ys =>
      rw [List.getLast?_cons_cons] at h
      obtain ⟨pre, hp⟩ := ih h
      exact ⟨x :: pre, by simp [hp]⟩

private theorem findCover_from_ge {zs : List α} {x : Nat} (hd : Disj lo hi zs) (hnd : zs.Nodup) :
    let r := zs.find? (fun b => decide (x ≤ lo b))
    let p := match r with | some a => prevB none zs a | none => zs.getLast?
    (match r with
     | some a =>
       if lo a = x then some a
       else match p with | some b => if x < hi b then some b else none | none => none
     | none => match p with | some b => if x < hi b then some b else none | none => none) =
      zs.find? (covers lo hi x) := by
  dsimp only
  cases hr : zs.find? (fun b => decide (x ≤ lo b)) with
  | none =>
    have hall : ∀ y ∈ zs, lo y < x := fun y hy => by
      have h := List.find?_eq_none.mp hr y hy; simp at h; omega
    cases hlast : zs.getLast? with
    | none =>
      have hnil : zs = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil; rfl
    | some b =>
      obtain ⟨pre, rfl⟩ := eq_append_last_of_getLast? hlast
      have hb_lo : lo b < x := hall b (List.mem_append_right _ List.mem_cons_self)
      have hpre_no : ∀ y ∈ pre, covers lo hi x y = false := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        have hyb : hi y ≤ lo b := (List.pairwise_append.mp hpw).2.2 y hy b List.mem_cons_self
        simp [covers]; omega
      have hfind_pre : pre.find? (covers lo hi x) = none :=
        List.find?_eq_none.mpr (fun y hy => by rw [hpre_no y hy]; decide)
      rw [List.find?_append, hfind_pre]
      simp only [Option.none_or, List.find?_singleton, covers]
      by_cases hxb : x < hi b
      · simp [hxb, Nat.le_of_lt hb_lo]
      · simp [hxb]
  | some a =>
    dsimp only
    obtain ⟨pre, suf, rfl, hpre, ha_ge⟩ := (find?_eq_some_iff_split (p := fun b => decide (x ≤ lo b))).mp hr
    have hxa : x ≤ lo a := of_decide_eq_true ha_ge
    have hpre_lt : ∀ y ∈ pre, lo y < x := fun y hy => by
      have := hpre y hy; simp at this; omega
    have hsuf_no : ∀ y ∈ suf, covers lo hi x y = false := fun y hy => by
      have hpw := disj_pairwise_lo lo hi hd
      have hay : hi a ≤ lo y := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hy
      have han : lo a < hi a := disj_nonempty lo hi hd a (List.mem_append_right _ List.mem_cons_self)
      simp [covers]; omega
    rw [prevB_split hnd]
    by_cases hax : lo a = x
    · simp only [hax, ↓reduceIte]
      have hpre_no : ∀ y ∈ pre, covers lo hi x y = false := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        have hya : hi y ≤ lo a := (List.pairwise_append.mp hpw).2.2 y hy a List.mem_cons_self
        simp [covers]; omega
      have hfind_pre : pre.find? (covers lo hi x) = none :=
        List.find?_eq_none.mpr (fun y hy => by rw [hpre_no y hy]; decide)
      have han : lo a < hi a := disj_nonempty lo hi hd a (List.mem_append_right _ List.mem_cons_self)
      have hxlt : x < hi a := hax ▸ han
      rw [List.find?_append, hfind_pre]
      simp [List.find?_cons, covers, hax, hxlt]
    · simp only [hax, ↓reduceIte]
      have hlt_a : x < lo a := by omega
      have ha_no : covers lo hi x a = false := by simp [covers]; omega
      have hfind_rs : (a :: suf).find? (covers lo hi x) = none := by
        simp only [List.find?_cons, ha_no]
        exact List.find?_eq_none.mpr (fun y hy => by rw [hsuf_no y hy]; decide)
      rw [List.find?_append, hfind_rs, Option.or_none]
      cases hlast : pre.getLast? with
      | none =>
        have hnil : pre = [] := List.getLast?_eq_none_iff.mp hlast
        subst hnil; rfl
      | some b =>
        obtain ⟨pre0, rfl⟩ := eq_append_last_of_getLast? hlast
        have hb_lo : lo b < x := hpre_lt b (List.mem_append_right _ List.mem_cons_self)
        have hpre0_no : ∀ y ∈ pre0, covers lo hi x y = false := fun y hy => by
          have hpw := disj_pairwise_lo lo hi hd
          have hpw_pre := (List.pairwise_append.mp hpw).1
          have hyb : hi y ≤ lo b := (List.pairwise_append.mp hpw_pre).2.2 y hy b List.mem_cons_self
          simp [covers]; omega
        have hfind_pre0 : pre0.find? (covers lo hi x) = none :=
          List.find?_eq_none.mpr (fun y hy => by rw [hpre0_no y hy]; decide)
        rw [List.find?_append, hfind_pre0]
        simp only [Option.none_or, List.find?_singleton, covers]
        by_cases hxb : x < hi b
        · simp [hxb, Nat.le_of_lt hb_lo]
        · simp [hxb]

private theorem firstOverlap_from_ge {zs : List α} {a b : Nat} (hd : Disj lo hi zs) (hnd : zs.Nodup)
    (hab : a < b) :
    let r := zs.find? (fun y => decide (a ≤ lo y))
    let p := match r with | some u => prevB none zs u | none => zs.getLast?
    (match p with
     | some w =>
       if a < hi w then some w
       else match r with | some u => if lo u < b then some u else none | none => none
     | none => match r with | some u => if lo u < b then some u else none | none => none) =
      zs.find? (meets lo hi a b) := by
  dsimp only
  cases hr : zs.find? (fun y => decide (a ≤ lo y)) with
  | none =>
    have hall : ∀ y ∈ zs, lo y < a := fun y hy => by
      have h := List.find?_eq_none.mp hr y hy; simp at h; omega
    cases hlast : zs.getLast? with
    | none =>
      have hnil : zs = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil; rfl
    | some w =>
      obtain ⟨pre, rfl⟩ := eq_append_last_of_getLast? hlast
      have hw_lo : lo w < a := hall w (List.mem_append_right _ List.mem_cons_self)
      have hpre_no : ∀ y ∈ pre, meets lo hi a b y = false := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        have hyw : hi y ≤ lo w := (List.pairwise_append.mp hpw).2.2 y hy w List.mem_cons_self
        simp [meets]; omega
      have hfind_pre : pre.find? (meets lo hi a b) = none :=
        List.find?_eq_none.mpr (fun y hy => by rw [hpre_no y hy]; decide)
      rw [List.find?_append, hfind_pre]
      simp only [Option.none_or, List.find?_singleton, meets]
      by_cases haw : a < hi w
      · simp [haw, hab, Nat.lt_trans hw_lo hab]
      · simp [haw]
  | some u =>
    dsimp only
    obtain ⟨pre, suf, rfl, hpre, hu_ge⟩ := (find?_eq_some_iff_split (p := fun y => decide (a ≤ lo y))).mp hr
    have hau : a ≤ lo u := of_decide_eq_true hu_ge
    have hpre_lt : ∀ y ∈ pre, lo y < a := fun y hy => by
      have := hpre y hy; simp at this; omega
    have hu_ne : lo u < hi u := disj_nonempty lo hi hd u (List.mem_append_right _ List.mem_cons_self)
    have hfind_u : (u :: suf).find? (meets lo hi a b) = if lo u < b then some u else none := by
      by_cases hub : lo u < b
      · simp [meets, hab, hub, (by omega : a < hi u)]
      · simp only [hub, ↓reduceIte, List.find?_cons]
        have hu_no : meets lo hi a b u = false := by simp [meets]; omega
        rw [hu_no]
        refine List.find?_eq_none.mpr (fun y hy => ?_)
        have hpw := disj_pairwise_lo lo hi hd
        have huy : hi u ≤ lo y := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hy
        simp [meets]; omega
    rw [prevB_split hnd, List.find?_append, hfind_u]
    cases hlast : pre.getLast? with
    | none =>
      have hnil : pre = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil; simp
    | some w =>
      obtain ⟨pre0, rfl⟩ := eq_append_last_of_getLast? hlast
      have hw_lo : lo w < a := hpre_lt w (List.mem_append_right _ List.mem_cons_self)
      have hpre0_no : ∀ y ∈ pre0, meets lo hi a b y = false := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        have hpw_pre := (List.pairwise_append.mp hpw).1
        have hyw : hi y ≤ lo w := (List.pairwise_append.mp hpw_pre).2.2 y hy w List.mem_cons_self
        simp [meets]; omega
      have hfind_pre0 : pre0.find? (meets lo hi a b) = none :=
        List.find?_eq_none.mpr (fun y hy => by rw [hpre0_no y hy]; decide)
      rw [List.find?_append, hfind_pre0, Option.none_or]
      by_cases haw : a < hi w
      · simp [haw, meets, hab, Nat.lt_trans hw_lo hab]
      · simp [haw, meets]

private theorem insertBy_eq_insertByLo {k : α → Nat} {q : α} :
    ∀ (zs : List α), insertBy k true q zs = insertByLo k q zs
  | [] => rfl
  | a :: rest => by
    simp only [insertBy, insertByLo, Side.ahead, ↓reduceIte, insertBy_eq_insertByLo rest]

end listLemmas

/-! ## `FindCover` -/

/-- **`FindCover(x)`**: returns the unique row covering `x` (`zs.find? (covers lo hi x)`),
or `NULL` if none; memory unchanged. -/
theorem findCover_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "FindCover") = .ok (findCoverDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    {m : Mem} {o : Path} {lo hi : Path → Nat} {zs : List Path}
    (hown : OwnerAt cfg.c o) (hr : RRep cfg m o lo hi zs) (hc : zs.length + 1 < 2 ^ 32)
    {xv : Value} {x : Nat} (hx : decKey cfg.vt (some xv) = some x) (d : Nat) :
    callAt p (d + 2) m (cfg.c.fn "FindCover") (argsV cfg.c o ++ [xv]) =
      .ok (m, some (encPtr (zs.find? (covers lo hi x)))) := by
  have hfr : ∃ loc, buildFrame m (findCoverDef cfg) (argsV cfg.c o ++ [xv]) = .ok loc ∧
      (cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      loc.get? "x" = some xv ∧ (loc.get? "_r").isSome ∧ (loc.get? "_p").isSome := by
    unfold OwnerAt at hown; unfold argsV
    cases hcg : cfg.c.glob with
    | none =>
      refine ⟨[("parent", .ptr o), ("x", xv), ("_r", .null), ("_p", .null)], ?_, fun _ => rfl, rfl, rfl, rfl⟩
      simp [buildFrame, bindParams, findCoverDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, FieldCtx.enul, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, when, land,
        notNull, eq, lt, ne, ret, rf, fx, rv, ptrL, nul, Stmt.block, Stmt.when, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
    | some g =>
      refine ⟨[("x", xv), ("_r", .null), ("_p", .null)], ?_, (fun h => by cases h), rfl, rfl, rfl⟩
      simp [buildFrame, bindParams, findCoverDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, FieldCtx.enul, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, when, land,
        notNull, eq, lt, ne, ret, rf, fx, rv, ptrL, nul, Stmt.block, Stmt.when, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
  obtain ⟨loc, hfr, hpar, hxv, hr0, hp0⟩ := hfr
  have hbody : (findCoverDef cfg).body = Stmt.block
      [ callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rv "x"])
      , when (land (notNull "_r" cfg.c.elem) (eq (rf "_r" cfg.lofld) (rv "x"))) [ret (rv "_r")]
      , .cond (notNull "_r" cfg.c.elem)
          (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
          (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
      , when (land (notNull "_p" cfg.c.elem) (lt (rv "x") (rf "_p" cfg.hifld))) [ret (rv "_p")]
      , ret cfg.c.enul ] := rfl
  have hFG := Rbtree.rep_firstGe hv.2.1 hok hlkFG hown hr.tree hc hx d
  have hfg_congr : zs.find? (fun b => decide (x ≤ keyOf (node cfg.toTr m) b)) =
      zs.find? (fun b => decide (x ≤ lo b)) :=
    Side.find?_congr (fun b hb => by rw [hr.los b hb])
  rw [hfg_congr] at hFG
  have hans := findCover_from_ge lo hi hr.disj hr.tree.nodup (x := x)
  dsimp only at hans
  generalize hR : zs.find? (fun b => decide (x ≤ lo b)) = R at hFG hans
  refine callAt_val hlk hfr hbody ?_
  refine ex_call_to (d := d + 1) hr0 (c_args_one_eval hpar hxv) hFG ?_
  let l1 := loc.set "_r" (encPtr R)
  have h1p : cfg.c.glob = none → l1.get? "parent" = some (.ptr o) := fun h => by
    simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar h
  have h1x : l1.get? "x" = some xv := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hxv
  have h1r : l1.get? "_r" = some (encPtr R) := gss hr0
  have h1p0 : (l1.get? "_p").isSome := get?_set_isSome hp0
  change Ex p (cl p (d + 1 + 1)) _ (m.toStore l1) _
  -- Helper for finishing from `_p = encPtr P` after the `cond`.
  have finishP : ∀ (P : Option Path),
      (match P with | some b => if x < hi b then some b else none | none => none) =
        zs.find? (covers lo hi x) →
      (∀ b, P = some b → b ∈ zs) →
      let l2 := l1.set "_p" (encPtr P)
      Ex p (cl p (d + 1 + 1))
        [ when (land (notNull "_p" cfg.c.elem) (lt (rv "x") (rf "_p" cfg.hifld))) [ret (rv "_p")]
        , ret cfg.c.enul ] (m.toStore l2)
        (fun σ' o => σ'.toMem = m ∧ outV o = some (encPtr (zs.find? (covers lo hi x)))) := by
    intro P hPeq hPm l2
    have h2x : l2.get? "x" = some xv := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1x
    have h2p : l2.get? "_p" = some (encPtr P) := gss h1p0
    cases P with
    | none =>
      have hnn : evalExpr (m.toStore l2) (notNull "_p" cfg.c.elem) = .ok (.bool false) :=
        ev_ne_null_ptr h2p _
      have hg : evalExpr (m.toStore l2) (land (notNull "_p" cfg.c.elem) (lt (rv "x") (rf "_p" cfg.hifld))) =
          .ok (.bool false) := by simp only [land, evalExpr, hnn, bind, Except.bind]
      refine ex_when hg ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, by rw [← hPeq]; rfl⟩
    | some b =>
      have hbm : b ∈ zs := hPm b rfl
      obtain ⟨wb, hrb, hdb⟩ := hasHi_read (hr.his b hbm)
      have hnn : evalExpr (m.toStore l2) (notNull "_p" cfg.c.elem) = .ok (.bool true) :=
        ev_ne_null_ptr h2p _
      have hlt : evalExpr (m.toStore l2) (lt (rv "x") (rf "_p" cfg.hifld)) =
          .ok (.bool (decide (x < hi b))) :=
        ev_bin_ok (by decide) (by decide) (ev_var h2x) (ev_pq h2p hrb) (eval_lt_decKey hv.1 hx hdb)
      have hg : evalExpr (m.toStore l2) (land (notNull "_p" cfg.c.elem) (lt (rv "x") (rf "_p" cfg.hifld))) =
          .ok (.bool (decide (x < hi b))) := by simp only [land, evalExpr, hnn, hlt, bind, Except.bind]
      refine ex_when hg ?_
      by_cases hxb : x < hi b
      · simp only [hxb, decide_true, if_true, List.cons_append]
        exact ex_ret (x_ret_some (ev_var h2p)) ⟨rfl, by rw [← hPeq]; simp [outV, hxb]⟩
      · simp only [hxb, decide_false, Bool.false_eq_true, if_false, List.nil_append]
        exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, by rw [← hPeq]; simp [outV, encPtr, hxb]⟩
  cases R with
  | none =>
    have hnn : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool false) :=
      ev_ne_null_ptr h1r _
    have hg1 : evalExpr (m.toStore l1) (land (notNull "_r" cfg.c.elem) (eq (rf "_r" cfg.lofld) (rv "x"))) =
        .ok (.bool false) := by simp only [land, evalExpr, hnn, bind, Except.bind]
    refine ex_when hg1 ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    refine ex_if hnn ?_
    simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
    have hLast := Rbtree.rep_last (t := cfg.toTr) hlkL hown hr.tree (d + 1)
    refine ex_call_to (d := d + 1) h1p0 (Llist.args_own h1p) hLast ?_
    exact finishP zs.getLast? (by dsimp only at hans; cases hp : zs.getLast? <;> simp only [hp] at hans ⊢ <;> exact hans) (fun _ hb => List.mem_of_getLast? hb)
  | some a =>
    have ham : a ∈ zs := List.mem_of_find?_eq_some hR
    obtain ⟨va, hva, hka⟩ := hr.tree.key ham
    rw [hr.los a ham] at hka
    have hnn : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool true) :=
      ev_ne_null_ptr h1r _
    have heq : evalExpr (m.toStore l1) (eq (rf "_r" cfg.lofld) (rv "x")) =
        .ok (.bool (decide (lo a = x))) :=
      ev_bin_ok (by decide) (by decide) (ev_pq h1r hva) (ev_var h1x) (eval_eq_decKey hv.1 hka hx)
    have hg1 : evalExpr (m.toStore l1) (land (notNull "_r" cfg.c.elem) (eq (rf "_r" cfg.lofld) (rv "x"))) =
        .ok (.bool (decide (lo a = x))) := by simp only [land, evalExpr, hnn, heq, bind, Except.bind]
    refine ex_when hg1 ?_
    by_cases hax : lo a = x
    · simp only [hax, decide_true, if_true, List.cons_append]
      exact ex_ret (x_ret_some (ev_var h1r)) ⟨rfl, by rw [← hans]; simp [outV, hax]⟩
    · simp only [hax, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      refine ex_if hnn ?_
      simp only [if_true, List.cons_append, List.nil_append]
      have hPrev := Rbtree.rep_prev (t := cfg.toTr) hlkP hr.tree ham (d + 1)
      refine ex_call_to (d := d + 1) h1p0 (args1 (ev_var h1r)) hPrev ?_
      have hPeq : (match prevB none zs a with | some b => if x < hi b then some b else none | none => none) =
          zs.find? (covers lo hi x) := by
        dsimp only at hans; simp only [hax, ↓reduceIte] at hans
        cases hp : prevB none zs a <;> simp only [hp] at hans ⊢ <;> exact hans
      refine finishP (prevB none zs a) hPeq (fun b hb => ?_)
      have hmem : ∀ (p0 : Option Path) (xs : List Path), prevB p0 xs a = some b → p0 = some b ∨ b ∈ xs := by
        intro p0 xs
        induction xs generalizing p0 with
        | nil => intro h; cases h
        | cons y ys ih =>
          intro h; simp only [prevB] at h
          by_cases hy : y = a
          · rw [if_pos hy] at h; exact Or.inl h
          · rw [if_neg hy] at h
            rcases ih (some y) h with h1 | h2
            · cases h1; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h2)
      exact (hmem none zs hb).resolve_left (by simp)

/-! ## `FirstOverlap` -/

/-- **`FirstOverlap(a, b)`**: returns the first row meeting `[a, b)` (`zs.find? (meets lo hi a b)`),
or `NULL` if none (including when `b ≤ a`); memory unchanged. -/
theorem firstOverlap_spec {cfg : Cfg} {p : Program} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "FirstOverlap") = .ok (firstOverlapDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    {m : Mem} {o : Path} {lo hi : Path → Nat} {zs : List Path}
    (hown : OwnerAt cfg.c o) (hr : RRep cfg m o lo hi zs) (hc : zs.length + 1 < 2 ^ 32)
    {av bv : Value} {a b : Nat} (ha : decKey cfg.vt (some av) = some a)
    (hb : decKey cfg.vt (some bv) = some b) (d : Nat) :
    callAt p (d + 2) m (cfg.c.fn "FirstOverlap") (argsV cfg.c o ++ [av, bv]) =
      .ok (m, some (encPtr (zs.find? (meets lo hi a b)))) := by
  have hfr : ∃ loc, buildFrame m (firstOverlapDef cfg) (argsV cfg.c o ++ [av, bv]) = .ok loc ∧
      (cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      loc.get? "lo" = some av ∧ loc.get? "hi" = some bv ∧
      (loc.get? "_r").isSome ∧ (loc.get? "_p").isSome := by
    unfold OwnerAt at hown; unfold argsV
    cases hcg : cfg.c.glob with
    | none =>
      refine ⟨[("parent", .ptr o), ("lo", av), ("hi", bv), ("_r", .null), ("_p", .null)],
        ?_, fun _ => rfl, rfl, rfl, rfl, rfl⟩
      simp [buildFrame, bindParams, firstOverlapDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, FieldCtx.enul, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, when, land,
        notNull, le, lt, ne, ret, rf, fx, rv, ptrL, nul, Stmt.block, Stmt.when, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
    | some g =>
      refine ⟨[("lo", av), ("hi", bv), ("_r", .null), ("_p", .null)],
        ?_, (fun h => by cases h), rfl, rfl, rfl, rfl⟩
      simp [buildFrame, bindParams, firstOverlapDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
        FieldCtx.args, FieldCtx.enul, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, when, land,
        notNull, le, lt, ne, ret, rf, fx, rv, ptrL, nul, Stmt.block, Stmt.when, ptrT,
        bind, Except.bind, pure, Except.pure, evalExpr]
  obtain ⟨loc, hfr, hpar, hav, hbv, hr0, hp0⟩ := hfr
  have hbody : (firstOverlapDef cfg).body = Stmt.block
      [ when (le (rv "hi") (rv "lo")) [ret cfg.c.enul]
      , callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rv "lo"])
      , .cond (notNull "_r" cfg.c.elem)
          (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
          (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
      , when (land (notNull "_p" cfg.c.elem) (lt (rv "lo") (rf "_p" cfg.hifld))) [ret (rv "_p")]
      , when (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) [ret (rv "_r")]
      , ret cfg.c.enul ] := rfl
  refine callAt_val hlk hfr hbody ?_
  have hle_ev : evalExpr (m.toStore loc) (le (rv "hi") (rv "lo")) = .ok (.bool (decide (b ≤ a))) :=
    ev_bin_ok (by decide) (by decide) (ev_var hbv) (ev_var hav) (eval_le_decKey hv.1 hb ha)
  refine ex_when hle_ev ?_
  by_cases hba : b ≤ a
  · simp only [hba, decide_true, if_true, List.cons_append]
    have hnone : zs.find? (meets lo hi a b) = none :=
      List.find?_eq_none.mpr (fun y _ => by simp [meets]; omega)
    exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, by rw [hnone]; rfl⟩
  · have hab : a < b := by omega
    simp only [hba, decide_false, Bool.false_eq_true, if_false, List.nil_append]
    have hFG := Rbtree.rep_firstGe hv.2.1 hok hlkFG hown hr.tree hc ha d
    have hfg_congr : zs.find? (fun y => decide (a ≤ keyOf (node cfg.toTr m) y)) =
        zs.find? (fun y => decide (a ≤ lo y)) :=
      Side.find?_congr (fun y hy => by rw [hr.los y hy])
    rw [hfg_congr] at hFG
    have hans := firstOverlap_from_ge lo hi hr.disj hr.tree.nodup hab
    dsimp only at hans
    generalize hR : zs.find? (fun y => decide (a ≤ lo y)) = R at hFG hans
    refine ex_call_to (d := d + 1) hr0 (c_args_one_eval hpar hav) hFG ?_
    let l1 := loc.set "_r" (encPtr R)
    have h1p : cfg.c.glob = none → l1.get? "parent" = some (.ptr o) := fun h => by
      simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar h
    have h1a : l1.get? "lo" = some av := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hav
    have h1b : l1.get? "hi" = some bv := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hbv
    have h1r : l1.get? "_r" = some (encPtr R) := gss hr0
    have h1p0 : (l1.get? "_p").isSome := get?_set_isSome hp0
    change Ex p (cl p (d + 1 + 1)) _ (m.toStore l1) _
    -- Finish from `_p = encPtr P` and `_r = encPtr R`.
    let pickR : Option Path → Option Path := fun ro =>
      match ro with | some u => if lo u < b then some u else none | none => none
    have finishPR : ∀ (P : Option Path),
        (match P with
         | some w => if a < hi w then some w else pickR R
         | none => pickR R) =
          zs.find? (meets lo hi a b) →
        (∀ w, P = some w → w ∈ zs) →
        (∀ u, R = some u → u ∈ zs) →
        let l2 := l1.set "_p" (encPtr P)
        Ex p (cl p (d + 1 + 1))
          [ when (land (notNull "_p" cfg.c.elem) (lt (rv "lo") (rf "_p" cfg.hifld))) [ret (rv "_p")]
          , when (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) [ret (rv "_r")]
          , ret cfg.c.enul ] (m.toStore l2)
          (fun σ' o => σ'.toMem = m ∧ outV o = some (encPtr (zs.find? (meets lo hi a b)))) := by
      intro P hPeq hPm hRm l2
      have h2a : l2.get? "lo" = some av := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1a
      have h2b : l2.get? "hi" = some bv := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1b
      have h2r : l2.get? "_r" = some (encPtr R) := by simp only [l2]; rw [Env.get?_set_ne _ (by decide)]; exact h1r
      have h2p : l2.get? "_p" = some (encPtr P) := gss h1p0
      have finishR : pickR R = zs.find? (meets lo hi a b) →
          Ex p (cl p (d + 1 + 1))
            [ when (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) [ret (rv "_r")]
            , ret cfg.c.enul ] (m.toStore l2)
            (fun σ' o => σ'.toMem = m ∧ outV o = some (encPtr (zs.find? (meets lo hi a b)))) := by
        intro hReq
        cases R with
        | none =>
          have hnn : evalExpr (m.toStore l2) (notNull "_r" cfg.c.elem) = .ok (.bool false) :=
            ev_ne_null_ptr h2r _
          have hg : evalExpr (m.toStore l2) (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) =
              .ok (.bool false) := by simp only [land, evalExpr, hnn, bind, Except.bind]
          refine ex_when hg ?_
          simp only [Bool.false_eq_true, if_false, List.nil_append]
          exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, by rw [← hReq]; rfl⟩
        | some u =>
          have hum : u ∈ zs := hRm u rfl
          obtain ⟨vu, hru, hku⟩ := hr.tree.key hum
          rw [hr.los u hum] at hku
          have hnn : evalExpr (m.toStore l2) (notNull "_r" cfg.c.elem) = .ok (.bool true) :=
            ev_ne_null_ptr h2r _
          have hlt : evalExpr (m.toStore l2) (lt (rf "_r" cfg.lofld) (rv "hi")) =
              .ok (.bool (decide (lo u < b))) :=
            ev_bin_ok (by decide) (by decide) (ev_pq h2r hru) (ev_var h2b) (eval_lt_decKey hv.1 hku hb)
          have hg : evalExpr (m.toStore l2) (land (notNull "_r" cfg.c.elem) (lt (rf "_r" cfg.lofld) (rv "hi"))) =
              .ok (.bool (decide (lo u < b))) := by simp only [land, evalExpr, hnn, hlt, bind, Except.bind]
          refine ex_when hg ?_
          by_cases hub : lo u < b
          · simp only [hub, decide_true, if_true, List.cons_append]
            exact ex_ret (x_ret_some (ev_var h2r)) ⟨rfl, by rw [← hReq]; simp [pickR, outV, hub]⟩
          · simp only [hub, decide_false, Bool.false_eq_true, if_false, List.nil_append]
            exact ex_ret (x_ret_some (ev_null _)) ⟨rfl, by rw [← hReq]; simp [pickR, outV, encPtr, hub]⟩
      cases P with
      | none =>
        have hnn : evalExpr (m.toStore l2) (notNull "_p" cfg.c.elem) = .ok (.bool false) :=
          ev_ne_null_ptr h2p _
        have hg : evalExpr (m.toStore l2) (land (notNull "_p" cfg.c.elem) (lt (rv "lo") (rf "_p" cfg.hifld))) =
            .ok (.bool false) := by simp only [land, evalExpr, hnn, bind, Except.bind]
        refine ex_when hg ?_
        simp only [Bool.false_eq_true, if_false, List.nil_append]
        exact finishR hPeq
      | some w =>
        have hwm : w ∈ zs := hPm w rfl
        obtain ⟨ww, hrw, hdw⟩ := hasHi_read (hr.his w hwm)
        have hnn : evalExpr (m.toStore l2) (notNull "_p" cfg.c.elem) = .ok (.bool true) :=
          ev_ne_null_ptr h2p _
        have hlt : evalExpr (m.toStore l2) (lt (rv "lo") (rf "_p" cfg.hifld)) =
            .ok (.bool (decide (a < hi w))) :=
          ev_bin_ok (by decide) (by decide) (ev_var h2a) (ev_pq h2p hrw) (eval_lt_decKey hv.1 ha hdw)
        have hg : evalExpr (m.toStore l2) (land (notNull "_p" cfg.c.elem) (lt (rv "lo") (rf "_p" cfg.hifld))) =
            .ok (.bool (decide (a < hi w))) := by simp only [land, evalExpr, hnn, hlt, bind, Except.bind]
        refine ex_when hg ?_
        by_cases haw : a < hi w
        · simp only [haw, decide_true, if_true, List.cons_append]
          exact ex_ret (x_ret_some (ev_var h2p)) ⟨rfl, by rw [← hPeq]; simp [outV, haw]⟩
        · simp only [haw, decide_false, Bool.false_eq_true, if_false, List.nil_append]
          exact finishR (by simpa [haw] using hPeq)
    cases R with
    | none =>
      have hnn : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool false) :=
        ev_ne_null_ptr h1r _
      refine ex_if hnn ?_
      simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
      have hLast := Rbtree.rep_last (t := cfg.toTr) hlkL hown hr.tree (d + 1)
      refine ex_call_to (d := d + 1) h1p0 (Llist.args_own h1p) hLast ?_
      exact finishPR zs.getLast? (by dsimp only [pickR] at hans ⊢; cases hp : zs.getLast? <;> simp only [hp] at hans ⊢ <;> exact hans) (fun _ hw => List.mem_of_getLast? hw) (fun _ h => by cases h)
    | some u =>
      have hum : u ∈ zs := List.mem_of_find?_eq_some hR
      have hnn : evalExpr (m.toStore l1) (notNull "_r" cfg.c.elem) = .ok (.bool true) :=
        ev_ne_null_ptr h1r _
      refine ex_if hnn ?_
      simp only [if_true, List.cons_append, List.nil_append]
      have hPrev := Rbtree.rep_prev (t := cfg.toTr) hlkP hr.tree hum (d + 1)
      refine ex_call_to (d := d + 1) h1p0 (args1 (ev_var h1r)) hPrev ?_
      refine finishPR (prevB none zs u) (by dsimp only [pickR] at hans ⊢; cases hp : prevB none zs u <;> simp only [hp] at hans ⊢ <;> exact hans) (fun w hw => ?_) (fun _ h => by cases h; exact hum)
      have hmem : ∀ (p0 : Option Path) (xs : List Path), prevB p0 xs u = some w → p0 = some w ∨ w ∈ xs := by
        intro p0 xs
        induction xs generalizing p0 with
        | nil => intro h; cases h
        | cons y ys ih =>
          intro h; simp only [prevB] at h
          by_cases hy : y = u
          · rw [if_pos hy] at h; exact Or.inl h
          · rw [if_neg hy] at h
            rcases ih (some y) h with h1 | h2
            · cases h1; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h2)
      exact (hmem none zs hw).resolve_left (by simp)

/-! ## `InsertMaybe` -/

private theorem keep_hifld_sideFp {cfg : Cfg} (hv : cfg.Valid) {o : Path} {S : List Path}
    {m m' : Mem} (hw : PWrites (cfg.toTr.sideFp o S) m m')
    (hsep : SepOn o S) {x : Path} (hx : x ∈ S) {v : Nat} (hhi : HasHi cfg m x v) :
    HasHi cfg m' x v := by
  obtain ⟨wx, hrx, _⟩ := hasHi_read hhi
  have hdisj : ∀ w, cfg.toTr.sideFp o S w → w.overlaps (fldPath x cfg.hifld) = false := by
    rintro w (⟨a, f, ha, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · by_cases e : a = x
      · subst e
        have hf' : f ∈ cfg.toTr.rowFields := by
          simp only [Tr.wFields, Tr.rowFields, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact fldPath_ne_disjoint (fun he => hv.2.2.1 (he ▸ hf'))
      · exact fldPath_disjoint ((hsep a x (Or.inr ha) (Or.inr hx)).resolve_left e)
    · by_cases e : o = x
      · subst e; exact fldPath_ne_disjoint (fun he => hv.2.2.2 (he ▸ hf))
      · exact fldPath_disjoint ((hsep o x (Or.inl rfl) (Or.inr hx)).resolve_left e)
  unfold HasHi at hhi ⊢
  rw [show rdP m' x cfg.hifld = readMem m' (fldPath x cfg.hifld) from rfl,
      hw.2 (fldPath x cfg.hifld) hdisj (by show (rdP m x cfg.hifld).isSome; rw [hrx]; rfl)]
  exact hhi

private theorem keep_lofld_sideFp {cfg : Cfg} (hv : cfg.Valid) {o : Path} {S : List Path}
    {m m' : Mem} (hw : PWrites (cfg.toTr.sideFp o S) m m')
    (hsep : SepOn o S) {x : Path} (hx : x ∈ S) {v : Nat} (hlo : HasLo cfg m x v) :
    HasLo cfg m' x v := by
  have hnd := hv.2.1.distinct
  have hkey_not_w : cfg.lofld ∉ cfg.toTr.wFields := by
    show cfg.toTr.key ∉ cfg.toTr.wFields
    simp only [Tr.wFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hnd.key_left, hnd.key_right, hnd.key_parent, hnd.key_red, hnd.key_next, hnd.key_prev, hnd.key_inl⟩
  have hkey_not_p : cfg.lofld ∉ cfg.toTr.parFields := by
    show cfg.toTr.key ∉ cfg.toTr.parFields
    simp only [Tr.parFields, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hnd.key_root, hnd.key_cnt, hnd.key_head, hnd.key_tail⟩
  obtain ⟨wx, hrx, _⟩ := hasLo_read hlo
  have hdisj : ∀ w, cfg.toTr.sideFp o S w → w.overlaps (fldPath x cfg.lofld) = false := by
    rintro w (⟨a, f, ha, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · by_cases e : a = x
      · subst e; exact fldPath_ne_disjoint (fun he => hkey_not_w (he ▸ hf))
      · exact fldPath_disjoint ((hsep a x (Or.inr ha) (Or.inr hx)).resolve_left e)
    · by_cases e : o = x
      · subst e; exact fldPath_ne_disjoint (fun he => hkey_not_p (he ▸ hf))
      · exact fldPath_disjoint ((hsep o x (Or.inl rfl) (Or.inr hx)).resolve_left e)
  unfold HasLo at hlo ⊢
  rw [show rdP m' x cfg.lofld = readMem m' (fldPath x cfg.lofld) from rfl,
      hw.2 (fldPath x cfg.lofld) hdisj (by show (rdP m x cfg.lofld).isSome; rw [hrx]; rfl)]
  exact hlo

private theorem keyOf_of_hasLo {cfg : Cfg} {m : Mem} {o x : Path} {zs : List Path} {v : Nat}
    (hr : cfg.toTr.Rep m o zs) (hx : x ∈ zs) (hlo : HasLo cfg m x v) :
    keyOf (node cfg.toTr m) x = v := by
  obtain ⟨vx, hrx, hkx⟩ := hr.key hx
  dsimp only [Cfg.toTr] at hrx hkx
  unfold HasLo at hlo
  rw [hrx] at hlo
  rw [hlo] at hkx
  cases hkx; rfl

private theorem insertMaybe_frame {cfg : Cfg} {m : Mem} {o q : Path} (hown : OwnerAt cfg.c o) :
    ∃ loc, buildFrame m (insertMaybeDef cfg) (argsV cfg.c o ++ [.ptr q]) = .ok loc ∧
      (cfg.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧
      loc.get? "row" = some (.ptr q) ∧ (loc.get? "_ov").isSome := by
  unfold OwnerAt at hown; unfold argsV
  cases hcg : cfg.c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("row", .ptr q), ("_ov", .null)], ?_, fun _ => rfl, rfl, rfl⟩
    simp [buildFrame, bindParams, insertMaybeDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL,
      FieldCtx.args, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, call, when,
      notNull, le, ne, ret, rf, fx, rv, ptrL, nul, bl, Stmt.block, Stmt.when, ptrT,
      bind, Except.bind, pure, Except.pure, evalExpr]
  | some g =>
    refine ⟨[("row", .ptr q), ("_ov", .null)], ?_, (fun h => by cases h), rfl, rfl⟩
    simp [buildFrame, bindParams, insertMaybeDef, FieldCtx.fnP, FieldCtx.params,
      FieldCtx.args, hcg, stmtMentions, lvalMentions, exprMentions, blk, callTo, call, when,
      notNull, le, ne, ret, rf, fx, rv, ptrL, nul, bl, Stmt.block, Stmt.when, ptrT,
      bind, Except.bind, pure, Except.pure, evalExpr]

/-- **`InsertMaybe(row)`** when `lo q < hi q` and no row meets `q`: inserts `q`, returns `true`,
establishes `RRep` on `insertByLo lo q zs`, and writes only `cfg.toTr.sideFp o (q :: zs)`. -/
theorem insertMaybe_ok {cfg : Cfg} {p : Program} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "InsertMaybe") = .ok (insertMaybeDef cfg))
    (hlkFO : lookupFun p (cfg.c.fn "FirstOverlap") = .ok (firstOverlapDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    (hlkII : lookupFun p (cfg.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef cfg.c))
    (hlkI : lookupFun p (cfg.c.fn "Insert") = .ok (Rbtree.insertDef cfg.c))
    {m : Mem} {o q : Path} {lo hi : Path → Nat} {zs : List Path}
    (hown : OwnerAt cfg.c o) (hr : RRep cfg m o lo hi zs) (hq : q ∉ zs)
    (hsep : SepOn o (q :: zs)) {nq : Node Path} (hn : node cfg.toTr m q = some nq)
    (hP : IsP (rdP m q cfg.toTr.next)) (hQ : IsP (rdP m q cfg.toTr.prev))
    (hInl : rdP m q cfg.toTr.inl = some (.bool false))
    (hloQ : HasLo cfg m q (lo q)) (hhiQ : HasHi cfg m q (hi q))
    (hvalidQ : lo q < hi q)
    (hnoOv : ∀ r ∈ zs, meets lo hi (lo q) (hi q) r = false)
    (hc : zs.length + 2 < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p (d + 4) m (cfg.c.fn "InsertMaybe") (argsV cfg.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      RRep cfg m' o lo hi (insertByLo lo q zs) ∧ PWrites (cfg.toTr.sideFp o (q :: zs)) m m' := by
  obtain ⟨loc, hfr, hpar, hrow, hov0⟩ := insertMaybe_frame (cfg := cfg) (m := m) (q := q) hown
  have hbody : (insertMaybeDef cfg).body = Stmt.block
      [ when (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) [ret (bl false)]
      , callTo "_ov" (cfg.c.fn "FirstOverlap") (cfg.c.args ++ [rf "row" cfg.lofld, rf "row" cfg.hifld])
      , when (notNull "_ov" cfg.c.elem) [ret (bl false)]
      , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
      , ret (bl true) ] := rfl
  obtain ⟨vlo, hrlo, hklo⟩ := hasLo_read hloQ
  obtain ⟨vhi, hrhi, hkhi⟩ := hasHi_read hhiQ
  have hFO := firstOverlap_spec hv hok hlkFO hlkFG hlkP hlkL hown hr (by omega) hklo hkhi (d + 1)
  have hnone : zs.find? (meets lo hi (lo q) (hi q)) = none :=
    List.find?_eq_none.mpr (fun r hr' => by rw [hnoOv r hr']; decide)
  rw [hnone] at hFO
  obtain ⟨m1, hcI, hrI, hwI⟩ :=
    Rbtree.rep_insert hv.2.1 hok hlkII hlkI hown hr.tree hq hsep hn hP hQ hInl hc d
  have hkeyQ : keyOf (node cfg.toTr m) q = lo q := by
    have h1 := (Lens.node_some hn).1
    dsimp only [Cfg.toTr] at h1
    unfold HasLo at hloQ
    have hkeq : nq.key = lo q := Option.some.inj (h1.symm.trans hloQ)
    simp [keyOf, hn, hkeq]
  have hins_eq : insertBy (keyOf (node cfg.toTr m)) true q zs = insertByLo lo q zs := by
    rw [insertBy_eq_insertByLo]
    have hcongr : ∀ xs : List Path, (∀ r ∈ xs, r ∈ zs) →
        insertByLo (keyOf (node cfg.toTr m)) q xs = insertByLo lo q xs := fun xs => by
      induction xs with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro hsub
        have ha := hsub a List.mem_cons_self
        simp only [insertByLo, hr.los a ha, hkeyQ, ih (fun r hr' => hsub r (List.mem_cons_of_mem _ hr'))]
    exact hcongr zs (fun _ h => h)
  rw [hins_eq] at hrI
  have hR1 : RRep cfg m1 o lo hi (insertByLo lo q zs) := by
    have hmem_sub : ∀ x ∈ insertByLo lo q zs, x ∈ q :: zs := fun x hx => by
      rcases (mem_insertByLo lo).mp hx with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    refine ⟨hrI, fun x hx => ?_, fun x hx => ?_, disj_insert lo hi hr.disj hvalidQ hnoOv⟩
    · have hlo_m : HasLo cfg m x (lo x) := by
        rcases (mem_insertByLo lo).mp hx with rfl | hm
        · exact hloQ
        · obtain ⟨vx, hrx, hkx⟩ := hr.tree.key hm
          rw [hr.los x hm] at hkx
          dsimp only [Cfg.toTr] at hrx hkx
          unfold HasLo; rw [hrx]; exact hkx
      exact keyOf_of_hasLo hrI hx (keep_lofld_sideFp hv hwI hsep (hmem_sub x hx) hlo_m)
    · have hhi_m : HasHi cfg m x (hi x) := by
        rcases (mem_insertByLo lo).mp hx with rfl | hm
        · exact hhiQ
        · exact hr.his x hm
      exact keep_hifld_sideFp hv hwI hsep (hmem_sub x hx) hhi_m
  let l1 := loc.set "_ov" (encPtr none)
  have h1p : cfg.c.glob = none → l1.get? "parent" = some (.ptr o) := fun h => by
    simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hpar h
  have h1r : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
  have h1ov : l1.get? "_ov" = some (encPtr none) := gss hov0
  have hle_ev : evalExpr (m.toStore loc) (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) = .ok (.bool false) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_pq hrow hrhi) (ev_pq hrow hrlo) (eval_le_decKey hv.1 hkhi hklo)).trans ?_
    simp; omega
  have hnn : evalExpr (m.toStore l1) (notNull "_ov" cfg.c.elem) = .ok (.bool false) := ev_ne_null_ptr h1ov _
  obtain ⟨m', _, hcall, rfl, hR', hw'⟩ :=
    callAt_some (P := fun m' v => v = .bool true ∧ RRep cfg m' o lo hi (insertByLo lo q zs) ∧
      PWrites (cfg.toTr.sideFp o (q :: zs)) m m') hlk hfr hbody (by
      refine ex_when hle_ev ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_call_to hov0 (c_args_two_eval hpar (ev_pq hrow hrlo) (ev_pq hrow hrhi)) hFO ?_
      refine ex_when hnn ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_call (c_args_one_eval h1p h1r) hcI ?_
      exact ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hR1, hwI⟩)
  exact ⟨m', hcall, hR', hw'⟩

/-- **`InsertMaybe(row)`** when `hi q ≤ lo q` or some row meets `q`: returns `false`, memory unchanged. -/
theorem insertMaybe_refused {cfg : Cfg} {p : Program} (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "InsertMaybe") = .ok (insertMaybeDef cfg))
    (hlkFO : lookupFun p (cfg.c.fn "FirstOverlap") = .ok (firstOverlapDef cfg))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    {m : Mem} {o q : Path} {lo hi : Path → Nat} {zs : List Path} {a b : Nat}
    (hown : OwnerAt cfg.c o) (hr : RRep cfg m o lo hi zs)
    (hloQ : HasLo cfg m q a) (hhiQ : HasHi cfg m q b)
    (href : b ≤ a ∨ ∃ r ∈ zs, meets lo hi a b r = true)
    (hc : zs.length + 1 < 2 ^ 32) (d : Nat) :
    callAt p (d + 3) m (cfg.c.fn "InsertMaybe") (argsV cfg.c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  obtain ⟨loc, hfr, hpar, hrow, hov0⟩ := insertMaybe_frame (cfg := cfg) (m := m) (q := q) hown
  have hbody : (insertMaybeDef cfg).body = Stmt.block
      [ when (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) [ret (bl false)]
      , callTo "_ov" (cfg.c.fn "FirstOverlap") (cfg.c.args ++ [rf "row" cfg.lofld, rf "row" cfg.hifld])
      , when (notNull "_ov" cfg.c.elem) [ret (bl false)]
      , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"])
      , ret (bl true) ] := rfl
  obtain ⟨vlo, hrlo, hklo⟩ := hasLo_read hloQ
  obtain ⟨vhi, hrhi, hkhi⟩ := hasHi_read hhiQ
  refine callAt_val hlk hfr hbody ?_
  by_cases hba : b ≤ a
  · have hle_ev : evalExpr (m.toStore loc) (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) = .ok (.bool true) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_pq hrow hrhi) (ev_pq hrow hrlo) (eval_le_decKey hv.1 hkhi hklo)).trans ?_
      simp [hba]
    refine ex_when hle_ev ?_
    simp only [if_true, List.cons_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  · have hle_ev : evalExpr (m.toStore loc) (le (rf "row" cfg.hifld) (rf "row" cfg.lofld)) = .ok (.bool false) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_pq hrow hrhi) (ev_pq hrow hrlo) (eval_le_decKey hv.1 hkhi hklo)).trans ?_
      simp [hba]
    refine ex_when hle_ev ?_
    simp only [Bool.false_eq_true, if_false, List.nil_append]
    obtain ⟨r0, hr0m, hr0ov⟩ := href.resolve_left hba
    obtain ⟨w, hw⟩ : ∃ w, zs.find? (meets lo hi a b) = some w := by
      cases hf : zs.find? (meets lo hi a b) with
      | some w => exact ⟨w, rfl⟩
      | none =>
        have := List.find?_eq_none.mp hf r0 hr0m
        rw [hr0ov] at this; exact absurd rfl this
    have hFO := firstOverlap_spec hv hok hlkFO hlkFG hlkP hlkL hown hr hc hklo hkhi d
    rw [hw] at hFO
    refine ex_call_to hov0 (c_args_two_eval hpar (ev_pq hrow hrlo) (ev_pq hrow hrhi)) hFO ?_
    let l1 := loc.set "_ov" (encPtr (some w))
    have h1ov : l1.get? "_ov" = some (encPtr (some w)) := gss hov0
    have hnn : evalExpr (m.toStore l1) (notNull "_ov" cfg.c.elem) = .ok (.bool true) := ev_ne_null_ptr h1ov _
    refine ex_when hnn ?_
    simp only [if_true, List.cons_append]
    exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩

/-! ## `InsertMerge` -/

private theorem split_disj_for_merge {α : Type} [DecidableEq α] (lo hi : α → Nat) {zs : List α}
    (hd : Disj lo hi zs) (hnd : zs.Nodup) {a b : Nat} (hab : a < b) :
    let pre := zs.filter (fun r => decide (hi r < a))
    let mid := zs.filter (touchesOrMeets lo hi a b)
    let suf := zs.filter (fun r => decide (b < lo r))
    zs = pre ++ mid ++ suf ∧
    (let r := zs.find? (fun y => decide (a ≤ lo y))
     let p := match r with | some u => prevB none zs u | none => zs.getLast?
     (match p with | some w => if a ≤ hi w then some w else r | none => r) = (mid ++ suf).head?) := by
  dsimp only
  have hpart : ∀ xs : List α, Disj lo hi xs →
      xs = xs.filter (fun r => decide (hi r < a)) ++
           xs.filter (touchesOrMeets lo hi a b) ++
           xs.filter (fun r => decide (b < lo r)) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hdx
      have hxn := disj_nonempty lo hi hdx x List.mem_cons_self
      have hrest := ih (disj_tail lo hi hdx)
      simp only [List.filter_cons, touchesOrMeets]
      by_cases h1 : hi x < a
      · have h2 : ¬ (lo x ≤ b ∧ a ≤ hi x) := by omega
        have h3 : ¬ (b < lo x) := by omega
        simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
        exact congrArg (x :: ·) hrest
      · by_cases h3 : b < lo x
        · have h2 : ¬ (lo x ≤ b ∧ a ≤ hi x) := by omega
          have hall_gt : ∀ y ∈ rest, b < lo y := fun y hy => by
            have := disj_head_le_all lo hi hdx y hy; omega
          have hpre_nil : rest.filter (fun r => decide (hi r < a)) = [] :=
            List.filter_eq_nil_iff.mpr (fun y hy => by
              have := hall_gt y hy; have := disj_nonempty lo hi (disj_tail lo hi hdx) y hy; simp; omega)
          have hmid_nil : rest.filter (touchesOrMeets lo hi a b) = [] :=
            List.filter_eq_nil_iff.mpr (fun y hy => by have := hall_gt y hy; simp [touchesOrMeets]; omega)
          have hsuf_all : rest.filter (fun r => decide (b < lo r)) = rest :=
            List.filter_eq_self.mpr (fun y hy => decide_eq_true (hall_gt y hy))
          simp [h1, h2, h3, hpre_nil, hmid_nil, hsuf_all]
        · have h2 : lo x ≤ b ∧ a ≤ hi x := by omega
          have hall_ge : ∀ y ∈ rest, a ≤ hi y := fun y hy => by
            have := disj_head_le_all lo hi hdx y hy
            have := disj_nonempty lo hi (disj_tail lo hi hdx) y hy; omega
          have hpre_nil : rest.filter (fun r => decide (hi r < a)) = [] :=
            List.filter_eq_nil_iff.mpr (fun y hy => by have := hall_ge y hy; simp; omega)
          simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
            hpre_nil, List.nil_append, List.cons_append]
          have hrest' : rest = rest.filter (touchesOrMeets lo hi a b) ++ rest.filter (fun r => decide (b < lo r)) := by
            simpa [hpre_nil] using hrest
          exact congrArg (x :: ·) hrest'
  have hsplit := hpart zs hd
  refine ⟨hsplit, ?_⟩
  cases hr : zs.find? (fun y => decide (a ≤ lo y)) with
  | none =>
    have hall : ∀ y ∈ zs, lo y < a := fun y hy => by
      have h := List.find?_eq_none.mp hr y hy; simp at h; omega
    have hsuf_nil : zs.filter (fun r => decide (b < lo r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by have := hall y hy; simp; omega)
    cases hlast : zs.getLast? with
    | none =>
      have hnil : zs = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil; rfl
    | some w =>
      obtain ⟨pre0, rfl⟩ := eq_append_last_of_getLast? hlast
      have hw_lo : lo w < a := hall w (List.mem_append_right _ List.mem_cons_self)
      have hpre0_lt : ∀ y ∈ pre0, hi y < a := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        have hyw : hi y ≤ lo w := (List.pairwise_append.mp hpw).2.2 y hy w List.mem_cons_self
        omega
      have hmid_pre0 : pre0.filter (touchesOrMeets lo hi a b) = [] :=
        List.filter_eq_nil_iff.mpr (fun y hy => by have := hpre0_lt y hy; simp [touchesOrMeets]; omega)
      rw [hsuf_nil, List.append_nil, List.filter_append, hmid_pre0, List.nil_append]
      simp only [List.filter_cons, List.filter_nil, touchesOrMeets]
      by_cases haw : a ≤ hi w
      · simp [haw, (by omega : lo w ≤ b)]
      · simp [haw]
  | some u =>
    dsimp only
    obtain ⟨L, R, hLR, hL, hu_ge⟩ := (find?_eq_some_iff_split (p := fun y => decide (a ≤ lo y))).mp hr
    have hau : a ≤ lo u := of_decide_eq_true hu_ge
    have hL_lt : ∀ y ∈ L, lo y < a := fun y hy => by have := hL y hy; simp at this; omega
    have hun : lo u < hi u := disj_nonempty lo hi hd u (hLR ▸ List.mem_append_right _ List.mem_cons_self)
    have huR_ge : ∀ y ∈ u :: R, a ≤ hi y := fun y hy => by
      have hyn := disj_nonempty lo hi hd y (hLR ▸ List.mem_append_right _ hy)
      rcases List.mem_cons.mp hy with rfl | hyR
      · omega
      · have hpw := disj_pairwise_lo lo hi hd
        rw [hLR] at hpw
        have huy : hi u ≤ lo y := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hyR
        omega
    have hL_suf : L.filter (fun r => decide (b < lo r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by have := hL_lt y hy; simp; omega)
    have huR_pre : (u :: R).filter (fun r => decide (hi r < a)) = [] :=
      List.filter_eq_nil_iff.mpr (fun y hy => by have := huR_ge y hy; simp; omega)
    have hprev : prevB none zs u = L.getLast? := by rw [hLR]; exact prevB_split (hLR ▸ hnd)
    rw [hprev]
    have huR_split : (u :: R).filter (touchesOrMeets lo hi a b) ++ (u :: R).filter (fun r => decide (b < lo r)) = u :: R := by
      have h1 := hpart (u :: R) (by
        have hdrop : ∀ xs ys : List α, Disj lo hi (xs ++ ys) → Disj lo hi ys := fun xs ys => by
          induction xs with
          | nil => exact id
          | cons _ ts ih => intro h; exact ih (disj_tail lo hi h)
        exact hdrop L (u :: R) (hLR ▸ hd))
      simpa [huR_pre] using h1.symm
    cases hlast : L.getLast? with
    | none =>
      have hnil : L = [] := List.getLast?_eq_none_iff.mp hlast
      subst hnil; rw [hLR, List.nil_append, huR_split]; rfl
    | some w =>
      obtain ⟨L0, hL0⟩ := eq_append_last_of_getLast? hlast
      have hw_lo : lo w < a := hL_lt w (hL0 ▸ List.mem_append_right _ List.mem_cons_self)
      have hL0_lt : ∀ y ∈ L0, hi y < a := fun y hy => by
        have hpw := disj_pairwise_lo lo hi hd
        rw [hLR, hL0] at hpw
        have hpwL := (List.pairwise_append.mp hpw).1
        have hyw : hi y ≤ lo w := (List.pairwise_append.mp hpwL).2.2 y hy w List.mem_cons_self
        omega
      have hL0_mid : L0.filter (touchesOrMeets lo hi a b) = [] :=
        List.filter_eq_nil_iff.mpr (fun y hy => by have := hL0_lt y hy; simp [touchesOrMeets]; omega)
      rw [hLR, List.filter_append, List.filter_append, hL_suf, List.nil_append, List.append_assoc, huR_split,
          hL0, List.filter_append, hL0_mid, List.nil_append]
      simp only [List.filter_cons, List.filter_nil, touchesOrMeets]
      by_cases haw : a ≤ hi w
      · simp [haw, (by omega : lo w ≤ b)]
      · simp [haw]

private theorem nextAfter_split_head {α : Type} [DecidableEq α] :
    ∀ {pre suf : List α} {x : α}, (pre ++ x :: suf).Nodup →
      nextAfter (pre ++ x :: suf) x = suf.head?
  | [], suf, x, _ => by cases suf <;> simp [nextAfter]
  | a :: pre, suf, x, hnd => by
    have hne : a ≠ x := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_append_right pre List.mem_cons_self)
    simp only [List.cons_append, nextAfter, hne, ↓reduceIte]
    exact nextAfter_split_head (List.nodup_cons.mp hnd).2

private theorem insertBy_append_between {α : Type} (k : α → Nat) (q : α) :
    ∀ {pre suf : List α}, (∀ r ∈ pre, k r ≤ k q) → (∀ r ∈ suf, k q < k r) →
      insertBy k true q (pre ++ suf) = pre ++ [q] ++ suf
  | [], [], _, _ => rfl
  | [], s :: ss, _, hsuf => by
    have hlt := hsuf s List.mem_cons_self
    simp [insertBy, Side.ahead, hlt]
  | a :: ps, suf, hpre, hsuf => by
    have ha := hpre a List.mem_cons_self
    have hnot : ¬ (k q < k a) := by omega
    simp only [List.cons_append, insertBy, Side.ahead, ↓reduceIte, hnot]
    exact congrArg (a :: ·) (insertBy_append_between k q (fun r hr => hpre r (List.mem_cons_of_mem _ hr)) hsuf)

/-- **`InsertMerge(row)`**: given `Delete` removing any listed row from `I`, and starting from a
`Maximal` range map, absorbs and deletes every row meeting or touching `q` (`a = lo q < b = hi q`),
widens `q` to `[mergeLo, mergeHi)`, and inserts `q` into the tree (`mergeList`). -/
theorem insertMerge_after {cfg : Cfg} {del : Ident} {p : Program}
    (hv : cfg.Valid) (hok : TreeNamesOk p cfg.toTr)
    (hlk : lookupFun p (cfg.c.fn "InsertMerge") = .ok (insertMergeDef cfg del))
    (hlkFG : lookupFun p (cfg.c.fn "FirstGe") = .ok (Rbtree.firstGeDef cfg.c cfg.vt))
    (hlkP : lookupFun p (cfg.c.fn "Prev") = .ok (Rbtree.prevDef cfg.c))
    (hlkL : lookupFun p (cfg.c.fn "Last") = .ok (Rbtree.lastDef cfg.c))
    (hlkN : lookupFun p (cfg.c.fn "Next") = .ok (Rbtree.nextDef cfg.c))
    (hlkII : lookupFun p (cfg.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef cfg.c))
    (hlkI : lookupFun p (cfg.c.fn "Insert") = .ok (Rbtree.insertDef cfg.c))
    {o q : Path} (hown : OwnerAt cfg.c o) {d : Nat}
    (lo hi : Path → Nat)
    (I : Mem → List Path → Prop)
    (hI : ∀ m zs, I m zs → RRep cfg m o lo hi zs)
    -- `q` is separate from `o` and all rows in `zs`, stays ready, and writing `q.lofld`/`q.hifld` keeps `I`
    (hWLo : ∀ m zs v, I m zs → I (wrP m q cfg.lofld v) zs)
    (hWHi : ∀ m zs v, I m zs → I (wrP m q cfg.hifld v) zs)
    -- `Delete` removes `cur` from `pre ++ cur :: suf`, keeping `q`'s fields untouched
    (hD : ∀ m pre cur suf, I m (pre ++ cur :: suf) →
      ∃ m', callAt p (d + 3) m del [.ptr cur] = .ok (m', none) ∧ I m' (pre ++ suf) ∧
        rdP m' q cfg.lofld = rdP m q cfg.lofld ∧ rdP m' q cfg.hifld = rdP m q cfg.hifld ∧
        (∀ nq, node cfg.toTr m q = some nq → node cfg.toTr m' q = some nq) ∧
        rdP m' q cfg.toTr.next = rdP m q cfg.toTr.next ∧
        rdP m' q cfg.toTr.prev = rdP m q cfg.toTr.prev ∧
        rdP m' q cfg.toTr.inl = rdP m q cfg.toTr.inl)
    {m : Mem} {zs : List Path} {a b : Nat}
    (h0 : I m zs) (hmax0 : Maximal lo hi zs) (hq : q ∉ zs) (hsep : SepOn o (q :: zs))
    {nq : Node Path} (hn : node cfg.toTr m q = some nq)
    (hP : IsP (rdP m q cfg.toTr.next)) (hQ : IsP (rdP m q cfg.toTr.prev))
    (hInl : rdP m q cfg.toTr.inl = some (.bool false))
    (hloQ : HasLo cfg m q a) (hhiQ : HasHi cfg m q b) (hab : a < b)
    (hc : zs.length + 2 < 2 ^ 32) :
    ∃ m' mIns,
      callAt p (d + 4) m (cfg.c.fn "InsertMerge") (argsV cfg.c o ++ [.ptr q]) = .ok (m', none) ∧
      I mIns (zs.filter (fun r => decide (hi r < a)) ++ zs.filter (fun r => decide (b < lo r))) ∧
      HasLo cfg mIns q (mergeLo lo hi a b zs) ∧ HasHi cfg mIns q (mergeHi lo hi a b zs) ∧
      cfg.toTr.Rep m' o (mergeList lo hi a b zs q) ∧
      HasLo cfg m' q (mergeLo lo hi a b zs) ∧ HasHi cfg m' q (mergeHi lo hi a b zs) ∧
      PWrites (cfg.toTr.sideFp o (q :: (zs.filter (fun r => decide (hi r < a)) ++ zs.filter (fun r => decide (b < lo r))))) mIns m' := by
  have hr0 := hI m zs h0
  have hfr := frame_fnPV (c := cfg.c) (m := m) hown (hr0.tree.glob hown) (op := "InsertMerge")
    (ps := [("row", cfg.c.eT)]) (r := none)
    (ls := [u32L "_k", u32L "_i", ptrL "_r" cfg.c.elem, ptrL "_p" cfg.c.elem,
            ptrL "_cur" cfg.c.elem, ptrL "_nxt" cfg.c.elem])
    (body := [ set (lv "_k") (cfg.c.rpf "n")
             , callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rf "row" cfg.lofld])
             , .cond (notNull "_r" cfg.c.elem)
                 (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
                 (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
             , .cond (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld)))
                 (blk [set (lv "_cur") (rv "_p")])
                 (blk [set (lv "_cur") (rv "_r")])
             , loopW "_i" (.var "_k")
                 (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)))
                 [ callTo "_nxt" (cfg.c.fn "Next") [rv "_cur"]
                 , when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld))
                     [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]
                 , when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld))
                     [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]
                 , call del [rv "_cur"]
                 , set (lv "_cur") (rv "_nxt") ]
             , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"]) ])
    rfl (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV cfg.c o [("row", cfg.c.eT)] [.ptr q]
    [u32L "_k", u32L "_i", ptrL "_r" cfg.c.elem, ptrL "_p" cfg.c.elem,
     ptrL "_cur" cfg.c.elem, ptrL "_nxt" cfg.c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hrow : loc.get? "row" = some (.ptr q) := by rw [← hloc]; frame_get hown
  have hk0 : (loc.get? "_k").isSome := by rw [← hloc]; frame_get hown
  have hr_0 : (loc.get? "_r").isSome := by rw [← hloc]; frame_get hown
  have hp_0 : (loc.get? "_p").isSome := by rw [← hloc]; frame_get hown
  have hcur0 : (loc.get? "_cur").isSome := by rw [← hloc]; frame_get hown
  have hnxt0 : (loc.get? "_nxt").isSome := by rw [← hloc]; frame_get hown
  have hbody : (insertMergeDef cfg del).body = Stmt.block
      [ set (lv "_k") (cfg.c.rpf "n")
      , callTo "_r" (cfg.c.fn "FirstGe") (cfg.c.args ++ [rf "row" cfg.lofld])
      , .cond (notNull "_r" cfg.c.elem)
          (blk [callTo "_p" (cfg.c.fn "Prev") [rv "_r"]])
          (blk [callTo "_p" (cfg.c.fn "Last") cfg.c.args])
      , .cond (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld)))
          (blk [set (lv "_cur") (rv "_p")])
          (blk [set (lv "_cur") (rv "_r")])
      , loopW "_i" (.var "_k")
          (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)))
          [ callTo "_nxt" (cfg.c.fn "Next") [rv "_cur"]
          , when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld))
              [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]
          , when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld))
              [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]
          , call del [rv "_cur"]
          , set (lv "_cur") (rv "_nxt") ]
      , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"]) ] := rfl
  let pre := zs.filter (fun r => decide (hi r < a))
  let mid := zs.filter (touchesOrMeets lo hi a b)
  let suf := zs.filter (fun r => decide (b < lo r))
  obtain ⟨hsplit, hstart⟩ := split_disj_for_merge lo hi hr0.disj hr0.tree.nodup hab
  have hmid_le_len : mid.length ≤ zs.length := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_append] at hlen
    dsimp only [mid]
    omega
  have hnk : (UInt32.ofNat zs.length).toNat = zs.length :=
    UInt32.toNat_ofNat_of_lt' (by change zs.length < 2 ^ 32; omega)
  obtain ⟨vlo0, hrlo0, hklo0⟩ := hasLo_read hloQ
  obtain ⟨vhi0, hrhi0, hkhi0⟩ := hasHi_read hhiQ
  have hFG := Rbtree.rep_firstGe hv.2.1 hok hlkFG hown hr0.tree (by omega) hklo0 (d + 2)
  have hfg_congr : zs.find? (fun y => decide (a ≤ keyOf (node cfg.toTr m) y)) =
      zs.find? (fun y => decide (a ≤ lo y)) :=
    Side.find?_congr (fun y hy => by rw [hr0.los y hy])
  rw [hfg_congr] at hFG
  -- Node-field preservation when writing `q.lofld` or `q.hifld`:
  have hnd := hv.2.1.distinct
  have wrLo_keeps_node : ∀ (mx : Mem) (v : Value) (nv : Nat),
      decKey cfg.vt (some v) = some nv → (rdP mx q cfg.lofld).isSome →
      (∃ n, node cfg.toTr mx q = some n) → (∃ n, node cfg.toTr (wrP mx q cfg.lofld v) q = some n) := by
    intro mx v nv hdv hsome ⟨n, hn'⟩
    refine ⟨{ n with key := nv }, ?_⟩
    have hns := Lens.node_some hn'
    have hsepq := Sep.refl q
    have hrd_key : rdP (wrP mx q cfg.lofld v) q cfg.toTr.key = some v := by
      show rdP (wrP mx q cfg.lofld v) q cfg.lofld = some v
      rw [rdP_wrP hsepq]; simp [hsome]
    have hrd_ne : ∀ f, f ≠ cfg.lofld → rdP (wrP mx q cfg.lofld v) q f = rdP mx q f := fun f hf => by
      rw [rdP_wrP hsepq]; simp [hf]
    have hdv' : decKey cfg.toTr.kt (some v) = some nv := hdv
    unfold node
    rw [hrd_key, hdv',
        hrd_ne cfg.toTr.left hnd.key_left.symm,
        hrd_ne cfg.toTr.right hnd.key_right.symm,
        hrd_ne cfg.toTr.parent hnd.key_parent.symm,
        hrd_ne cfg.toTr.red hnd.key_red.symm,
        hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2]
    cases n.left <;> cases n.right <;> cases n.parent <;> rfl
  have wrHi_keeps_node : ∀ (mx : Mem) (v : Value),
      (∃ n, node cfg.toTr mx q = some n) → (∃ n, node cfg.toTr (wrP mx q cfg.hifld v) q = some n) := by
    intro mx v ⟨n, hn'⟩
    refine ⟨n, ?_⟩
    have hsepq := Sep.refl q
    have hrd_ne : ∀ f, f ∈ cfg.toTr.rowFields → rdP (wrP mx q cfg.hifld v) q f = rdP mx q f := fun f hf => by
      have hne : f ≠ cfg.hifld := fun e => hv.2.2.1 (e ▸ hf)
      rw [rdP_wrP hsepq]; simp [hne]
    unfold node at hn' ⊢
    rw [hrd_ne cfg.toTr.key (by simp [Tr.rowFields]),
        hrd_ne cfg.toTr.left (by simp [Tr.rowFields]),
        hrd_ne cfg.toTr.right (by simp [Tr.rowFields]),
        hrd_ne cfg.toTr.parent (by simp [Tr.rowFields]),
        hrd_ne cfg.toTr.red (by simp [Tr.rowFields])]
    exact hn'
  have wrLo_keeps_other : ∀ (mx : Mem) (v : Value) (f : Ident), f ≠ cfg.lofld →
      rdP (wrP mx q cfg.lofld v) q f = rdP mx q f := fun mx v f hf => by
    rw [rdP_wrP (Sep.refl q)]; simp [hf]
  have wrHi_keeps_other : ∀ (mx : Mem) (v : Value) (f : Ident), f ≠ cfg.hifld →
      rdP (wrP mx q cfg.hifld v) q f = rdP mx q f := fun mx v f hf => by
    rw [rdP_wrP (Sep.refl q)]; simp [hf]
  have hlo_ne_hi : cfg.lofld ≠ cfg.hifld := fun e => hv.2.2.1 (e ▸ by simp [Tr.rowFields, Cfg.toTr])
  -- Loop invariant `J i`: after absorbing `mid.take i`, tree holds `pre ++ mid.drop i ++ suf`,
  -- `_cur` points to `(mid.drop i ++ suf).head?`, and `q` holds `lo = foldl min (mid.take i) a`
  -- and `hi = foldl max (mid.take i) b`.
  let loAt : Nat → Nat := fun i => (mid.take i).foldl (fun acc r => Nat.min acc (lo r)) a
  let hiAt : Nat → Nat := fun i => (mid.take i).foldl (fun acc r => Nat.max acc (hi r)) b
  let J : Nat → CSubset.Store → Prop := fun i σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "row" = some (.ptr q) ∧
    l.get? "_cur" = some (encPtr (mid.drop i ++ suf).head?) ∧ (l.get? "_nxt").isSome ∧
    I mi (pre ++ mid.drop i ++ suf) ∧
    HasLo cfg mi q (loAt i) ∧ HasHi cfg mi q (hiAt i) ∧
    (∃ nq', node cfg.toTr mi q = some nq') ∧
    IsP (rdP mi q cfg.toTr.next) ∧ IsP (rdP mi q cfg.toTr.prev) ∧
    rdP mi q cfg.toTr.inl = some (.bool false) ∧
    i ≤ mid.length
  let E : CSubset.Store → Prop := fun σ => ∃ mi l, σ = mi.toStore l ∧
    l.get? "parent" = some (.ptr o) ∧ l.get? "row" = some (.ptr q) ∧
    I mi (pre ++ suf) ∧
    HasLo cfg mi q (mergeLo lo hi a b zs) ∧ HasHi cfg mi q (mergeHi lo hi a b zs) ∧
    (∃ nq', node cfg.toTr mi q = some nq') ∧
    IsP (rdP mi q cfg.toTr.next) ∧ IsP (rdP mi q cfg.toTr.prev) ∧
    rdP mi q cfg.toTr.inl = some (.bool false)
  let Post : Mem → Prop := fun m' => ∃ mIns,
    I mIns (pre ++ suf) ∧
    HasLo cfg mIns q (mergeLo lo hi a b zs) ∧ HasHi cfg mIns q (mergeHi lo hi a b zs) ∧
    cfg.toTr.Rep m' o (mergeList lo hi a b zs q) ∧
    HasLo cfg m' q (mergeLo lo hi a b zs) ∧ HasHi cfg m' q (mergeHi lo hi a b zs) ∧
    PWrites (cfg.toTr.sideFp o (q :: (pre ++ suf))) mIns m'
  -- Continuation from after `_cur` is initialized to `(mid ++ suf).head?`!
  have runLoopAndInsert : ∀ (lcur : Env),
      lcur.get? "parent" = some (.ptr o) →
      lcur.get? "row" = some (.ptr q) →
      lcur.get? "_k" = some (.u32 (UInt32.ofNat zs.length)) →
      lcur.get? "_cur" = some (encPtr (mid ++ suf).head?) →
      (lcur.get? "_nxt").isSome →
      Ex p (cl p (d + 3 + 1))
        [ loopW "_i" (.var "_k")
            (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)))
            [ callTo "_nxt" (cfg.c.fn "Next") [rv "_cur"]
            , when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld))
                [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]
            , when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld))
                [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]
            , call del [rv "_cur"]
            , set (lv "_cur") (rv "_nxt") ]
        , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"]) ]
        (m.toStore lcur)
        (fun σ' oc => outV oc = none ∧ Post σ'.toMem) := by
    intro lcur hcp hcr hck hcc hcn
    refine ex_forW_inv (evalIndex_var hck) J E (fun i σ hi_lt hJ => ?_) (fun σ hJ => ?_)
      ⟨m, lcur, rfl, hcp, hcr, hcc, hcn, by rw [List.drop_zero, ← hsplit]; exact h0, hloQ, hhiQ, ⟨nq, hn⟩, hP, hQ, hInl, Nat.zero_le _⟩
      (fun σ' hE => ?_)
    · rw [hnk] at hi_lt
      obtain ⟨mi, l, rfl, hlp, hlrow, hlcur, hlnxt, hIi, hloi, hhii, hni, hPi, hQi, hInli, himid⟩ := hJ
      rw [toStore_setLocal]
      let li := l.set "_i" (.u32 (UInt32.ofNat i))
      have hli : ∀ y, y ≠ "_i" → li.get? y = l.get? y := fun y hy => by simp only [li]; rw [Env.get?_set_ne _ hy]
      have hlp' : li.get? "parent" = some (.ptr o) := by rw [hli _ (by decide)]; exact hlp
      have hlrow' : li.get? "row" = some (.ptr q) := by rw [hli _ (by decide)]; exact hlrow
      have hlcur' : li.get? "_cur" = some (encPtr (mid.drop i ++ suf).head?) := by rw [hli _ (by decide)]; exact hlcur
      have hlnxt' : (li.get? "_nxt").isSome := by rw [hli _ (by decide)]; exact hlnxt
      have hri := hI mi _ hIi
      obtain ⟨vlo_q, hrlo_q, hklo_q⟩ := hasLo_read hloi
      obtain ⟨vhi_q, hrhi_q, hkhi_q⟩ := hasHi_read hhii
      by_cases hilt : i < mid.length
      · -- `mid.drop i = cur :: rest`
        obtain ⟨cur, rest, hcr_eq⟩ : ∃ cur rest, mid.drop i = cur :: rest :=
          List.exists_cons_of_ne_nil (by simp; omega)
        have hcur_mem_mid : cur ∈ mid := by
          have : cur ∈ mid.drop i := by rw [hcr_eq]; exact List.mem_cons_self
          exact List.mem_of_mem_drop this
        have hcur_tm : lo cur ≤ b ∧ a ≤ hi cur := of_decide_eq_true (List.mem_filter.mp hcur_mem_mid).2
        have hhi_ge_b : b ≤ hiAt i := foldl_max_ge hi (mid.take i) b
        have hcur_le : lo cur ≤ hiAt i := Nat.le_trans hcur_tm.1 hhi_ge_b
        have hlist_eq : pre ++ mid.drop i ++ suf = pre ++ cur :: (rest ++ suf) := by
          rw [hcr_eq]; simp [List.append_assoc]
        have hcur_mem : cur ∈ pre ++ mid.drop i ++ suf := by
          rw [hlist_eq]; exact List.mem_append_right _ List.mem_cons_self
        rw [hcr_eq, List.cons_append, List.head?_cons] at hlcur'
        obtain ⟨vlo_c, hrlo_c, hklo_c⟩ := hri.tree.key hcur_mem
        rw [hri.los cur hcur_mem] at hklo_c
        obtain ⟨vhi_c, hrhi_c, hkhi_c⟩ := hasHi_read (hri.his cur hcur_mem)
        have hnn : evalExpr (mi.toStore li) (notNull "_cur" cfg.c.elem) = .ok (.bool true) := ev_ne_null_ptr hlcur' _
        have hle_ev : evalExpr (mi.toStore li) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)) = .ok (.bool true) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_pq hlcur' hrlo_c) (ev_pq hlrow' hrhi_q)
            (eval_le_decKey hv.1 hklo_c hkhi_q)).trans ?_
          simp [hcur_le]
        have hguard : evalExpr (mi.toStore li)
            (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld))) = .ok (.bool true) := by
          simp only [land, evalExpr, hnn, hle_ev, bind, Except.bind]
        have hNext := Rbtree.rep_next (t := cfg.toTr) hlkN hri.tree hcur_mem (d + 3)
        have hnext_eq : nextAfter (pre ++ mid.drop i ++ suf) cur = (rest ++ suf).head? := by
          rw [hlist_eq]; exact nextAfter_split_head (hlist_eq ▸ hri.tree.nodup)
        rw [hnext_eq] at hNext
        refine Or.inr ⟨hguard, ?_⟩
        refine ex_call_to (d := d + 3) hlnxt' (args1 (ev_var hlcur')) hNext ?_
        let l1 := li.set "_nxt" (encPtr (rest ++ suf).head?)
        have h1p : l1.get? "parent" = some (.ptr o) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hlp'
        have h1row : l1.get? "row" = some (.ptr q) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hlrow'
        have h1cur : l1.get? "_cur" = some (.ptr cur) := by simp only [l1]; rw [Env.get?_set_ne _ (by decide)]; exact hlcur'
        have h1nxt : l1.get? "_nxt" = some (encPtr (rest ++ suf).head?) := gss hlnxt'
        -- Step A: maybe update `q.lofld`
        have hlt_lo : evalExpr (mi.toStore l1) (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld)) =
            .ok (.bool (decide (lo cur < loAt i))) :=
          ev_bin_ok (by decide) (by decide) (ev_pq h1cur hrlo_c) (ev_pq h1row hrlo_q)
            (eval_lt_decKey hv.1 hklo_c hklo_q)
        -- Helper: `mid.take (i + 1) = mid.take i ++ [cur]`
        have htake1 : mid.take (i + 1) = mid.take i ++ [cur] := by
          rw [List.take_add_one]
          have hget : mid[i]? = some cur := by
            have h1 := congrArg List.head? hcr_eq
            simpa [List.head?_drop] using h1
          rw [hget]; rfl
        have hlo_next : loAt (i + 1) = Nat.min (loAt i) (lo cur) := by
          show (mid.take (i + 1)).foldl _ a = _; rw [htake1, List.foldl_append]; rfl
        have hhi_next : hiAt (i + 1) = Nat.max (hiAt i) (hi cur) := by
          show (mid.take (i + 1)).foldl _ b = _; rw [htake1, List.foldl_append]; rfl
        have hdrop1 : mid.drop (i + 1) = rest := by
          rw [← List.tail_drop, hcr_eq]; rfl
        -- Execute both `when`s, `Delete`, and `_cur = _nxt` cleanly via `ex_join`!
        let m1 := if lo cur < loAt i then wrP mi q cfg.lofld vlo_c else mi
        let m2 := if hiAt i < hi cur then wrP m1 q cfg.hifld vhi_c else m1
        have hcur_ne_q : cur ≠ q := fun e => hq (e ▸ (List.mem_filter.mp hcur_mem_mid).1)
        have hcur_sep_q : q.overlaps cur = false :=
          (hsep q cur (Or.inr List.mem_cons_self) (Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mp hcur_mem_mid).1))).resolve_left hcur_ne_q.symm
        have hm1_props : I m1 (pre ++ mid.drop i ++ suf) ∧
            HasLo cfg m1 q (loAt (i + 1)) ∧ HasHi cfg m1 q (hiAt i) ∧
            rdP m1 q cfg.hifld = some vhi_q ∧ rdP m1 cur cfg.hifld = some vhi_c ∧
            (∃ nq', node cfg.toTr m1 q = some nq') ∧
            IsP (rdP m1 q cfg.toTr.next) ∧ IsP (rdP m1 q cfg.toTr.prev) ∧
            rdP m1 q cfg.toTr.inl = some (.bool false) := by
          by_cases hlt : lo cur < loAt i
          · simp only [m1, hlt, ↓reduceIte]
            have hmin : loAt (i + 1) = lo cur := by rw [hlo_next]; simp [Nat.min]; omega
            refine ⟨hWLo mi _ vlo_c hIi, ?_, ?_, ?_, ?_,
              wrLo_keeps_node mi vlo_c (lo cur) hklo_c (by rw [hrlo_q]; rfl) hni,
              by rw [wrLo_keeps_other _ _ _ hnd.key_next.symm]; exact hPi,
              by rw [wrLo_keeps_other _ _ _ hnd.key_prev.symm]; exact hQi,
              by rw [wrLo_keeps_other _ _ _ hnd.key_inl.symm]; exact hInli⟩
            · unfold HasLo; rw [hmin, rdP_wrP (Sep.refl q)]
              have hklo_c' : decKey cfg.vt (some vlo_c) = some (lo cur) := hklo_c
              simp [hrlo_q, hklo_c']
            · unfold HasHi; rw [wrLo_keeps_other _ _ _ hlo_ne_hi.symm]; exact hhii
            · rw [wrLo_keeps_other _ _ _ hlo_ne_hi.symm]; exact hrhi_q
            · rw [rdP_wrP (Or.inr hcur_sep_q)]; simp [hcur_ne_q.symm, hrhi_c]
          · simp only [m1, hlt, ↓reduceIte]
            have hmin : loAt (i + 1) = loAt i := by rw [hlo_next]; simp [Nat.min]; omega
            exact ⟨hIi, hmin ▸ hloi, hhii, hrhi_q, hrhi_c, hni, hPi, hQi, hInli⟩
        obtain ⟨hI1, hlo1, hhi1, hrhi_q1, hrhi_c1, hn1, hP1, hQ1, hInl1⟩ := hm1_props
        have hm2_props : I m2 (pre ++ mid.drop i ++ suf) ∧
            HasLo cfg m2 q (loAt (i + 1)) ∧ HasHi cfg m2 q (hiAt (i + 1)) ∧
            (∃ nq', node cfg.toTr m2 q = some nq') ∧
            IsP (rdP m2 q cfg.toTr.next) ∧ IsP (rdP m2 q cfg.toTr.prev) ∧
            rdP m2 q cfg.toTr.inl = some (.bool false) := by
          by_cases hlt : hiAt i < hi cur
          · simp only [m2, hlt, ↓reduceIte]
            have hmax : hiAt (i + 1) = hi cur := by rw [hhi_next]; simp [Nat.max]; omega
            refine ⟨hWHi m1 _ vhi_c hI1, ?_, ?_, wrHi_keeps_node m1 vhi_c hn1,
              by rw [wrHi_keeps_other _ _ _ (fun e => hv.2.2.1 (e ▸ by simp [Tr.rowFields]))]; exact hP1,
              by rw [wrHi_keeps_other _ _ _ (fun e => hv.2.2.1 (e ▸ by simp [Tr.rowFields]))]; exact hQ1,
              by rw [wrHi_keeps_other _ _ _ (fun e => hv.2.2.1 (e ▸ by simp [Tr.rowFields]))]; exact hInl1⟩
            · unfold HasLo; rw [wrHi_keeps_other _ _ _ hlo_ne_hi]; exact hlo1
            · unfold HasHi; rw [hmax, rdP_wrP (Sep.refl q)]; simp [hrhi_q1, hkhi_c]
          · simp only [m2, hlt, ↓reduceIte]
            have hmax : hiAt (i + 1) = hiAt i := by rw [hhi_next]; simp [Nat.max]; omega
            exact ⟨hI1, hlo1, hmax ▸ hhi1, hn1, hP1, hQ1, hInl1⟩
        obtain ⟨hI2, hlo2, hhi2, hn2, hP2, hQ2, hInl2⟩ := hm2_props
        have hstep1 : Ex p (cl p (d + 3 + 1))
            [when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld)) [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]]
            (mi.toStore l1) (fun σ' oc => oc = .normal ∧ σ'.toMem = m1 ∧ σ'.loc = l1) := by
          refine ex_when hlt_lo ?_
          by_cases hlt : lo cur < loAt i
          · simp only [hlt, decide_true, if_true, List.append_nil, m1]
            exact ex_cons (x_set_pq h1row hrlo_q (ev_pq h1cur hrlo_c)) (ex_nil ⟨rfl, rfl, rfl⟩)
          · simp only [hlt, decide_false, Bool.false_eq_true, if_false, List.nil_append, m1]
            exact ex_nil ⟨rfl, rfl, rfl⟩
        have hlt_hi : evalExpr (m1.toStore l1) (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld)) =
            .ok (.bool (decide (hiAt i < hi cur))) :=
          ev_bin_ok (by decide) (by decide) (ev_pq h1row hrhi_q1) (ev_pq h1cur hrhi_c1)
            (eval_lt_decKey hv.1 hkhi_q hkhi_c)
        have hstep2 : Ex p (cl p (d + 3 + 1))
            [when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld)) [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]]
            (m1.toStore l1) (fun σ' oc => oc = .normal ∧ σ'.toMem = m2 ∧ σ'.loc = l1) := by
          refine ex_when hlt_hi ?_
          by_cases hlt : hiAt i < hi cur
          · simp only [hlt, decide_true, if_true, List.append_nil, m2]
            exact ex_cons (x_set_pq h1row hrhi_q1 (ev_pq h1cur hrhi_c1)) (ex_nil ⟨rfl, rfl, rfl⟩)
          · simp only [hlt, decide_false, Bool.false_eq_true, if_false, List.nil_append, m2]
            exact ex_nil ⟨rfl, rfl, rfl⟩
        refine ex_join (P := fun m' l' => m' = m1 ∧ l' = l1) hstep1 ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine ex_join (P := fun m' l' => m' = m2 ∧ l' = l1) hstep2 ?_
        rintro _ _ ⟨rfl, rfl⟩
        have hI2' : I m2 (pre ++ cur :: (rest ++ suf)) := hlist_eq ▸ hI2
        obtain ⟨m3, hcD, hI3, hlo3, hhi3, hn3, hP3, hQ3, hInl3⟩ := hD m2 pre cur (rest ++ suf) hI2'
        refine ex_call (d := d + 3) (args1 (ev_var h1cur)) hcD ?_
        refine s_var (by rw [h1cur]; rfl) (ev_var h1nxt) ?_
        obtain ⟨nq2, hnq2⟩ := hn2
        refine ex_nil ⟨rfl, m3, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨nq2, hn3 nq2 hnq2⟩,
          hP3 ▸ hP2, hQ3 ▸ hQ2, hInl3 ▸ hInl2, by omega⟩
        · rw [Env.get?_set_ne _ (by decide)]; exact h1p
        · rw [Env.get?_set_ne _ (by decide)]; exact h1row
        · rw [hdrop1]; exact gss (by rw [h1cur]; rfl)
        · rw [Env.get?_set_ne _ (by decide), h1nxt]; rfl
        · rw [hdrop1, List.append_assoc]; exact hI3
        · unfold HasLo at hlo2 ⊢; rw [hlo3]; exact hlo2
        · unfold HasHi at hhi2 ⊢; rw [hhi3]; exact hhi2
      · -- `i = mid.length`: `mid.drop i = []`, `mid.take i = mid`!
        have hieq : i = mid.length := by omega
        have hdrop_nil : mid.drop i = [] := by rw [hieq]; exact List.drop_length
        have htake_all : mid.take i = mid := by rw [hieq]; exact List.take_length
        have hlo_all : loAt i = mergeLo lo hi a b zs := by simp [loAt, htake_all, mergeLo, mid]
        have hhi_all : hiAt i = mergeHi lo hi a b zs := by simp [hiAt, htake_all, mergeHi, mid]
        rw [hdrop_nil, List.nil_append] at hlcur'
        rw [hdrop_nil, List.append_nil] at hIi
        rw [hlo_all] at hloi hklo_q
        rw [hhi_all] at hhii hkhi_q
        cases hsuf : suf.head? with
        | none =>
          rw [hsuf] at hlcur'
          have hnn : evalExpr (mi.toStore li) (notNull "_cur" cfg.c.elem) = .ok (.bool false) :=
            ev_ne_null_ptr hlcur' _
          have hguard : evalExpr (mi.toStore li)
              (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld))) = .ok (.bool false) := by
            simp only [land, evalExpr, hnn, bind, Except.bind]
          exact Or.inl ⟨hguard, mi, li, rfl, hlp', hlrow', hIi, hloi, hhii, hni, hPi, hQi, hInli⟩
        | some s0 =>
          rw [hsuf] at hlcur'
          have hs0_suf : s0 ∈ suf := List.mem_of_head? hsuf
          have hs0_mem : s0 ∈ pre ++ suf := List.mem_append_right _ hs0_suf
          have hs0_gt : b < lo s0 := of_decide_eq_true (List.mem_filter.mp hs0_suf).2
          have hs0_zsm : s0 ∈ zs := (List.mem_filter.mp hs0_suf).1
          have hmh_lt : mergeHi lo hi a b zs < lo s0 := by
            have hle : mergeHi lo hi a b zs ≤ lo s0 - 1 :=
              foldl_max_le_of hi (by omega) (fun x hx => by
                have hxf := List.mem_filter.mp hx
                have := maximal_absorbed_lt_suf lo hi hmax0 hxf.1 hs0_zsm (of_decide_eq_true hxf.2).1 hs0_gt
                omega)
            omega
          obtain ⟨vlo_s, hrlo_s, hklo_s⟩ := (hI mi _ hIi).tree.key hs0_mem
          rw [(hI mi _ hIi).los s0 hs0_mem] at hklo_s
          have hnn : evalExpr (mi.toStore li) (notNull "_cur" cfg.c.elem) = .ok (.bool true) :=
            ev_ne_null_ptr hlcur' _
          have hle_ev : evalExpr (mi.toStore li) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)) = .ok (.bool false) := by
            refine (ev_bin_ok (by decide) (by decide) (ev_pq hlcur' hrlo_s) (ev_pq hlrow' hrhi_q)
              (eval_le_decKey hv.1 hklo_s hkhi_q)).trans ?_
            simp; omega
          have hguard : evalExpr (mi.toStore li)
              (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld))) = .ok (.bool false) := by
            simp only [land, evalExpr, hnn, hle_ev, bind, Except.bind]
          exact Or.inl ⟨hguard, mi, li, rfl, hlp', hlrow', hIi, hloi, hhii, hni, hPi, hQi, hInli⟩
    · -- Loop bound exhaustion: `i = zs.length`, so `mid.length = zs.length`
      obtain ⟨mi, l, rfl, hlp, hlrow, _, _, hIi, hloi, hhii, hni, hPi, hQi, hInli, himid⟩ := hJ
      rw [hnk] at hIi hloi hhii himid
      have hmid_eq : mid.length = zs.length := by omega
      have hdrop_nil : mid.drop zs.length = [] := by rw [← hmid_eq]; exact List.drop_length
      have htake_all : mid.take zs.length = mid := by rw [← hmid_eq]; exact List.take_length
      have hlo_all : loAt zs.length = mergeLo lo hi a b zs := by simp [loAt, htake_all, mergeLo, mid]
      have hhi_all : hiAt zs.length = mergeHi lo hi a b zs := by simp [hiAt, htake_all, mergeHi, mid]
      rw [hdrop_nil, List.append_nil] at hIi
      rw [hlo_all] at hloi; rw [hhi_all] at hhii
      rw [toStore_setLocal]
      refine ⟨mi, _, rfl, ?_, ?_, hIi, hloi, hhii, hni, hPi, hQi, hInli⟩
      · rw [Env.get?_set_ne _ (by decide)]; exact hlp
      · rw [Env.get?_set_ne _ (by decide)]; exact hlrow
    · -- After the loop: call `Insert(parent?, row)` on `pre ++ suf`!
      obtain ⟨mIns, l, rfl, hlp, hlrow, hIins, hloIns, hhiIns, ⟨nq', hnq'⟩, hPins, hQins, hInlIns⟩ := hE
      have hrIns := hI mIns (pre ++ suf) hIins
      have hq_not_ps : q ∉ pre ++ suf := fun hm => hq (by
        rcases List.mem_append.mp hm with h1 | h1
        · exact (List.mem_filter.mp h1).1
        · exact (List.mem_filter.mp h1).1)
      have hsep_ps : SepOn o (q :: (pre ++ suf)) := by
        have hsub : ∀ x ∈ q :: (pre ++ suf), x ∈ q :: zs := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm
          · exact List.mem_cons_self
          · rcases List.mem_append.mp hm with h1 | h1
            · exact List.mem_cons_of_mem _ (List.mem_filter.mp h1).1
            · exact List.mem_cons_of_mem _ (List.mem_filter.mp h1).1
        exact fun a b ha hb => hsep a b (ha.imp_right (hsub a)) (hb.imp_right (hsub b))
      have hlen_ps : (pre ++ suf).length + 2 < 2 ^ 32 := by
        have hlen := congrArg List.length hsplit
        simp only [List.length_append] at hlen ⊢
        dsimp only [pre, suf]
        omega
      obtain ⟨mFin, hcI, hrFin, hwFin⟩ :=
        Rbtree.rep_insert hv.2.1 hok hlkII hlkI hown hrIns.tree hq_not_ps hsep_ps hnq' hPins hQins hInlIns hlen_ps d
      have hkeyQ : keyOf (node cfg.toTr mIns) q = mergeLo lo hi a b zs := by
        have h1 := (Lens.node_some hnq').1
        dsimp only [Cfg.toTr] at h1
        unfold HasLo at hloIns
        have hkeq : nq'.key = mergeLo lo hi a b zs := Option.some.inj (h1.symm.trans hloIns)
        simp [keyOf, hnq', hkeq]
      have hpre_le : ∀ r ∈ pre, keyOf (node cfg.toTr mIns) r ≤ keyOf (node cfg.toTr mIns) q := by
        intro r hrp
        rw [hrIns.los r (List.mem_append_left _ hrp), hkeyQ]
        have hrf := List.mem_filter.mp hrp
        have hra : hi r < a := of_decide_eq_true hrf.2
        have hrn := disj_nonempty lo hi hr0.disj r hrf.1
        have hle_ml : hi r ≤ mergeLo lo hi a b zs :=
          foldl_min_ge_of lo (by omega) (fun x hx => by
            have hxf := List.mem_filter.mp hx
            exact disj_pre_lt_absorbed lo hi hr0.disj hrf.1 hxf.1 hra (of_decide_eq_true hxf.2).2)
        omega
      have hsuf_gt : ∀ r ∈ suf, keyOf (node cfg.toTr mIns) q < keyOf (node cfg.toTr mIns) r := by
        intro r hrs
        rw [hrIns.los r (List.mem_append_right _ hrs), hkeyQ]
        have hrf := List.mem_filter.mp hrs
        have hrb : b < lo r := of_decide_eq_true hrf.2
        have hml_le : mergeLo lo hi a b zs ≤ a := foldl_min_le lo _ a
        omega
      have hml_eq : insertBy (keyOf (node cfg.toTr mIns)) true q (pre ++ suf) = mergeList lo hi a b zs q :=
        insertBy_append_between (keyOf (node cfg.toTr mIns)) q hpre_le hsuf_gt
      rw [hml_eq] at hrFin
      have hloFin : HasLo cfg mFin q (mergeLo lo hi a b zs) :=
        keep_lofld_sideFp hv hwFin hsep_ps List.mem_cons_self hloIns
      have hhiFin : HasHi cfg mFin q (mergeHi lo hi a b zs) :=
        keep_hifld_sideFp hv hwFin hsep_ps List.mem_cons_self hhiIns
      refine ex_call (d := d + 3) (c_args_one_eval (fun _ => hlp) hlrow) hcI ?_
      exact ex_nil ⟨rfl, mIns, hIins, hloIns, hhiIns, hrFin, hloFin, hhiFin, hwFin⟩
  -- Now run the preamble of `insertMergeDef` (setting `_k`, `_r`, `_p`, `_cur`) and invoke `runLoopAndInsert`!
  dsimp only at hstart
  generalize hR : zs.find? (fun y => decide (a ≤ lo y)) = R at hFG hstart
  obtain ⟨m', hcall, mIns, hIins, hloIns, hhiIns, hrFin, hloFin, hhiFin, hwFin⟩ :=
    callAt_none (P := Post) hlk hfr hbody (by
      refine s_var hk0 (ev_pq hpar hr0.tree.cnt) ?_
      let lk := loc.set "_k" (.u32 (UInt32.ofNat zs.length))
      have hkp : lk.get? "parent" = some (.ptr o) := by simp only [lk]; rw [Env.get?_set_ne _ (by decide)]; exact hpar
      have hkr : lk.get? "row" = some (.ptr q) := by simp only [lk]; rw [Env.get?_set_ne _ (by decide)]; exact hrow
      have hkk : lk.get? "_k" = some (.u32 (UInt32.ofNat zs.length)) := gss hk0
      have hkr0 : (lk.get? "_r").isSome := get?_set_isSome hr_0
      have hkp0 : (lk.get? "_p").isSome := get?_set_isSome hp_0
      have hkc0 : (lk.get? "_cur").isSome := get?_set_isSome hcur0
      have hkn0 : (lk.get? "_nxt").isSome := get?_set_isSome hnxt0
      have hargFG : (cfg.c.args ++ [rf "row" cfg.lofld]).mapM (evalExpr (m.toStore lk)) = .ok (argsV cfg.c o ++ [vlo0]) := by
        unfold FieldCtx.args argsV
        cases hcg : cfg.c.glob with
        | none =>
          simp only [List.cons_append, List.nil_append]
          exact mapM_evalExpr_cons (ev_var hkp) (mapM_evalExpr_cons (ev_pq hkr hrlo0) rfl)
        | some _ =>
          simp only [List.nil_append]
          exact mapM_evalExpr_cons (ev_pq hkr hrlo0) rfl
      refine ex_call_to (d := d + 3) hkr0 hargFG hFG ?_
      let lr := lk.set "_r" (encPtr R)
      have hrp : lr.get? "parent" = some (.ptr o) := by simp only [lr]; rw [Env.get?_set_ne _ (by decide)]; exact hkp
      have hrrow : lr.get? "row" = some (.ptr q) := by simp only [lr]; rw [Env.get?_set_ne _ (by decide)]; exact hkr
      have hrk : lr.get? "_k" = some (.u32 (UInt32.ofNat zs.length)) := by simp only [lr]; rw [Env.get?_set_ne _ (by decide)]; exact hkk
      have hrr : lr.get? "_r" = some (encPtr R) := gss hkr0
      have hrp0 : (lr.get? "_p").isSome := get?_set_isSome hkp0
      have hrc0 : (lr.get? "_cur").isSome := get?_set_isSome hkc0
      have hrn0 : (lr.get? "_nxt").isSome := get?_set_isSome hkn0
      -- Finish from `_p = encPtr P` into `_cur` and `runLoopAndInsert`
      have finishP : ∀ (P : Option Path),
          (match P with | some w => if a ≤ hi w then some w else R | none => R) = (mid ++ suf).head? →
          (∀ w, P = some w → w ∈ zs) →
          let lp := lr.set "_p" (encPtr P)
          Ex p (cl p (d + 3 + 1))
            [ .cond (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld)))
                (blk [set (lv "_cur") (rv "_p")])
                (blk [set (lv "_cur") (rv "_r")])
            , loopW "_i" (.var "_k")
                (land (notNull "_cur" cfg.c.elem) (le (rf "_cur" cfg.lofld) (rf "row" cfg.hifld)))
                [ callTo "_nxt" (cfg.c.fn "Next") [rv "_cur"]
                , when (lt (rf "_cur" cfg.lofld) (rf "row" cfg.lofld))
                    [set (fx "row" cfg.lofld) (rf "_cur" cfg.lofld)]
                , when (lt (rf "row" cfg.hifld) (rf "_cur" cfg.hifld))
                    [set (fx "row" cfg.hifld) (rf "_cur" cfg.hifld)]
                , call del [rv "_cur"]
                , set (lv "_cur") (rv "_nxt") ]
            , call (cfg.c.fn "Insert") (cfg.c.args ++ [rv "row"]) ] (m.toStore lp)
            (fun σ' oc => outV oc = none ∧ Post σ'.toMem) := by
        intro P hPeq hPm lp
        have hpp : lp.get? "parent" = some (.ptr o) := by simp only [lp]; rw [Env.get?_set_ne _ (by decide)]; exact hrp
        have hprow : lp.get? "row" = some (.ptr q) := by simp only [lp]; rw [Env.get?_set_ne _ (by decide)]; exact hrrow
        have hpk : lp.get? "_k" = some (.u32 (UInt32.ofNat zs.length)) := by simp only [lp]; rw [Env.get?_set_ne _ (by decide)]; exact hrk
        have hpr : lp.get? "_r" = some (encPtr R) := by simp only [lp]; rw [Env.get?_set_ne _ (by decide)]; exact hrr
        have hppv : lp.get? "_p" = some (encPtr P) := gss hrp0
        have hpc0 : (lp.get? "_cur").isSome := get?_set_isSome hrc0
        have hpn0 : (lp.get? "_nxt").isSome := get?_set_isSome hrn0
        cases P with
        | none =>
          have hnn : evalExpr (m.toStore lp) (notNull "_p" cfg.c.elem) = .ok (.bool false) := ev_ne_null_ptr hppv _
          have hg : evalExpr (m.toStore lp) (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld))) =
              .ok (.bool false) := by simp only [land, evalExpr, hnn, bind, Except.bind]
          refine ex_if hg ?_
          simp only [Bool.false_eq_true, if_false, List.cons_append]
          refine s_var hpc0 (ev_var hpr) ?_
          refine runLoopAndInsert _ (by rw [Env.get?_set_ne _ (by decide)]; exact hpp)
            (by rw [Env.get?_set_ne _ (by decide)]; exact hprow)
            (by rw [Env.get?_set_ne _ (by decide)]; exact hpk)
            (by rw [← hPeq]; exact gss hpc0) (get?_set_isSome hpn0)
        | some w =>
          have hwm := hPm w rfl
          obtain ⟨ww, hrw, hdw⟩ := hasHi_read (hr0.his w hwm)
          have hnn : evalExpr (m.toStore lp) (notNull "_p" cfg.c.elem) = .ok (.bool true) := ev_ne_null_ptr hppv _
          have hle_ev : evalExpr (m.toStore lp) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld)) =
              .ok (.bool (decide (a ≤ hi w))) :=
            ev_bin_ok (by decide) (by decide) (ev_pq hprow hrlo0) (ev_pq hppv hrw) (eval_le_decKey hv.1 hklo0 hdw)
          have hg : evalExpr (m.toStore lp) (land (notNull "_p" cfg.c.elem) (le (rf "row" cfg.lofld) (rf "_p" cfg.hifld))) =
              .ok (.bool (decide (a ≤ hi w))) := by simp only [land, evalExpr, hnn, hle_ev, bind, Except.bind]
          refine ex_if hg ?_
          by_cases haw : a ≤ hi w
          · simp only [haw, decide_true, if_true, List.cons_append]
            refine s_var hpc0 (ev_var hppv) ?_
            refine runLoopAndInsert _ (by rw [Env.get?_set_ne _ (by decide)]; exact hpp)
              (by rw [Env.get?_set_ne _ (by decide)]; exact hprow)
              (by rw [Env.get?_set_ne _ (by decide)]; exact hpk)
              (by have : some w = (mid ++ suf).head? := by simpa [haw] using hPeq
                  rw [← this]; exact gss hpc0) (get?_set_isSome hpn0)
          · simp only [haw, decide_false, Bool.false_eq_true, if_false, List.cons_append]
            refine s_var hpc0 (ev_var hpr) ?_
            refine runLoopAndInsert _ (by rw [Env.get?_set_ne _ (by decide)]; exact hpp)
              (by rw [Env.get?_set_ne _ (by decide)]; exact hprow)
              (by rw [Env.get?_set_ne _ (by decide)]; exact hpk)
              (by have : R = (mid ++ suf).head? := by simpa [haw] using hPeq
                  rw [← this]; exact gss hpc0) (get?_set_isSome hpn0)
      cases R with
      | none =>
        have hnn : evalExpr (m.toStore lr) (notNull "_r" cfg.c.elem) = .ok (.bool false) := ev_ne_null_ptr hrr _
        refine ex_if hnn ?_
        simp only [Bool.false_eq_true, if_false, List.cons_append]
        have hLast := Rbtree.rep_last (t := cfg.toTr) hlkL hown hr0.tree (d + 3)
        refine ex_call_to (d := d + 3) hrp0 (Llist.args_own (fun _ => hrp)) hLast ?_
        exact finishP zs.getLast? (by dsimp only at hstart; cases hp : zs.getLast? <;> simp only [hp] at hstart ⊢ <;> exact hstart) (fun _ hw => List.mem_of_getLast? hw)
      | some u =>
        have hum : u ∈ zs := List.mem_of_find?_eq_some hR
        have hnn : evalExpr (m.toStore lr) (notNull "_r" cfg.c.elem) = .ok (.bool true) := ev_ne_null_ptr hrr _
        refine ex_if hnn ?_
        simp only [if_true, List.cons_append]
        have hPrev := Rbtree.rep_prev (t := cfg.toTr) hlkP hr0.tree hum (d + 3)
        refine ex_call_to (d := d + 3) hrp0 (args1 (ev_var hrr)) hPrev ?_
        refine finishP (prevB none zs u) (by dsimp only at hstart; cases hp : prevB none zs u <;> simp only [hp] at hstart ⊢ <;> exact hstart) (fun w hw => ?_)
        have hmem : ∀ (p0 : Option Path) (xs : List Path), prevB p0 xs u = some w → p0 = some w ∨ w ∈ xs := by
          intro p0 xs
          induction xs generalizing p0 with
          | nil => intro h; cases h
          | cons y ys ih =>
            intro h; simp only [prevB] at h
            by_cases hy : y = u
            · rw [if_pos hy] at h; exact Or.inl h
            · rw [if_neg hy] at h
              rcases ih (some y) h with h1 | h2
              · cases h1; exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ h2)
        exact (hmem none zs hw).resolve_left (by simp))
  exact ⟨m', mIns, hcall, hIins, hloIns, hhiIns, hrFin, hloFin, hhiFin, hwFin⟩

end Amcc.Gen.Rangemap

