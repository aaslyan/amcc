import Amcc.Codegen.PrintParseProof

/-!
# Fast Kernel-Checked `WfFast`, `C17ExtraOk`, and `PrintableOkFast`

This module defines O(N log N) pure-Lean checkers backed by an injective
byte-to-`Nat` BST (`NatMap`) so Lean's kernel `decide` can verify even the
largest AMCC schemas (240–390 functions) in seconds with **zero** `native_decide`
and **only** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without modifying upstream `Amcc/CSubset/Wf.lean` or `Amcc/Codegen/Print.lean`.

Main universal soundness theorems:
- `wf_of_wfFast`: `WfFast p = true → p.wf = true`
- `c17Ok_of_wf_and_extra`: `p.wf = true → C17ExtraOk p = true → C17Ok p = true`
- `printableOk_of_fast`: `p.wf = true → PrintableOkFast p = true → PrintableOk p = true`
- `program2_print_roundtrip_fast` & `program2_print_normU8Band_roundtrip_fast`
-/

namespace Codegen
namespace FastCheck

open CSubset CSubset.Wf Codegen.CCompileProof Codegen.PrintParseProof

/-! ## 1. Injective Byte-to-`Nat` Key & Verified `NatMap` BST -/

/-- Reverse-endian base-256 encoding of a byte list with a leading `1` sentinel.
Strictly injective on all `List UInt8`, and puts trailing characters (which differ
most across prefixed AMCC names like `Group_tr_bucket_*`) in the most significant
positions so unbalanced BSTs stay well-balanced. -/
def bytesToNatRev : List UInt8 → Nat
  | [] => 1
  | b :: bs => b.toNat + 256 * bytesToNatRev bs

theorem bytesToNatRev_pos : ∀ bs : List UInt8, 0 < bytesToNatRev bs
  | [] => by simp [bytesToNatRev]
  | b :: bs => by
    have h := bytesToNatRev_pos bs
    simp only [bytesToNatRev]; omega

theorem bytesToNatRev_ne_one_cons (b : UInt8) (bs : List UInt8) :
    bytesToNatRev (b :: bs) ≠ 1 := by
  have h := bytesToNatRev_pos bs
  simp only [bytesToNatRev]; omega

theorem bytesToNatRev_inj : ∀ {a b : List UInt8}, bytesToNatRev a = bytesToNatRev b → a = b
  | [], [], _ => rfl
  | [], b :: bs, h => absurd h.symm (bytesToNatRev_ne_one_cons b bs)
  | a :: as, [], h => absurd h (bytesToNatRev_ne_one_cons a as)
  | a :: as, b :: bs, h => by
    simp only [bytesToNatRev] at h
    have ha : a.toNat < 256 := a.toBitVec.isLt
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have h1 : a.toNat = b.toNat := by omega
    have h2 : bytesToNatRev as = bytesToNatRev bs := by omega
    have hab : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
    rw [hab, bytesToNatRev_inj h2]

def strKey (s : String) : Nat := bytesToNatRev s.bytes.data.toList

theorem strKey_inj {a b : String} (h : strKey a = strKey b) : a = b := by
  have hlist : a.bytes.data.toList = b.bytes.data.toList := bytesToNatRev_inj h
  cases a with
  | ofByteArray ba va =>
    cases b with
    | ofByteArray bb vb =>
      cases ba with
      | mk da =>
        cases bb with
        | mk db =>
          cases da with
          | mk la =>
            cases db with
            | mk lb =>
              simp only at hlist
              subst hlist
              rfl

theorem strKey_eq_iff {a b : String} : strKey a = strKey b ↔ a = b :=
  ⟨strKey_inj, fun h => h ▸ rfl⟩

/-- Binary search tree keyed by `Nat`, using primitive `Nat.beq` / `Nat.ble`. -/
inductive NatMap (α : Type) where
  | leaf
  | node (k : Nat) (v : α) (l r : NatMap α)

def NatMap.get {α : Type} : NatMap α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, x =>
    if Nat.beq x k then some v
    else if Nat.ble x k then l.get x
    else r.get x

def NatMap.insertNew {α : Type} : NatMap α → Nat → α → Option (NatMap α)
  | .leaf, x, v => some (.node x v .leaf .leaf)
  | .node k w l r, x, v =>
    if Nat.beq x k then none
    else if Nat.ble x k then
      match l.insertNew x v with
      | none => none
      | some l' => some (.node k w l' r)
    else
      match r.insertNew x v with
      | none => none
      | some r' => some (.node k w l r')

def NatMap.insertKeep {α : Type} : NatMap α → Nat → α → NatMap α
  | .leaf, x, v => .node x v .leaf .leaf
  | .node k w l r, x, v =>
    if Nat.beq x k then .node k w l r
    else if Nat.ble x k then .node k w (l.insertKeep x v) r
    else .node k w l (r.insertKeep x v)

def NatMap.AllKeys {α : Type} (P : Nat → Prop) : NatMap α → Prop
  | .leaf => True
  | .node k _ l r => P k ∧ l.AllKeys P ∧ r.AllKeys P

def NatMap.BST {α : Type} : NatMap α → Prop
  | .leaf => True
  | .node k _ l r => l.AllKeys (· < k) ∧ r.AllKeys (k < ·) ∧ l.BST ∧ r.BST

theorem NatMap.allKeys_mono {α : Type} {P Q : Nat → Prop} (h : ∀ k, P k → Q k) :
    ∀ {m : NatMap α}, m.AllKeys P → m.AllKeys Q
  | .leaf, _ => trivial
  | .node _ _ _ _, ⟨hk, hl, hr⟩ => ⟨h _ hk, allKeys_mono h hl, allKeys_mono h hr⟩

theorem NatMap.get_eq_none_of_allKeys {α : Type} {P : Nat → Prop} {x : Nat} (hx : ¬ P x) :
    ∀ {m : NatMap α}, m.AllKeys P → m.get x = none
  | .leaf, _ => rfl
  | .node k _ l r, ⟨hk, hl, hr⟩ => by
    simp only [NatMap.get]
    by_cases heq : Nat.beq x k = true
    · have : x = k := Nat.eq_of_beq_eq_true heq
      subst this; exact absurd hk hx
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : Nat.ble x k = true
      · simp only [hle, ↓reduceIte]; exact get_eq_none_of_allKeys hx hl
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact get_eq_none_of_allKeys hx hr

theorem NatMap.insertNew_allKeys {α : Type} {P : Nat → Prop} {x : Nat} {v : α} (hx : P x) :
    ∀ {m m' : NatMap α}, m.AllKeys P → m.insertNew x v = some m' → m'.AllKeys P
  | .leaf, m', _, h => by
    simp only [NatMap.insertNew, Option.some.injEq] at h; subst h
    exact ⟨hx, trivial, trivial⟩
  | .node k w l r, m', ⟨hk, hl, hr⟩, h => by
    simp only [NatMap.insertNew] at h
    by_cases heq : Nat.beq x k = true
    · simp [heq] at h
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hle : Nat.ble x k = true
      · simp only [hle, ↓reduceIte] at h
        cases hi : l.insertNew x v with
        | none => rw [hi] at h; cases h
        | some l' =>
          rw [hi] at h; cases h
          exact ⟨hk, insertNew_allKeys hx hl hi, hr⟩
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        cases hi : r.insertNew x v with
        | none => rw [hi] at h; cases h
        | some r' =>
          rw [hi] at h; cases h
          exact ⟨hk, hl, insertNew_allKeys hx hr hi⟩

theorem NatMap.insertNew_spec {α : Type} {x : Nat} {v : α} :
    ∀ {m m' : NatMap α}, m.BST → m.insertNew x v = some m' →
    m'.BST ∧ m.get x = none ∧
    ∀ y, m'.get y = if y = x then some v else m.get y
  | .leaf, m', _, h => by
    simp only [NatMap.insertNew, Option.some.injEq] at h; subst h
    refine ⟨⟨trivial, trivial, trivial, trivial⟩, rfl, fun y => ?_⟩
    simp only [NatMap.get]
    by_cases hy : y = x
    · subst hy; simp [Nat.beq_refl]
    · have hne : Nat.beq y x = false := by
        cases hq : Nat.beq y x with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hq) hy
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hy]
      split <;> rfl
  | .node k w l r, m', ⟨hlK, hrK, hlB, hrB⟩, h => by
    simp only [NatMap.insertNew] at h
    by_cases hxk : Nat.beq x k = true
    · simp [hxk] at h
    · have hxk_ne : x ≠ k := fun he => by subst he; simp [Nat.beq_refl] at hxk
      simp only [hxk, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hle : Nat.ble x k = true
      · have hxlt : x < k := by
          have := Nat.le_of_ble_eq_true hle; omega
        simp only [hle, ↓reduceIte] at h
        cases hi : l.insertNew x v with
        | none => rw [hi] at h; cases h
        | some l' =>
          rw [hi] at h; cases h
          obtain ⟨hl'B, hlNone, hlGet⟩ := insertNew_spec hlB hi
          have hl'K : l'.AllKeys (· < k) := insertNew_allKeys (P := (· < k)) hxlt hlK hi
          refine ⟨⟨hl'K, hrK, hl'B, hrB⟩, ?_, fun y => ?_⟩
          · simp only [NatMap.get, hxk, Bool.false_eq_true, ↓reduceIte, hle, hlNone]
          · simp only [NatMap.get]
            by_cases hyk : Nat.beq y k = true
            · have hyk' : y = k := Nat.eq_of_beq_eq_true hyk
              have hyx : y ≠ x := by omega
              simp [hyk, hyx]
            · have hyk_ne : y ≠ k := fun he => by subst he; simp [Nat.beq_refl] at hyk
              simp only [hyk, Bool.false_eq_true, ↓reduceIte]
              by_cases hyle : Nat.ble y k = true
              · simp only [hyle, ↓reduceIte]; exact hlGet y
              · have hygt : k < y := by
                  have : ¬ y ≤ k := fun h => by
                    have := Nat.ble_eq_true_of_le h; exact hyle this
                  omega
                have hyx : y ≠ x := by omega
                simp [hyle, hyx]
      · have hklt : k < x := by
          have : ¬ x ≤ k := fun h => by
            have := Nat.ble_eq_true_of_le h; exact hle this
          omega
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        cases hi : r.insertNew x v with
        | none => rw [hi] at h; cases h
        | some r' =>
          rw [hi] at h; cases h
          obtain ⟨hr'B, hrNone, hrGet⟩ := insertNew_spec hrB hi
          have hr'K : r'.AllKeys (k < ·) := insertNew_allKeys (P := (k < ·)) hklt hrK hi
          refine ⟨⟨hlK, hr'K, hlB, hr'B⟩, ?_, fun y => ?_⟩
          · simp only [NatMap.get, hxk, Bool.false_eq_true, ↓reduceIte, hle, hrNone]
          · simp only [NatMap.get]
            by_cases hyk : Nat.beq y k = true
            · have hyk' : y = k := Nat.eq_of_beq_eq_true hyk
              have hyx : y ≠ x := by omega
              simp [hyk, hyx]
            · simp only [hyk, Bool.false_eq_true, ↓reduceIte]
              by_cases hyle : Nat.ble y k = true
              · have hyle' : y ≤ k := Nat.le_of_ble_eq_true hyle
                have hyx : y ≠ x := by omega
                simp [hyle, hyx]
              · simp only [hyle, Bool.false_eq_true, ↓reduceIte]; exact hrGet y

theorem NatMap.insertKeep_allKeys {α : Type} {P : Nat → Prop} {x : Nat} {v : α} (hx : P x) :
    ∀ {m : NatMap α}, m.AllKeys P → (m.insertKeep x v).AllKeys P
  | .leaf, _ => ⟨hx, trivial, trivial⟩
  | .node k w l r, ⟨hk, hl, hr⟩ => by
    simp only [NatMap.insertKeep]
    by_cases heq : Nat.beq x k = true
    · simp only [heq, ↓reduceIte]; exact ⟨hk, hl, hr⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : Nat.ble x k = true
      · simp only [hle, ↓reduceIte]; exact ⟨hk, insertKeep_allKeys hx hl, hr⟩
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact ⟨hk, hl, insertKeep_allKeys hx hr⟩

theorem NatMap.insertKeep_spec {α : Type} {x : Nat} {v : α} :
    ∀ {m : NatMap α}, m.BST →
    (m.insertKeep x v).BST ∧
    ∀ y, (m.insertKeep x v).get y =
      match m.get y with
      | some w => some w
      | none => if y = x then some v else none
  | .leaf, _ => by
    refine ⟨⟨trivial, trivial, trivial, trivial⟩, fun y => ?_⟩
    simp only [NatMap.insertKeep, NatMap.get]
    by_cases hy : y = x
    · subst hy; simp [Nat.beq_refl]
    · have hne : Nat.beq y x = false := by
        cases hq : Nat.beq y x with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hq) hy
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hy]
      split <;> rfl
  | .node k w l r, ⟨hlK, hrK, hlB, hrB⟩ => by
    simp only [NatMap.insertKeep]
    by_cases hxk : Nat.beq x k = true
    · have hxk' : x = k := Nat.eq_of_beq_eq_true hxk
      simp only [hxk, ↓reduceIte]
      refine ⟨⟨hlK, hrK, hlB, hrB⟩, fun y => ?_⟩
      simp only [NatMap.get]
      by_cases hyk : Nat.beq y k = true
      · simp [hyk]
      · have hyx : y ≠ x := fun he => by
          subst he; rw [hxk'] at hyk; simp [Nat.beq_refl] at hyk
        simp only [hyk, Bool.false_eq_true, ↓reduceIte]
        by_cases hyle : Nat.ble y k = true
        · simp only [hyle, ↓reduceIte]; cases l.get y <;> simp [hyx]
        · simp only [hyle, Bool.false_eq_true, ↓reduceIte]; cases r.get y <;> simp [hyx]
    · have hxk_ne : x ≠ k := fun he => by subst he; simp [Nat.beq_refl] at hxk
      simp only [hxk, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : Nat.ble x k = true
      · have hxlt : x < k := by have := Nat.le_of_ble_eq_true hle; omega
        simp only [hle, ↓reduceIte]
        obtain ⟨hl'B, hlGet⟩ := insertKeep_spec (x := x) (v := v) hlB
        refine ⟨⟨insertKeep_allKeys (P := (· < k)) hxlt hlK, hrK, hl'B, hrB⟩, fun y => ?_⟩
        simp only [NatMap.get]
        by_cases hyk : Nat.beq y k = true
        · simp [hyk]
        · simp only [hyk, Bool.false_eq_true, ↓reduceIte]
          by_cases hyle : Nat.ble y k = true
          · simp only [hyle, ↓reduceIte]; exact hlGet y
          · have hygt : k < y := by
              have : ¬ y ≤ k := fun h => hyle (Nat.ble_eq_true_of_le h)
              omega
            have hyx : y ≠ x := by omega
            simp only [hyle, Bool.false_eq_true, ↓reduceIte]
            cases r.get y <;> simp [hyx]
      · have hklt : k < x := by
          have : ¬ x ≤ k := fun h => hle (Nat.ble_eq_true_of_le h)
          omega
        simp only [hle, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hr'B, hrGet⟩ := insertKeep_spec (x := x) (v := v) hrB
        refine ⟨⟨hlK, insertKeep_allKeys (P := (k < ·)) hklt hrK, hlB, hr'B⟩, fun y => ?_⟩
        simp only [NatMap.get]
        by_cases hyk : Nat.beq y k = true
        · simp [hyk]
        · simp only [hyk, Bool.false_eq_true, ↓reduceIte]
          by_cases hyle : Nat.ble y k = true
          · have hyle' : y ≤ k := Nat.le_of_ble_eq_true hyle
            have hyx : y ≠ x := by omega
            simp only [hyle, ↓reduceIte]
            cases l.get y <;> simp [hyx]
          · simp only [hyle, Bool.false_eq_true, ↓reduceIte]; exact hrGet y

/-! ## 2. Fast O(N log N) Well-Formedness Checker (`WfFast`) & Soundness -/

structure FastCtx where
  structs : NatMap (NatMap Ty)
  globals : NatMap Ty
  ro      : NatMap Ty
  funs    : NatMap (List ValTy × Option ValTy)
  hosts   : NatMap (List ValTy × Option ValTy)
  locals  : NatMap ValTy

def FastCtx.field? (c : FastCtx) (sn f : Ident) : Option Ty :=
  match c.structs.get (strKey sn) with
  | none => none
  | some fm => fm.get (strKey f)

def FastCtx.global? (c : FastCtx) (g : Ident) : Option Ty :=
  match c.globals.get (strKey g) with
  | some t => some t
  | none => c.ro.get (strKey g)

def FastCtx.indexOk (c : FastCtx) : Index → Bool
  | .lit _ => true
  | .var x => c.locals.get (strKey x) == some (.scalar .u32)

def FastCtx.inferLVal (c : FastCtx) : LVal → Option Ty
  | .var x => (c.locals.get (strKey x)).map ValTy.toTy
  | .glob g => c.global? g
  | .deref p =>
    match c.locals.get (strKey p) with
    | some (.ptr t) => some t
    | some (.cptr t) => some t
    | _ => none
  | .fld l f =>
    match c.inferLVal l with
    | some (.strct n) => c.field? n f
    | _ => none
  | .idx l i =>
    if c.indexOk i then
      match c.inferLVal l with
      | some (.arr t _) => some t
      | _ => none
    else none

def FastCtx.rootIsRo (c : FastCtx) : LVal → Bool
  | .var _ => false
  | .glob g =>
    match c.globals.get (strKey g) with
    | some _ => false
    | none => (c.ro.get (strKey g)).isSome
  | .deref p =>
    match c.locals.get (strKey p) with
    | some (.cptr _) => true
    | _ => false
  | .fld l _ => c.rootIsRo l
  | .idx l _ => c.rootIsRo l

def FastCtx.exprIsRoPtr (c : FastCtx) : Expr → Bool
  | .rd (.var x) =>
    match c.locals.get (strKey x) with
    | some (.cptr _) => true
    | _ => false
  | .addr l => c.rootIsRo l
  | .cond _ a b => c.exprIsRoPtr a || c.exprIsRoPtr b
  | _ => false

def FastCtx.lvalIsCptr (c : FastCtx) : LVal → Bool
  | .var x =>
    match c.locals.get (strKey x) with
    | some (.cptr _) => true
    | _ => false
  | _ => false

def FastCtx.inferExpr (c : FastCtx) : Expr → Option Ty
  | .lit l => some (litTy l)
  | .null t => some (.ptr t)
  | .rd l =>
    match c.inferLVal l with
    | some t => if isValTy t then some t else none
    | none => none
  | .un o e => match c.inferExpr e with | none => none | some t => unTy o t
  | .bin o e₁ e₂ =>
    match c.inferExpr e₁, c.inferExpr e₂ with
    | some t₁, some t₂ => binTy o t₁ t₂
    | _, _ => none
  | .cast t e =>
    match c.inferExpr e with
    | some s => if isWord s || s == Ty.scalar .bool then some (.scalar t) else none
    | none => none
  | .addr l =>
    if rootIsLocal l then none
    else match c.inferLVal l with | some t => some (.ptr t) | none => none
  | .cond e a b =>
    match c.inferExpr e, c.inferExpr a, c.inferExpr b with
    | some tc, some ta, some tb =>
      if tc == Ty.scalar .bool && ta == tb && isValTy ta then some ta else none
    | _, _, _ => none
  | .spanOf l o n =>
    if rootIsLocal l then none
    else match c.inferLVal l, c.inferExpr o, c.inferExpr n with
    | some (.arr (.scalar .u8) _), some to, some tn =>
      if to == Ty.scalar .u32 && tn == Ty.scalar .u32 then some .span else none
    | _, _, _ => none
  | .spanLen e =>
    if c.inferExpr e == some Ty.span then some (.scalar .u32) else none
  | .spanAt e i =>
    if c.inferExpr e == some Ty.span && c.inferExpr i == some (Ty.scalar .u32)
    then some (.scalar .u8) else none
  | .spanSub e o n =>
    if c.inferExpr e == some Ty.span && c.inferExpr o == some (Ty.scalar .u32) &&
       c.inferExpr n == some (Ty.scalar .u32)
    then some .span else none

def addrOkFast : Expr → Bool
  | .lit _ | .null _ | .rd _ => true
  | .un _ e | .cast _ e | .spanLen e => addrOkFast e
  | .bin _ a b | .spanAt a b => addrOkFast a && addrOkFast b
  | .cond c a b | .spanSub c a b => addrOkFast c && addrOkFast a && addrOkFast b
  | .addr l => !rootIsLocal l
  | .spanOf l o n => !rootIsLocal l && addrOkFast o && addrOkFast n

def tyAllStructsIn (sm : NatMap (NatMap Ty)) : Ty → Bool
  | .scalar _ | .span => true
  | .strct n => (sm.get (strKey n)).isSome
  | .arr t _ | .ptr t => tyAllStructsIn sm t

def tyLayoutIn (em : NatMap Unit) : Ty → Bool
  | .scalar _ | .ptr _ | .span => true
  | .strct n => (em.get (strKey n)).isSome
  | .arr t _ => tyLayoutIn em t

def checkArgsFast (c : FastCtx) : List Expr → List ValTy → Bool
  | [], [] => true
  | e :: es, pt :: pts =>
    addrOkFast e &&
    c.inferExpr e == some pt.toTy &&
    (!c.exprIsRoPtr e || pt.isCptr) &&
    checkArgsFast c es pts
  | _, _ => false

def stmtAssignsKey (k : Nat) : Stmt → Bool
  | .skip | .ret _ | .trap _ | .free _ _ => false
  | .assign (.var x) _ => Nat.beq (strKey x) k
  | .assign _ _ => false
  | .seq a b | .cond _ a b => stmtAssignsKey k a || stmtAssignsKey k b
  | .forN x _ b | .forW x _ _ b => Nat.beq (strKey x) k || stmtAssignsKey k b
  | .call (some x) _ _ | .host (some x) _ _ | .alloc x _ _ => Nat.beq (strKey x) k
  | .call none _ _ | .host none _ _ => false

def FastCtx.checkStmt (c : FastCtx) (ret : Option ValTy) : Stmt → Bool
  | .skip => true
  | .assign l e =>
    addrOkFast e &&
    match c.inferLVal l, c.inferExpr e with
    | some tl, some te =>
      !c.rootIsRo l && isValTy tl && tl == te && (!c.exprIsRoPtr e || c.lvalIsCptr l)
    | _, _ => false
  | .seq a b => c.checkStmt ret a && c.checkStmt ret b
  | .cond e a b =>
    addrOkFast e && c.inferExpr e == some (Ty.scalar .bool) &&
    c.checkStmt ret a && c.checkStmt ret b
  | .forN x b body =>
    c.locals.get (strKey x) == some (.scalar .u32) &&
    c.indexOk b &&
    (match b with | .lit n => Nat.ble (n + 1) u32Bound | .var _ => true) &&
    !stmtAssignsKey (strKey x) body &&
    c.checkStmt ret body
  | .forW x b g body =>
    c.locals.get (strKey x) == some (.scalar .u32) &&
    c.indexOk b &&
    (match b with
     | .lit n => Nat.ble (n + 1) u32Bound
     | .var n => !stmtAssignsKey (strKey n) body) &&
    !stmtAssignsKey (strKey x) body &&
    addrOkFast g && c.inferExpr g == some (Ty.scalar .bool) &&
    c.checkStmt ret body
  | .ret none => ret.isNone
  | .ret (some e) =>
    addrOkFast e &&
    match ret, c.inferExpr e with
    | some rt, some te => rt.toTy == te && (!c.exprIsRoPtr e || rt.isCptr)
    | _, _ => false
  | .trap k => Nat.ble (k + 1) (2 ^ 31)
  | .call dst f args =>
    match c.funs.get (strKey f) with
    | none => false
    | some (ptys, fret) =>
      checkArgsFast c args ptys &&
      match dst, fret with
      | none, _ => true
      | some x, some rt =>
        match c.locals.get (strKey x) with
        | some lt => lt.canAccept rt
        | none => false
      | some _, none => false
  | .alloc x t n =>
    c.locals.get (strKey x) == some (.ptr t) &&
    Ty.sizesOk t &&
    tyAllStructsIn c.structs t &&
    match t, n with
    | .arr _ _, some i => c.indexOk i
    | .arr _ _, none => false
    | _, some _ => false
    | _, none => true
  | .free x t => c.locals.get (strKey x) == some (.ptr t)
  | .host dst f args =>
    match c.hosts.get (strKey f) with
    | none => false
    | some (ptys, hret) =>
      checkArgsFast c args ptys &&
      match dst, hret with
      | none, _ => true
      | some x, some rt =>
        match c.locals.get (strKey x) with
        | some lt => lt.canAccept rt
        | none => false
      | some _, none => false

def buildFieldMap : List (Ident × Ty) → NatMap Ty → Option (NatMap Ty)
  | [], m => some m
  | (fn, ft) :: rest, m =>
    match m.insertNew (strKey fn) ft with
    | none => none
    | some m' => buildFieldMap rest m'

def buildStructMap : List StructDef → NatMap (NatMap Ty) → Option (NatMap (NatMap Ty))
  | [], m => some m
  | sd :: rest, m =>
    match buildFieldMap sd.fields .leaf with
    | none => none
    | some fm =>
      match m.insertNew (strKey sd.name) fm with
      | none => none
      | some m' => buildStructMap rest m'

def checkStructsBodies (sm : NatMap (NatMap Ty)) : List StructDef → NatMap Unit → Bool
  | [], _ => true
  | sd :: rest, earlier =>
    sd.fields.all (fun fv => Ty.sizesOk fv.2 && tyAllStructsIn sm fv.2 && tyLayoutIn earlier fv.2) &&
    checkStructsBodies sm rest (earlier.insertKeep (strKey sd.name) ())

def buildGlobMap (sm : NatMap (NatMap Ty)) :
    List GlobalDef → NatMap Ty → Option (NatMap Ty)
  | [], m => some m
  | g :: rest, m =>
    if Ty.sizesOk g.ty && tyAllStructsIn sm g.ty then
      match m.insertNew (strKey g.name) g.ty with
      | none => none
      | some m' => buildGlobMap sm rest m'
    else none

def buildRoMap (sm : NatMap (NatMap Ty)) (gm : NatMap Ty) :
    List GlobalDef → NatMap Ty → Option (NatMap Ty)
  | [], m => some m
  | g :: rest, m =>
    if (gm.get (strKey g.name)).isNone && Ty.sizesOk g.ty && tyAllStructsIn sm g.ty then
      match m.insertNew (strKey g.name) g.ty with
      | none => none
      | some m' => buildRoMap sm gm rest m'
    else none

def buildHostMap : List HostDecl → NatMap (List ValTy × Option ValTy) → NatMap (List ValTy × Option ValTy)
  | [], m => m
  | h :: rest, m => buildHostMap rest (m.insertKeep (strKey h.name) (h.params, h.ret))

def buildParamMap : List (Ident × ValTy) → NatMap ValTy → Option (NatMap ValTy)
  | [], m => some m
  | (n, t) :: rest, m =>
    match m.insertNew (strKey n) t with
    | none => none
    | some m' => buildParamMap rest m'

def checkLocalsFast (base : FastCtx) : List LocalDef → NatMap ValTy → Option (NatMap ValTy)
  | [], lm => some lm
  | ld :: rest, lm =>
    let ctx := { base with locals := lm }
    if addrOkFast ld.init then
      match ctx.inferExpr ld.init with
      | some t =>
        if ld.ty.toTy == t && (!ctx.exprIsRoPtr ld.init || ld.ty.isCptr) then
          match lm.insertNew (strKey ld.name) ld.ty with
          | none => none
          | some lm' => checkLocalsFast base rest lm'
        else none
      | none => none
    else none

def checkFunsFast (sm : NatMap (NatMap Ty)) (gm rm : NatMap Ty)
    (hm : NatMap (List ValTy × Option ValTy)) :
    List FunDef → NatMap (List ValTy × Option ValTy) → Bool
  | [], _ => true
  | fd :: rest, fm =>
    match fm.insertNew (strKey fd.name) (fd.params.map Prod.snd, fd.ret) with
    | none => false
    | some fm' =>
      let base : FastCtx := { structs := sm, globals := gm, ro := rm, funs := fm, hosts := hm, locals := .leaf }
      match buildParamMap fd.params .leaf with
      | none => false
      | some pm =>
        match checkLocalsFast base fd.locals pm with
        | none => false
        | some lm =>
          let full := { base with locals := lm }
          full.checkStmt fd.ret fd.body &&
          (match fd.ret with | none => true | some _ => Stmt.alwaysReturns fd.body) &&
          checkFunsFast sm gm rm hm rest fm'

/-- Fast O(N log N) well-formedness checker. -/
def WfFast (p : Program) : Bool :=
  match buildStructMap p.structs .leaf with
  | none => false
  | some sm =>
    checkStructsBodies sm p.structs .leaf &&
    match buildGlobMap sm p.globals .leaf with
    | none => false
    | some gm =>
      match buildRoMap sm gm p.ro .leaf with
      | none => false
      | some rm =>
        checkFunsFast sm gm rm (buildHostMap p.hosts .leaf) p.funs .leaf

/-! ### Soundness of `WfFast` -/

structure FastCtx.Matches (fc : FastCtx) (c : Wf.Ctx) : Prop where
  h_struct : ∀ sn, (fc.structs.get (strKey sn)).isSome = (c.structs.map StructDef.name).contains sn
  h_field  : ∀ sn f, fc.field? sn f = c.field? sn f
  h_glob   : ∀ g, fc.globals.get (strKey g) = (c.globals.find? (fun d => d.name == g)).map GlobalDef.ty
  h_ro     : ∀ g, fc.ro.get (strKey g) = (c.ro.find? (fun d => d.name == g)).map GlobalDef.ty
  h_fun    : ∀ f, fc.funs.get (strKey f) = (c.fun? f).map (fun fd => (fd.params.map Prod.snd, fd.ret))
  h_host   : ∀ f, fc.hosts.get (strKey f) = (c.host? f).map (fun hd => (hd.params, hd.ret))
  h_local  : ∀ x, fc.locals.get (strKey x) = c.local? x

theorem FastCtx.Matches.global?_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) (g : Ident) :
    fc.global? g = (c.global? g).map GlobalDef.ty := by
  simp only [FastCtx.global?, Wf.Ctx.global?, hm.h_glob, hm.h_ro]
  cases c.globals.find? (fun d => d.name == g) <;> rfl

theorem FastCtx.Matches.indexOk_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ i, fc.indexOk i = Wf.indexOk c i
  | .lit _ => rfl
  | .var x => by simp [FastCtx.indexOk, Wf.indexOk, hm.h_local]

theorem FastCtx.Matches.inferLVal_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ l, fc.inferLVal l = Wf.inferLVal c l
  | .var x => by simp [FastCtx.inferLVal, Wf.inferLVal, hm.h_local]
  | .glob g => by simp [FastCtx.inferLVal, Wf.inferLVal, hm.global?_eq]
  | .deref p => by
    simp only [FastCtx.inferLVal, Wf.inferLVal, hm.h_local]
    cases c.local? p with
    | none => rfl
    | some vt => cases vt <;> rfl
  | .fld l f => by
    simp only [FastCtx.inferLVal, Wf.inferLVal, hm.inferLVal_eq l, hm.h_field]
    cases Wf.inferLVal c l with
    | none => rfl
    | some t => cases t <;> rfl
  | .idx l i => by
    simp only [FastCtx.inferLVal, Wf.inferLVal, hm.indexOk_eq i, hm.inferLVal_eq l]
    cases Wf.indexOk c i with
    | false => rfl
    | true =>
      cases Wf.inferLVal c l with
      | none => rfl
      | some t => cases t <;> rfl

theorem FastCtx.Matches.rootIsRo_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ l, fc.rootIsRo l = Wf.rootIsRo c l
  | .var _ => rfl
  | .glob g => by
    simp only [FastCtx.rootIsRo, Wf.rootIsRo, hm.h_glob, hm.h_ro]
    cases c.globals.find? (fun d => d.name == g) <;>
      cases c.ro.find? (fun d => d.name == g) <;> rfl
  | .deref p => by
    simp only [FastCtx.rootIsRo, Wf.rootIsRo, hm.h_local, Wf.Ctx.local?]
    cases (c.locals.find? (fun lv => lv.1 == p)).map Prod.snd with
    | none => rfl
    | some vt => cases vt <;> rfl
  | .fld l _ => hm.rootIsRo_eq l
  | .idx l _ => hm.rootIsRo_eq l

theorem FastCtx.Matches.exprIsRoPtr_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ e, fc.exprIsRoPtr e = Wf.exprIsRoPtr c e
  | .rd (.var x) => by
    simp only [FastCtx.exprIsRoPtr, Wf.exprIsRoPtr, hm.h_local, Wf.Ctx.local?]
    cases (c.locals.find? (fun lv => lv.1 == x)).map Prod.snd with
    | none => rfl
    | some vt => cases vt <;> rfl
  | .rd (.glob _) | .rd (.deref _) | .rd (.fld _ _) | .rd (.idx _ _) => rfl
  | .addr l => hm.rootIsRo_eq l
  | .cond _ a b => by simp only [FastCtx.exprIsRoPtr, Wf.exprIsRoPtr, hm.exprIsRoPtr_eq a, hm.exprIsRoPtr_eq b]
  | .lit _ | .null _ | .un _ _ | .bin _ _ _ | .cast _ _ | .spanOf _ _ _ | .spanLen _ | .spanAt _ _ | .spanSub _ _ _ => rfl

theorem FastCtx.Matches.lvalIsCptr_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ l, fc.lvalIsCptr l = Wf.lvalIsCptr c l
  | .var x => by
    simp only [FastCtx.lvalIsCptr, Wf.lvalIsCptr, hm.h_local, Wf.Ctx.local?]
    cases (c.locals.find? (fun lv => lv.1 == x)).map Prod.snd with
    | none => rfl
    | some vt => cases vt <;> rfl
  | .glob _ | .deref _ | .fld _ _ | .idx _ _ => rfl

theorem FastCtx.Matches.inferExpr_eq {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) :
    ∀ e, fc.inferExpr e = Wf.inferExpr c e
  | .lit _ => rfl
  | .null _ => rfl
  | .rd l => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferLVal_eq l]
    cases Wf.inferLVal c l <;> rfl
  | .un o e => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, bind, Option.bind]
    cases Wf.inferExpr c e <;> rfl
  | .bin o a b => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq a, hm.inferExpr_eq b, bind, Option.bind]
    cases Wf.inferExpr c a <;> cases Wf.inferExpr c b <;> rfl
  | .cast t e => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, bind, Option.bind]
    cases Wf.inferExpr c e <;> rfl
  | .addr l => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferLVal_eq l, bind, Option.bind]
    cases Wf.inferLVal c l <;> cases rootIsLocal l <;> rfl
  | .cond e a b => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, hm.inferExpr_eq a, hm.inferExpr_eq b, bind, Option.bind]
    cases Wf.inferExpr c e <;> cases Wf.inferExpr c a <;> cases Wf.inferExpr c b <;> rfl
  | .spanOf l o n => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferLVal_eq l, hm.inferExpr_eq o, hm.inferExpr_eq n, bind, Option.bind]
    cases Wf.inferLVal c l with
    | none => cases rootIsLocal l <;> rfl
    | some t =>
      cases Wf.inferExpr c o with
      | none => cases rootIsLocal l <;> cases t <;> simp
      | some to =>
        cases Wf.inferExpr c n with
        | none => cases rootIsLocal l <;> cases t <;> simp
        | some tn =>
          cases t with
          | arr et k =>
            cases et with
            | scalar st => cases st <;> cases rootIsLocal l <;> rfl
            | _ => cases rootIsLocal l <;> rfl
          | _ => cases rootIsLocal l <;> rfl
  | .spanLen e => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, bind, Option.bind]
    cases Wf.inferExpr c e <;> simp
  | .spanAt e i => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, hm.inferExpr_eq i, bind, Option.bind]
    cases Wf.inferExpr c e <;> cases Wf.inferExpr c i <;> simp
  | .spanSub e o n => by
    simp only [FastCtx.inferExpr, Wf.inferExpr, hm.inferExpr_eq e, hm.inferExpr_eq o, hm.inferExpr_eq n, bind, Option.bind]
    cases Wf.inferExpr c e <;> cases Wf.inferExpr c o <;> cases Wf.inferExpr c n <;> simp

theorem addrOkFast_sound : ∀ (e : Expr), addrOkFast e = true → Wf.addrChecks e = [] := by
  intro e
  induction e with
  | lit _ | null _ | rd _ => intro _; rfl
  | un _ e ih | cast _ e ih | spanLen e ih => exact ih
  | bin _ a b iha ihb | spanAt a b iha ihb =>
    intro h
    simp only [addrOkFast, Bool.and_eq_true] at h
    simp [Wf.addrChecks, iha h.1, ihb h.2]
  | cond c a b ihc iha ihb | spanSub c a b ihc iha ihb =>
    intro h
    simp only [addrOkFast, Bool.and_eq_true] at h
    simp [Wf.addrChecks, ihc h.1.1, iha h.1.2, ihb h.2]
  | addr l =>
    intro h
    simp only [addrOkFast, Bool.not_eq_true'] at h
    simp [Wf.addrChecks, h]
  | spanOf l o n iho ihn =>
    intro h
    simp only [addrOkFast, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [Wf.addrChecks, h.1.1, iho h.1.2, ihn h.2]

theorem stmtAssignsKey_eq (x : Ident) : ∀ s : Stmt,
    stmtAssignsKey (strKey x) s = (Wf.Stmt.assigns s).contains x
  | .skip | .ret _ | .trap _ | .free _ _ => rfl
  | .assign (.var y) _ => by
    simp only [stmtAssignsKey, Wf.Stmt.assigns, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases h : y = x
    · subst h; simp [Nat.beq_refl]
    · have hk : strKey y ≠ strKey x := fun e => h (strKey_inj e)
      have hnb : Nat.beq (strKey y) (strKey x) = false := by
        cases hq : Nat.beq (strKey y) (strKey x) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hq) hk
      have hxb : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [hnb, hxb]
  | .assign (.glob _) _ | .assign (.deref _) _ | .assign (.fld _ _) _ | .assign (.idx _ _) _ => rfl
  | .seq a b => by
    simp [stmtAssignsKey, Wf.Stmt.assigns, List.contains_append,
      stmtAssignsKey_eq x a, stmtAssignsKey_eq x b]
  | .cond _ a b => by
    simp [stmtAssignsKey, Wf.Stmt.assigns, List.contains_append,
      stmtAssignsKey_eq x a, stmtAssignsKey_eq x b]
  | .forN y _ b | .forW y _ _ b => by
    simp only [stmtAssignsKey, Wf.Stmt.assigns, List.contains_cons, stmtAssignsKey_eq x b]
    by_cases h : y = x
    · subst h; simp [Nat.beq_refl]
    · have hk : strKey y ≠ strKey x := fun e => h (strKey_inj e)
      have hnb : Nat.beq (strKey y) (strKey x) = false := by
        cases hq : Nat.beq (strKey y) (strKey x) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hq) hk
      have hxb : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [hnb, hxb]
  | .call (some y) _ _ | .host (some y) _ _ | .alloc y _ _ => by
    simp only [stmtAssignsKey, Wf.Stmt.assigns, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases h : y = x
    · subst h; simp [Nat.beq_refl]
    · have hk : strKey y ≠ strKey x := fun e => h (strKey_inj e)
      have hnb : Nat.beq (strKey y) (strKey x) = false := by
        cases hq : Nat.beq (strKey y) (strKey x) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hq) hk
      have hxb : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [hnb, hxb]
  | .call none _ _ | .host none _ _ => rfl

theorem tyAllStructsIn_sound {sm : NatMap (NatMap Ty)} {names : List Ident} {errMsg : Ident → String}
    (hs : ∀ sn, (sm.get (strKey sn)).isSome = names.contains sn) :
    ∀ {t : Ty}, tyAllStructsIn sm t = true →
    (Ty.allStructs t).flatMap (fun n => if names.contains n then [] else [errMsg n]) = [] := by
  intro t
  induction t with
  | scalar _ | span => intro _; rfl
  | strct n =>
    intro h
    simp only [tyAllStructsIn, hs] at h
    simp only [Ty.allStructs, List.flatMap_cons, List.flatMap_nil, h, ↓reduceIte, List.append_nil]
  | arr t _ ih | ptr t ih => exact ih

theorem tyLayoutIn_sound {em : NatMap Unit} {names : List Ident} {errMsg : Ident → String}
    (hs : ∀ sn, (em.get (strKey sn)).isSome = names.contains sn) :
    ∀ {t : Ty}, tyLayoutIn em t = true →
    (Ty.layoutDeps t).flatMap (fun n => if names.contains n then [] else [errMsg n]) = [] := by
  intro t
  induction t with
  | scalar _ | ptr _ | span => intro _; rfl
  | strct n =>
    intro h
    simp only [tyLayoutIn, hs] at h
    simp only [Ty.layoutDeps, List.flatMap_cons, List.flatMap_nil, h, ↓reduceIte, List.append_nil]
  | arr t _ ih => exact ih

theorem checkArgsFast_fun_sound {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) {f : Ident} :
    ∀ {args : List Expr} {ps : List (Ident × ValTy)},
    checkArgsFast fc args (ps.map Prod.snd) = true →
    args.flatMap Wf.addrChecks = [] ∧
    args.length = ps.length ∧
    (List.zip args ps).flatMap (fun ap =>
      if Wf.inferExpr c ap.1 == some ap.2.2.toTy && (!Wf.exprIsRoPtr c ap.1 || ap.2.2.isCptr) then []
      else [s!"call to {f}: argument type mismatch"]) = []
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp [checkArgsFast] at h
  | _ :: _, [], h => by simp [checkArgsFast] at h
  | e :: es, p :: ps, h => by
    simp only [List.map_cons, checkArgsFast, Bool.and_eq_true] at h
    obtain ⟨⟨⟨haddr, hty⟩, hro⟩, hrest⟩ := h
    obtain ⟨h1, h2, h3⟩ := checkArgsFast_fun_sound hm (f := f) hrest
    refine ⟨by simp [addrOkFast_sound e haddr, h1], by simp [h2], ?_⟩
    rw [hm.inferExpr_eq] at hty
    rw [hm.exprIsRoPtr_eq] at hro
    simp only [List.zip_cons_cons, List.flatMap_cons, hty, hro, Bool.and_self, ↓reduceIte, List.nil_append, h3]

theorem checkArgsFast_host_sound {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) {f : Ident} :
    ∀ {args : List Expr} {pts : List ValTy},
    checkArgsFast fc args pts = true →
    args.flatMap Wf.addrChecks = [] ∧
    args.length = pts.length ∧
    (List.zip args pts).flatMap (fun ap =>
      if Wf.inferExpr c ap.1 == some ap.2.toTy && (!Wf.exprIsRoPtr c ap.1 || ap.2.isCptr) then []
      else [s!"host call to {f}: argument type mismatch"]) = []
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp [checkArgsFast] at h
  | _ :: _, [], h => by simp [checkArgsFast] at h
  | e :: es, pt :: pts, h => by
    simp only [checkArgsFast, Bool.and_eq_true] at h
    obtain ⟨⟨⟨haddr, hty⟩, hro⟩, hrest⟩ := h
    obtain ⟨h1, h2, h3⟩ := checkArgsFast_host_sound hm (f := f) hrest
    refine ⟨by simp [addrOkFast_sound e haddr, h1], by simp [h2], ?_⟩
    rw [hm.inferExpr_eq] at hty
    rw [hm.exprIsRoPtr_eq] at hro
    simp only [List.zip_cons_cons, List.flatMap_cons, hty, hro, Bool.and_self, ↓reduceIte, List.nil_append, h3]

theorem FastCtx.Matches.checkStmt_sound {fc : FastCtx} {c : Wf.Ctx} (hm : fc.Matches c) {ret : Option ValTy} :
    ∀ {s : Stmt}, fc.checkStmt ret s = true → Wf.checkStmt c ret s = []
  | .skip, _ => rfl
  | .assign l e, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true] at h
    obtain ⟨haddr, hbody⟩ := h
    rw [hm.inferLVal_eq, hm.inferExpr_eq] at hbody
    simp only [Wf.checkStmt, addrOkFast_sound e haddr, List.nil_append]
    cases hl : Wf.inferLVal c l with
    | none => simp [hl] at hbody
    | some tl =>
      cases he : Wf.inferExpr c e with
      | none => simp [hl, he] at hbody
      | some te =>
        simp only [hl, he, Bool.and_eq_true, Bool.not_eq_true', hm.rootIsRo_eq, hm.exprIsRoPtr_eq, hm.lvalIsCptr_eq] at hbody
        obtain ⟨⟨⟨hro, hval⟩, heq⟩, hcp⟩ := hbody
        simp only [hro, Bool.false_eq_true, ↓reduceIte, hval, Bool.not_true, heq, hcp, Bool.and_self]
  | .seq a b, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true] at h
    simp [Wf.checkStmt, hm.checkStmt_sound h.1, hm.checkStmt_sound h.2]
  | .cond e a b, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨haddr, he⟩, ha⟩, hb⟩ := h
    rw [hm.inferExpr_eq] at he
    simp [Wf.checkStmt, addrOkFast_sound e haddr, he, hm.checkStmt_sound ha, hm.checkStmt_sound hb]
  | .forN x b body, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hx, hidx⟩, hbnd⟩, hass⟩, hbody⟩ := h
    rw [hm.h_local] at hx
    rw [hm.indexOk_eq] at hidx
    rw [stmtAssignsKey_eq] at hass
    simp only [Wf.checkStmt, hx, ↓reduceIte, hidx, hass, Bool.false_eq_true, hm.checkStmt_sound hbody, List.nil_append, List.append_nil]
    cases b with
    | lit n =>
      have hlt : n < u32Bound := by have := Nat.le_of_ble_eq_true hbnd; omega
      simp [hlt]
    | var _ => rfl
  | .forW x b g body, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hx, hidx⟩, hbnd⟩, hass⟩, haddr⟩, hg⟩, hbody⟩ := h
    rw [hm.h_local] at hx
    rw [hm.indexOk_eq] at hidx
    rw [stmtAssignsKey_eq] at hass
    rw [hm.inferExpr_eq] at hg
    simp only [Wf.checkStmt, hx, ↓reduceIte, hidx, hass, Bool.false_eq_true,
      addrOkFast_sound g haddr, hg, hm.checkStmt_sound hbody, List.nil_append, List.append_nil]
    cases b with
    | lit n =>
      have hlt : n < u32Bound := by have := Nat.le_of_ble_eq_true hbnd; omega
      simp [hlt]
    | var n =>
      simp only [Bool.not_eq_true', stmtAssignsKey_eq] at hbnd
      simp only [hbnd, Bool.false_eq_true, ↓reduceIte]
  | .ret none, h => by
    simp only [FastCtx.checkStmt] at h
    simp [Wf.checkStmt, h]
  | .ret (some e), h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true] at h
    obtain ⟨haddr, hbody⟩ := h
    rw [hm.inferExpr_eq] at hbody
    simp only [Wf.checkStmt, addrOkFast_sound e haddr, List.nil_append]
    cases ret with
    | none => simp at hbody
    | some rt =>
      cases he : Wf.inferExpr c e with
      | none => simp [he] at hbody
      | some te =>
        simp only [he, Bool.and_eq_true, hm.exprIsRoPtr_eq] at hbody
        simp only [hbody.1, hbody.2, Bool.and_self, ↓reduceIte]
  | .trap k, h => by
    have hlt : k < 2 ^ 31 := by have := Nat.le_of_ble_eq_true h; omega
    simp [Wf.checkStmt, hlt]
  | .call dst f args, h => by
    simp only [FastCtx.checkStmt, hm.h_fun] at h
    simp only [Wf.checkStmt]
    cases hfd : c.fun? f with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Bool.and_eq_true] at h
      obtain ⟨hargs, hdst⟩ := h
      obtain ⟨ha1, ha2, ha3⟩ := checkArgsFast_fun_sound hm (f := f) hargs
      have hne : (args.length != fd.params.length) = false := by simp [ha2]
      have hdstNil :
          (match dst, fd.ret with
           | none, _ => []
           | some x, some rt =>
             match c.local? x with
             | some lt => if lt.canAccept rt then [] else [s!"call to {f}: destination {x} has the wrong type"]
             | none => [s!"call to {f}: destination {x} has the wrong type"]
           | some _, none => [s!"call to {f}: void function used as a value"]) = [] := by
        cases dst with
        | none => rfl
        | some x =>
          cases hrt : fd.ret with
          | none => simp [hrt] at hdst
          | some rt =>
            simp only [hrt, hm.h_local] at hdst
            cases hlx : c.local? x with
            | none => simp [hlx] at hdst
            | some lt =>
              rw [hlx] at hdst
              have hacc : lt.canAccept rt = true := hdst
              simp only [hrt, hlx, hacc, ↓reduceIte]
      dsimp only
      rw [ha1, hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ha3]
      exact hdstNil
  | .alloc x t n, h => by
    simp only [FastCtx.checkStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hx, hsz⟩, hst⟩, hcnt⟩ := h
    rw [hm.h_local] at hx
    have hstNil := tyAllStructsIn_sound hm.h_struct
      (errMsg := fun nm => s!"alloc into {x}: unknown struct {nm}") hst
    have hcntNil :
        (match t, n with
         | .arr _ _, some i => if Wf.indexOk c i then [] else [s!"alloc into {x}: count is not a literal or a u32 local"]
         | .arr _ _, none => [s!"alloc into {x}: an array needs a count"]
         | _, some _ => [s!"alloc into {x}: a count needs an array type"]
         | _, none => []) = [] := by
      cases t <;> cases n
      all_goals first
        | exact Bool.noConfusion hcnt
        | rfl
        | (simp only [hm.indexOk_eq] at hcnt; simp only [hcnt, ↓reduceIte])
    simp only [Wf.checkStmt, hx, ↓reduceIte, hsz, hstNil, List.nil_append]
    exact hcntNil
  | .free x t, h => by
    simp only [FastCtx.checkStmt, hm.h_local] at h
    simp [Wf.checkStmt, h]
  | .host dst f args, h => by
    simp only [FastCtx.checkStmt, hm.h_host] at h
    simp only [Wf.checkStmt]
    cases hhd : c.host? f with
    | none => simp [hhd] at h
    | some hd =>
      simp only [hhd, Option.map_some, Bool.and_eq_true] at h
      obtain ⟨hargs, hdst⟩ := h
      obtain ⟨ha1, ha2, ha3⟩ := checkArgsFast_host_sound hm (f := f) hargs
      have hne : (args.length != hd.params.length) = false := by simp [ha2]
      have hdstNil :
          (match dst, hd.ret with
           | none, _ => []
           | some x, some rt =>
             match c.local? x with
             | some lt => if lt.canAccept rt then [] else [s!"host call to {f}: destination {x} has the wrong type"]
             | none => [s!"host call to {f}: destination {x} has the wrong type"]
           | some _, none => [s!"host call to {f}: void host function used as a value"]) = [] := by
        cases dst with
        | none => rfl
        | some x =>
          cases hrt : hd.ret with
          | none => simp [hrt] at hdst
          | some rt =>
            simp only [hrt, hm.h_local] at hdst
            cases hlx : c.local? x with
            | none => simp [hlx] at hdst
            | some lt =>
              rw [hlx] at hdst
              have hacc : lt.canAccept rt = true := hdst
              simp only [hrt, hlx, hacc, ↓reduceIte]
      dsimp only
      rw [ha1, hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ha3]
      exact hdstNil

/-! ### Map Builder Soundness Lemmas -/

private theorem find?_map_cons_match {α β : Type} {key : α → Ident} {val : α → β}
    {a : α} {xs : List α} {s : Ident} :
    ((a :: xs).find? (fun x => key x == s)).map val =
      if s = key a then some (val a) else (xs.find? (fun x => key x == s)).map val := by
  simp only [List.find?_cons]
  by_cases h : s = key a
  · subst h; simp
  · have hne : (key a == s) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [hne, h]

private theorem find?_none_of_not_mem_map {α : Type} {key : α → Ident} {xs : List α} {s : Ident}
    (h : s ∉ xs.map key) : xs.find? (fun x => key x == s) = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (key a == s) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
    simp only [List.find?_cons, hne]
    exact ih h.2

private theorem mem_map_iff_find?_isSome {α : Type} {key : α → Ident} {xs : List α} {s : Ident} :
    (xs.map key).contains s = (xs.find? (fun x => key x == s)).isSome := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.contains_cons, List.find?_cons]
    by_cases h : key a = s
    · subst h; simp
    · have h1 : (s == key a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      have h2 : (key a == s) = false := beq_eq_false_iff_ne.mpr h
      rw [h1, h2]; simp only [Bool.false_or, ih]

private theorem find?_key_eq {α : Type} {f : α → Ident} {xs : List α} {k : Ident} {a : α}
    (h : xs.find? (fun x => f x == k) = some a) : f a = k :=
  eq_of_beq (List.find?_some (p := fun x => f x == k) h)

theorem buildFieldMap_sound :
    ∀ {fs : List (Ident × Ty)} {m m' : NatMap Ty},
    m.BST → buildFieldMap fs m = some m' →
    m'.BST ∧
    (∀ fn ∈ fs.map Prod.fst, m.get (strKey fn) = none) ∧
    (fs.map Prod.fst).Pairwise (· ≠ ·) ∧
    ∀ s, m'.get (strKey s) =
      match m.get (strKey s) with
      | some v => some v
      | none => (fs.find? (fun fv => fv.1 == s)).map Prod.snd
  | [], m, m', hB, h => by
    simp only [buildFieldMap, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hmem => by cases hmem), .nil, fun s => ?_⟩
    cases m.get (strKey s) <;> rfl
  | (fn, ft) :: rest, m, m', hB, h => by
    simp only [buildFieldMap] at h
    cases hi : m.insertNew (strKey fn) ft with
    | none => rw [hi] at h; cases h
    | some m1 =>
      rw [hi] at h
      obtain ⟨hB1, hmNone, hm1Get⟩ := NatMap.insertNew_spec hB hi
      obtain ⟨hB', hrestNone, hpw, hm'Get⟩ := buildFieldMap_sound hB1 h
      refine ⟨hB', ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hmNone
        · have h1 := hrestNone s hs
          rw [hm1Get (strKey s)] at h1
          by_cases hsf : strKey s = strKey fn
          · simp [hsf] at h1
          · simpa [hsf] using h1
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun b hb heq => ?_, hpw⟩
        subst heq
        have h1 := hrestNone fn hb
        rw [hm1Get (strKey fn)] at h1
        simp at h1
      · intro s
        rw [hm'Get s, hm1Get (strKey s), find?_map_cons_match (key := Prod.fst) (val := Prod.snd)]
        cases hms : m.get (strKey s) with
        | some v =>
          have hne : strKey s ≠ strKey fn := fun e => by
            rw [e, hmNone] at hms; cases hms
          simp [hne]
        | none =>
          by_cases hs : s = fn
          · subst hs; simp
          · have hne : strKey s ≠ strKey fn := fun e => hs (strKey_inj e)
            simp [hne, hs]

theorem buildStructMap_sound :
    ∀ {sds : List StructDef} {m m' : NatMap (NatMap Ty)},
    m.BST → buildStructMap sds m = some m' →
    m'.BST ∧
    (∀ sn ∈ sds.map StructDef.name, m.get (strKey sn) = none) ∧
    (sds.map StructDef.name).Pairwise (· ≠ ·) ∧
    (∀ sd ∈ sds, (sd.fields.map Prod.fst).Pairwise (· ≠ ·)) ∧
    ∀ sn, ((m'.get (strKey sn)).isSome = ((m.get (strKey sn)).isSome || (sds.map StructDef.name).contains sn)) ∧
    ∀ f, (match m'.get (strKey sn) with | none => none | some fm => fm.get (strKey f)) =
      match m.get (strKey sn) with
      | some fm => fm.get (strKey f)
      | none =>
        match sds.find? (fun sd => sd.name == sn) with
        | none => none
        | some sd => (sd.fields.find? (fun fv => fv.1 == f)).map Prod.snd
  | [], m, m', hB, h => by
    simp only [buildStructMap, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hmem => by cases hmem), .nil, (fun _ hmem => by cases hmem), fun sn => ⟨by simp, fun f => ?_⟩⟩
    cases m.get (strKey sn) <;> rfl
  | sd :: rest, m, m', hB, h => by
    simp only [buildStructMap] at h
    cases hfm : buildFieldMap sd.fields .leaf with
    | none => rw [hfm] at h; cases h
    | some fm =>
      rw [hfm] at h; dsimp only at h
      cases hi : m.insertNew (strKey sd.name) fm with
      | none => rw [hi] at h; cases h
      | some m1 =>
        rw [hi] at h; dsimp only at h
        obtain ⟨_, _, hfpw, hfmGet⟩ := buildFieldMap_sound (m := .leaf) trivial hfm
        obtain ⟨hB1, hmNone, hm1Get⟩ := NatMap.insertNew_spec hB hi
        obtain ⟨hB', hrestNone, hpw, hrestFpw, hm'Spec⟩ := buildStructMap_sound hB1 h
        refine ⟨hB', ?_, ?_, ?_, ?_⟩
        · intro s hs
          simp only [List.map_cons, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hmNone
          · have h1 := hrestNone s hs
            rw [hm1Get (strKey s)] at h1
            by_cases hsf : strKey s = strKey sd.name
            · simp [hsf] at h1
            · simpa [hsf] using h1
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb heq => ?_, hpw⟩
          subst heq
          have h1 := hrestNone sd.name hb
          rw [hm1Get (strKey sd.name)] at h1
          simp at h1
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hfpw
          · exact hrestFpw s hs
        · intro sn
          obtain ⟨his, hfld⟩ := hm'Spec sn
          constructor
          · rw [his, hm1Get (strKey sn)]
            simp only [List.map_cons, List.contains_cons]
            by_cases hsn : sn = sd.name
            · subst hsn; simp
            · have hne : strKey sn ≠ strKey sd.name := fun e => hsn (strKey_inj e)
              have hbn : (sn == sd.name) = false := beq_eq_false_iff_ne.mpr hsn
              simp [hne, hbn]
          · intro f
            rw [hfld f, hm1Get (strKey sn)]
            cases hms : m.get (strKey sn) with
            | some fm0 =>
              have hne : strKey sn ≠ strKey sd.name := fun e => by
                rw [e, hmNone] at hms; cases hms
              simp [hne]
            | none =>
              by_cases hsn : sn = sd.name
              · subst hsn
                simp only [↓reduceIte, List.find?_cons, beq_self_eq_true]
                simpa [NatMap.get] using hfmGet f
              · have hne : strKey sn ≠ strKey sd.name := fun e => hsn (strKey_inj e)
                have hbn : (sd.name == sn) = false := beq_eq_false_iff_ne.mpr (Ne.symm hsn)
                simp [hne, hbn]

theorem checkStructsBodies_sound {sm : NatMap (NatMap Ty)} {allStructs : List StructDef}
    (hsm : ∀ sn, (sm.get (strKey sn)).isSome = (allStructs.map StructDef.name).contains sn) :
    ∀ {pref sds : List StructDef} {em : NatMap Unit},
    em.BST →
    (∀ sn, (em.get (strKey sn)).isSome = (pref.map StructDef.name).contains sn) →
    (∀ sd ∈ sds, (sd.fields.map Prod.fst).Pairwise (· ≠ ·)) →
    allStructs = pref ++ sds →
    checkStructsBodies sm sds em = true →
    (sds.zipIdx pref.length).flatMap (fun sdi =>
      let sd := sdi.1
      let earlier := (allStructs.take sdi.2).map StructDef.name
      let allNames := allStructs.map StructDef.name
      Wf.distinct s!"field of {sd.name}" (sd.fields.map Prod.fst)
        ++ sd.fields.flatMap (fun fv =>
          (if Ty.sizesOk fv.2 then [] else [s!"{sd.name}.{fv.1}: bad array size"])
            ++ (Ty.allStructs fv.2).flatMap (fun n =>
                if allNames.contains n then [] else [s!"{sd.name}.{fv.1}: unknown struct {n}"])
            ++ (Ty.layoutDeps fv.2).flatMap (fun n =>
                if earlier.contains n then []
                else [s!"{sd.name}.{fv.1}: struct {n} is not declared earlier"]))) = []
  | _, [], _, _, _, _, _, _ => rfl
  | pref, sd :: rest, em, hemB, hemEq, hfpw, hallEq, h => by
    simp only [checkStructsBodies, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hfOk, hrest⟩ := h
    obtain ⟨hem'B, hem'Get⟩ := NatMap.insertKeep_spec (x := strKey sd.name) (v := ()) hemB
    have htake : allStructs.take pref.length = pref := by
      rw [hallEq, List.take_left]
    have hhead :
        Wf.distinct s!"field of {sd.name}" (sd.fields.map Prod.fst)
          ++ sd.fields.flatMap (fun fv =>
            (if Ty.sizesOk fv.2 then [] else [s!"{sd.name}.{fv.1}: bad array size"])
              ++ (Ty.allStructs fv.2).flatMap (fun n =>
                  if (allStructs.map StructDef.name).contains n then [] else [s!"{sd.name}.{fv.1}: unknown struct {n}"])
              ++ (Ty.layoutDeps fv.2).flatMap (fun n =>
                  if ((allStructs.take pref.length).map StructDef.name).contains n then []
                  else [s!"{sd.name}.{fv.1}: struct {n} is not declared earlier"])) = [] := by
      rw [distinct_eq_nil (hfpw sd (List.mem_cons_self ..)), List.nil_append, List.flatMap_eq_nil_iff]
      intro fv hfv
      have h1 := hfOk fv hfv
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨hsz, hall⟩, hlay⟩ := h1
      rw [htake]
      have haNil := tyAllStructsIn_sound hsm (errMsg := fun n => s!"{sd.name}.{fv.1}: unknown struct {n}") hall
      have hlNil := tyLayoutIn_sound hemEq (errMsg := fun n => s!"{sd.name}.{fv.1}: struct {n} is not declared earlier") hlay
      simp only [hsz, ↓reduceIte, haNil, hlNil, List.nil_append]
    have hem'Eq : ∀ sn, ((em.insertKeep (strKey sd.name) ()).get (strKey sn)).isSome =
        ((pref ++ [sd]).map StructDef.name).contains sn := by
      intro sn
      rw [hem'Get (strKey sn)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
        List.contains_cons, List.contains_nil, Bool.or_false]
      cases hmg : em.get (strKey sn) with
      | some u =>
        have hp : (pref.map StructDef.name).contains sn = true := by
          rw [← hemEq sn, hmg]; rfl
        simp only [hp, Bool.true_or, Option.isSome_some]
      | none =>
        have hp : (pref.map StructDef.name).contains sn = false := by
          rw [← hemEq sn, hmg]; rfl
        rw [hp, Bool.false_or]
        by_cases hsn : sn = sd.name
        · subst hsn; simp
        · have hne : strKey sn ≠ strKey sd.name := fun e => hsn (strKey_inj e)
          have hbn : (sn == sd.name) = false := beq_eq_false_iff_ne.mpr hsn
          simp [hne, hbn]
    have htail := checkStructsBodies_sound hsm (pref := pref ++ [sd]) (sds := rest)
      hem'B hem'Eq (fun s hs => hfpw s (List.mem_cons_of_mem _ hs))
      (by rw [hallEq]; simp) hrest
    simp only [List.zipIdx_cons, List.flatMap_cons, List.append_eq_nil_iff]
    refine ⟨?_, by simpa [List.length_append] using htail⟩
    rw [distinct_eq_nil (hfpw sd (List.mem_cons_self ..))]
    refine ⟨rfl, List.flatMap_eq_nil_iff.mpr fun fv hfv => ?_⟩
    have h1 := hfOk fv hfv
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hsz, hall⟩, hlay⟩ := h1
    rw [htake]
    have haNil := tyAllStructsIn_sound hsm (errMsg := fun n => s!"{sd.name}.{fv.1}: unknown struct {n}") hall
    have hlNil := tyLayoutIn_sound hemEq (errMsg := fun n => s!"{sd.name}.{fv.1}: struct {n} is not declared earlier") hlay
    simp only [hsz, ↓reduceIte, haNil, hlNil, List.nil_append]

theorem buildGlobMap_sound {sm : NatMap (NatMap Ty)} {snames : List Ident}
    (hsm : ∀ sn, (sm.get (strKey sn)).isSome = snames.contains sn) :
    ∀ {gs : List GlobalDef} {m m' : NatMap Ty},
    m.BST → buildGlobMap sm gs m = some m' →
    m'.BST ∧
    (∀ gn ∈ gs.map GlobalDef.name, m.get (strKey gn) = none) ∧
    (gs.map GlobalDef.name).Pairwise (· ≠ ·) ∧
    (gs.flatMap (fun g =>
      (if Ty.sizesOk g.ty then [] else [s!"global {g.name}: bad array size"])
        ++ (Ty.allStructs g.ty).flatMap (fun n =>
            if snames.contains n then [] else [s!"global {g.name}: unknown struct {n}"])) = []) ∧
    ∀ s, m'.get (strKey s) =
      match m.get (strKey s) with
      | some v => some v
      | none => (gs.find? (fun g => g.name == s)).map GlobalDef.ty
  | [], m, m', hB, h => by
    simp only [buildGlobMap, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hm => by cases hm), .nil, rfl, fun s => ?_⟩
    cases m.get (strKey s) <;> rfl
  | g :: rest, m, m', hB, h => by
    simp only [buildGlobMap] at h
    cases hok : (Ty.sizesOk g.ty && tyAllStructsIn sm g.ty) with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte] at h
      cases hi : m.insertNew (strKey g.name) g.ty with
      | none => rw [hi] at h; cases h
      | some m1 =>
        rw [hi] at h
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hB1, hmNone, hm1Get⟩ := NatMap.insertNew_spec hB hi
        obtain ⟨hB', hrestNone, hpw, hrestChk, hm'Get⟩ := buildGlobMap_sound hsm hB1 h
        refine ⟨hB', ?_, ?_, ?_, ?_⟩
        · intro s hs
          simp only [List.map_cons, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hmNone
          · have h1 := hrestNone s hs
            rw [hm1Get (strKey s)] at h1
            by_cases hsf : strKey s = strKey g.name
            · simp [hsf] at h1
            · simpa [hsf] using h1
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb heq => ?_, hpw⟩
          subst heq
          have h1 := hrestNone g.name hb
          rw [hm1Get (strKey g.name)] at h1
          simp at h1
        · have haNil := tyAllStructsIn_sound hsm (errMsg := fun n => s!"global {g.name}: unknown struct {n}") hok.2
          simp only [List.flatMap_cons, hok.1, ↓reduceIte, haNil, List.nil_append, hrestChk]
        · intro s
          rw [hm'Get s, hm1Get (strKey s), find?_map_cons_match (key := GlobalDef.name) (val := GlobalDef.ty)]
          cases hms : m.get (strKey s) with
          | some v =>
            have hne : strKey s ≠ strKey g.name := fun e => by
              rw [e, hmNone] at hms; cases hms
            simp [hne]
          | none =>
            by_cases hs : s = g.name
            · subst hs; simp
            · have hne : strKey s ≠ strKey g.name := fun e => hs (strKey_inj e)
              simp [hne, hs]

theorem buildRoMap_sound {sm : NatMap (NatMap Ty)} {snames : List Ident} {gm : NatMap Ty}
    (hsm : ∀ sn, (sm.get (strKey sn)).isSome = snames.contains sn) :
    ∀ {rs : List GlobalDef} {m m' : NatMap Ty},
    m.BST → buildRoMap sm gm rs m = some m' →
    m'.BST ∧
    (∀ rn ∈ rs.map GlobalDef.name, gm.get (strKey rn) = none ∧ m.get (strKey rn) = none) ∧
    (rs.map GlobalDef.name).Pairwise (· ≠ ·) ∧
    (rs.flatMap (fun g =>
      (if Ty.sizesOk g.ty then [] else [s!"global {g.name}: bad array size"])
        ++ (Ty.allStructs g.ty).flatMap (fun n =>
            if snames.contains n then [] else [s!"global {g.name}: unknown struct {n}"])) = []) ∧
    ∀ s, m'.get (strKey s) =
      match m.get (strKey s) with
      | some v => some v
      | none => (rs.find? (fun g => g.name == s)).map GlobalDef.ty
  | [], m, m', hB, h => by
    simp only [buildRoMap, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hm => by cases hm), .nil, rfl, fun s => ?_⟩
    cases m.get (strKey s) <;> rfl
  | g :: rest, m, m', hB, h => by
    simp only [buildRoMap] at h
    cases hok : ((gm.get (strKey g.name)).isNone && Ty.sizesOk g.ty && tyAllStructsIn sm g.ty) with
    | false => simp [hok] at h
    | true =>
      simp only [hok, ↓reduceIte] at h
      cases hi : m.insertNew (strKey g.name) g.ty with
      | none => rw [hi] at h; cases h
      | some m1 =>
        rw [hi] at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
        obtain ⟨⟨hgmNone, hsz⟩, hall⟩ := hok
        obtain ⟨hB1, hmNone, hm1Get⟩ := NatMap.insertNew_spec hB hi
        obtain ⟨hB', hrestNone, hpw, hrestChk, hm'Get⟩ := buildRoMap_sound hsm hB1 h
        refine ⟨hB', ?_, ?_, ?_, ?_⟩
        · intro s hs
          simp only [List.map_cons, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ⟨hgmNone, hmNone⟩
          · obtain ⟨h1, h2⟩ := hrestNone s hs
            refine ⟨h1, ?_⟩
            rw [hm1Get (strKey s)] at h2
            by_cases hsf : strKey s = strKey g.name
            · simp [hsf] at h2
            · simpa [hsf] using h2
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb heq => ?_, hpw⟩
          subst heq
          have h2 := (hrestNone g.name hb).2
          rw [hm1Get (strKey g.name)] at h2
          simp at h2
        · have haNil := tyAllStructsIn_sound hsm (errMsg := fun n => s!"global {g.name}: unknown struct {n}") hall
          simp only [List.flatMap_cons, hsz, ↓reduceIte, haNil, List.nil_append, hrestChk]
        · intro s
          rw [hm'Get s, hm1Get (strKey s), find?_map_cons_match (key := GlobalDef.name) (val := GlobalDef.ty)]
          cases hms : m.get (strKey s) with
          | some v =>
            have hne : strKey s ≠ strKey g.name := fun e => by
              rw [e, hmNone] at hms; cases hms
            simp [hne]
          | none =>
            by_cases hs : s = g.name
            · subst hs; simp
            · have hne : strKey s ≠ strKey g.name := fun e => hs (strKey_inj e)
              simp [hne, hs]

theorem buildHostMap_sound :
    ∀ {hs : List HostDecl} {m : NatMap (List ValTy × Option ValTy)},
    m.BST →
    (buildHostMap hs m).BST ∧
    ∀ s, (buildHostMap hs m).get (strKey s) =
      match m.get (strKey s) with
      | some v => some v
      | none => (hs.find? (fun h => h.name == s)).map (fun h => (h.params, h.ret))
  | [], m, hB => ⟨hB, fun s => by simp only [buildHostMap]; cases m.get (strKey s) <;> rfl⟩
  | h :: rest, m, hB => by
    obtain ⟨hB1, hm1Get⟩ := NatMap.insertKeep_spec (x := strKey h.name) (v := (h.params, h.ret)) hB
    obtain ⟨hB', hGet⟩ := buildHostMap_sound (hs := rest) hB1
    refine ⟨hB', fun s => ?_⟩
    simp only [buildHostMap]
    rw [hGet s, hm1Get (strKey s), find?_map_cons_match (key := HostDecl.name) (val := fun x => (x.params, x.ret))]
    cases m.get (strKey s) with
    | some v => rfl
    | none =>
      by_cases hs : s = h.name
      · subst hs; simp
      · have hne : strKey s ≠ strKey h.name := fun e => hs (strKey_inj e)
        simp [hne, hs]

theorem buildParamMap_sound :
    ∀ {ps : List (Ident × ValTy)} {m m' : NatMap ValTy},
    m.BST → buildParamMap ps m = some m' →
    m'.BST ∧
    (∀ pn ∈ ps.map Prod.fst, m.get (strKey pn) = none) ∧
    (ps.map Prod.fst).Pairwise (· ≠ ·) ∧
    ∀ s, m'.get (strKey s) =
      match m.get (strKey s) with
      | some v => some v
      | none => (ps.find? (fun p => p.1 == s)).map Prod.snd
  | [], m, m', hB, h => by
    simp only [buildParamMap, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hm => by cases hm), .nil, fun s => ?_⟩
    cases m.get (strKey s) <;> rfl
  | (pn, pt) :: rest, m, m', hB, h => by
    simp only [buildParamMap] at h
    cases hi : m.insertNew (strKey pn) pt with
    | none => rw [hi] at h; cases h
    | some m1 =>
      rw [hi] at h
      obtain ⟨hB1, hmNone, hm1Get⟩ := NatMap.insertNew_spec hB hi
      obtain ⟨hB', hrestNone, hpw, hm'Get⟩ := buildParamMap_sound hB1 h
      refine ⟨hB', ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hmNone
        · have h1 := hrestNone s hs
          rw [hm1Get (strKey s)] at h1
          by_cases hsf : strKey s = strKey pn
          · simp [hsf] at h1
          · simpa [hsf] using h1
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun b hb heq => ?_, hpw⟩
        subst heq
        have h1 := hrestNone pn hb
        rw [hm1Get (strKey pn)] at h1
        simp at h1
      · intro s
        rw [hm'Get s, hm1Get (strKey s), find?_map_cons_match (key := Prod.fst) (val := Prod.snd)]
        cases hms : m.get (strKey s) with
        | some v =>
          have hne : strKey s ≠ strKey pn := fun e => by
            rw [e, hmNone] at hms; cases hms
          simp [hne]
        | none =>
          by_cases hs : s = pn
          · subst hs; simp
          · have hne : strKey s ≠ strKey pn := fun e => hs (strKey_inj e)
            simp [hne, hs]

private theorem pairwise_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Pairwise (· ≠ ·)) (hy : ys.Pairwise (· ≠ ·))
    (hd : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) : (xs ++ ys).Pairwise (· ≠ ·) := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    rw [List.pairwise_cons] at hx
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih hx.2 (fun x hx' y hy' => hd x (List.mem_cons_of_mem _ hx') y hy')⟩
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hx.1 b hb
    · exact hd a (List.mem_cons_self ..) b hb

private theorem find?_append_none {α : Type} {p : α → Bool} {xs ys : List α} :
    (xs ++ ys).find? p = match xs.find? p with | some a => some a | none => ys.find? p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp [ih]

theorem checkLocalsFast_sound {base : FastCtx} {cbase : Wf.Ctx} {fn : Ident}
    {allLocals : List LocalDef}
    (hbase : ∀ lm locals,
      (∀ x, lm.get (strKey x) = (locals.find? (fun lv => lv.1 == x)).map Prod.snd) →
      ({ base with locals := lm } : FastCtx).Matches { cbase with locals := locals }) :
    ∀ {pref rest : List LocalDef} {lm lm' : NatMap ValTy},
    lm.BST →
    (∀ x, lm.get (strKey x) =
      ((cbase.locals ++ pref.map (fun l => (l.name, l.ty))).find? (fun lv => lv.1 == x)).map Prod.snd) →
    allLocals = pref ++ rest →
    checkLocalsFast base rest lm = some lm' →
    lm'.BST ∧
    (∀ ln ∈ rest.map LocalDef.name, lm.get (strKey ln) = none) ∧
    (rest.map LocalDef.name).Pairwise (· ≠ ·) ∧
    (∀ x, lm'.get (strKey x) =
      ((cbase.locals ++ allLocals.map (fun l => (l.name, l.ty))).find? (fun lv => lv.1 == x)).map Prod.snd) ∧
    ((rest.zipIdx pref.length).flatMap (fun ldi =>
      let ld := ldi.1
      let ctx : Wf.Ctx :=
        { cbase with
          locals := cbase.locals ++ ((allLocals.take ldi.2).map (fun l => (l.name, l.ty))) }
      Wf.addrChecks ld.init ++
      match Wf.inferExpr ctx ld.init with
      | none   => [s!"{fn}: initialiser of {ld.name} is ill-typed"]
      | some t =>
        if ld.ty.toTy == t && (!Wf.exprIsRoPtr ctx ld.init || ld.ty.isCptr) then []
        else [s!"{fn}: initialiser of {ld.name} has the wrong type"]) = [])
  | pref, [], lm, lm', hB, hlmEq, hallEq, h => by
    simp only [checkLocalsFast, Option.some.injEq] at h; subst h
    refine ⟨hB, (fun _ hm => by cases hm), .nil, ?_, rfl⟩
    rw [hallEq, List.append_nil]; exact hlmEq
  | pref, ld :: rest, lm, lm', hB, hlmEq, hallEq, h => by
    simp only [checkLocalsFast] at h
    cases haddr : addrOkFast ld.init with
    | false => simp [haddr] at h
    | true =>
      simp only [haddr, ↓reduceIte] at h
      have hM : ({ base with locals := lm } : FastCtx).Matches
          { cbase with locals := cbase.locals ++ pref.map (fun l => (l.name, l.ty)) } :=
        hbase lm _ hlmEq
      cases hinf : ({ base with locals := lm } : FastCtx).inferExpr ld.init with
      | none => simp [hinf] at h
      | some t =>
        simp only [hinf] at h
        cases hty : (ld.ty.toTy == t && (!({ base with locals := lm } : FastCtx).exprIsRoPtr ld.init || ld.ty.isCptr)) with
        | false => simp only [hty, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hty, ↓reduceIte] at h
          cases hi : lm.insertNew (strKey ld.name) ld.ty with
          | none => rw [hi] at h; cases h
          | some lm1 =>
            rw [hi] at h; dsimp only at h
            obtain ⟨hB1, hlmNone, hlm1Get⟩ := NatMap.insertNew_spec hB hi
            have hlm1Eq : ∀ x, lm1.get (strKey x) =
                ((cbase.locals ++ (pref ++ [ld]).map (fun l => (l.name, l.ty))).find? (fun lv => lv.1 == x)).map Prod.snd := by
              intro x
              rw [hlm1Get (strKey x), hlmEq x]
              conv => rhs; rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, find?_append_none]
              cases hf : (cbase.locals ++ pref.map (fun l => (l.name, l.ty))).find? (fun lv => lv.1 == x) with
              | some v =>
                have hne : strKey x ≠ strKey ld.name := fun e => by
                  have h0 := hlmEq x
                  rw [e, hlmNone, hf] at h0; cases h0
                rw [if_neg hne]
              | none =>
                simp only [List.find?_cons, List.find?_nil]
                by_cases hx : x = ld.name
                · subst hx; rw [if_pos rfl]; simp
                · have hne : strKey x ≠ strKey ld.name := fun e => hx (strKey_inj e)
                  have hbn : (ld.name == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
                  rw [if_neg hne, hbn]
            obtain ⟨hB', hrestNone, hpw, hlm'Eq, hrestChk⟩ :=
              checkLocalsFast_sound (allLocals := allLocals) hbase (pref := pref ++ [ld]) (rest := rest)
                hB1 hlm1Eq (by rw [hallEq]; simp) h
            refine ⟨hB', ?_, ?_, hlm'Eq, ?_⟩
            · intro s hs
              simp only [List.map_cons, List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact hlmNone
              · have h1 := hrestNone s hs
                rw [hlm1Get (strKey s)] at h1
                by_cases hsf : strKey s = strKey ld.name
                · simp [hsf] at h1
                · simpa [hsf] using h1
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun b hb heq => ?_, hpw⟩
              subst heq
              have h1 := hrestNone ld.name hb
              rw [hlm1Get (strKey ld.name)] at h1
              simp at h1
            · have htake : allLocals.take pref.length = pref := by
                rw [hallEq, List.take_left]
              rw [hM.inferExpr_eq] at hinf
              rw [hM.exprIsRoPtr_eq] at hty
              simp only [List.zipIdx_cons, List.flatMap_cons, List.append_eq_nil_iff]
              refine ⟨?_, by simpa [List.length_append] using hrestChk⟩
              dsimp only
              rw [htake, addrOkFast_sound ld.init haddr, hinf]
              simp only [hty, ↓reduceIte, List.nil_append]
              exact ⟨trivial, trivial⟩

theorem checkFunsFast_sound {structs : List StructDef} {globals ro : List GlobalDef}
    {hosts : List HostDecl} {allFuns : List FunDef}
    {sm : NatMap (NatMap Ty)} {gm rm : NatMap Ty} {hm : NatMap (List ValTy × Option ValTy)}
    (hsm : ∀ sn, (sm.get (strKey sn)).isSome = (structs.map StructDef.name).contains sn)
    (hfld : ∀ sn f, (match sm.get (strKey sn) with | none => none | some fm => fm.get (strKey f)) =
      match structs.find? (fun sd => sd.name == sn) with
      | none => none
      | some sd => (sd.fields.find? (fun fv => fv.1 == f)).map Prod.snd)
    (hgm : ∀ g, gm.get (strKey g) = (globals.find? (fun d => d.name == g)).map GlobalDef.ty)
    (hrm : ∀ g, rm.get (strKey g) = (ro.find? (fun d => d.name == g)).map GlobalDef.ty)
    (hhm : ∀ f, hm.get (strKey f) = (hosts.find? (fun h => h.name == f)).map (fun h => (h.params, h.ret))) :
    ∀ {pref rest : List FunDef} {fm : NatMap (List ValTy × Option ValTy)},
    fm.BST →
    (∀ f, fm.get (strKey f) = (pref.find? (fun fd => fd.name == f)).map (fun fd => (fd.params.map Prod.snd, fd.ret))) →
    allFuns = pref ++ rest →
    checkFunsFast sm gm rm hm rest fm = true →
    (∀ fn ∈ rest.map FunDef.name, fm.get (strKey fn) = none) ∧
    (rest.map FunDef.name).Pairwise (· ≠ ·) ∧
    (rest.zipIdx pref.length).flatMap (fun fdi =>
      Wf.checkFun structs globals (allFuns.take fdi.2) fdi.1 hosts ro) = []
  | _, [], _, _, _, _, _ => ⟨(fun _ hm => by cases hm), .nil, rfl⟩
  | pref, fd :: rest, fm, hfmB, hfmEq, hallEq, h => by
    simp only [checkFunsFast] at h
    cases hi : fm.insertNew (strKey fd.name) (fd.params.map Prod.snd, fd.ret) with
    | none => rw [hi] at h; cases h
    | some fm' =>
      rw [hi] at h
      cases hpm : buildParamMap fd.params .leaf with
      | none => rw [hpm] at h; cases h
      | some pm =>
        rw [hpm] at h
        let base : FastCtx := { structs := sm, globals := gm, ro := rm, funs := fm, hosts := hm, locals := .leaf }
        let cbase : Wf.Ctx := { structs := structs, globals := globals, funs := pref, locals := fd.params, hosts := hosts, ro := ro }
        have hbaseMatch : ∀ lm locals,
            (∀ x, lm.get (strKey x) = (locals.find? (fun lv => lv.1 == x)).map Prod.snd) →
            ({ base with locals := lm } : FastCtx).Matches { cbase with locals := locals } := by
          intro lm locals hloc
          exact
            { h_struct := hsm
              h_field := fun sn f => by
                simp only [FastCtx.field?, Wf.Ctx.field?, Wf.Ctx.struct?, bind, Option.bind, pure]
                rw [hfld sn f]
                cases structs.find? (fun sd => sd.name == sn) with
                | none => rfl
                | some sd => dsimp only; cases sd.fields.find? (fun fv => fv.1 == f) <;> rfl
              h_glob := hgm
              h_ro := hrm
              h_fun := fun f => hfmEq f
              h_host := fun f => hhm f
              h_local := fun x => hloc x }
        cases hlm : checkLocalsFast base fd.locals pm with
        | none => simp [base, hlm] at h
        | some lm =>
          simp only [base, hlm, Bool.and_eq_true] at h
          obtain ⟨⟨hbody, hret⟩, hrest⟩ := h
          obtain ⟨hpmB, _, hpmPw, hpmGet⟩ := buildParamMap_sound (m := .leaf) trivial hpm
          have hpmEq : ∀ x, pm.get (strKey x) =
              ((cbase.locals ++ ([] : List LocalDef).map (fun l => (l.name, l.ty))).find? (fun lv => lv.1 == x)).map Prod.snd := by
            intro x
            simpa [cbase, NatMap.get] using hpmGet x
          obtain ⟨_, hlocNotParam, hlocPw, hlmEq, hinitNil⟩ :=
            checkLocalsFast_sound (cbase := cbase) (fn := fd.name) (allLocals := fd.locals) hbaseMatch
              (pref := []) (rest := fd.locals) hpmB hpmEq rfl hlm
          have hnamesPw : (fd.params.map Prod.fst ++ fd.locals.map LocalDef.name).Pairwise (· ≠ ·) := by
            refine pairwise_append_of_disjoint hpmPw hlocPw fun x hx y hy heq => ?_
            subst heq
            have hnone := hlocNotParam x hy
            rw [hpmGet x] at hnone
            simp only [NatMap.get] at hnone
            have hsome : (fd.params.find? (fun p => p.1 == x)).isSome = true := by
              rw [← mem_map_iff_find?_isSome (key := Prod.fst)]
              exact List.contains_iff_mem.mpr hx
            cases hf : fd.params.find? (fun p => p.1 == x) with
            | none => simp [hf] at hsome
            | some v => simp [hf] at hnone
          have hfullMatch : ({ base with locals := lm } : FastCtx).Matches
              { cbase with locals := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)) } :=
            hbaseMatch lm _ hlmEq
          have hbodyNil := hfullMatch.checkStmt_sound hbody
          have hretNil :
              (match fd.ret with
               | none => []
               | some _ => if Stmt.alwaysReturns fd.body then [] else [s!"{fd.name}: not every path returns a value"]) = [] := by
            cases hr : fd.ret with
            | none => rfl
            | some _ => simp only [hr] at hret; simp [hret]
          have htake : allFuns.take pref.length = pref := by rw [hallEq, List.take_left]
          have hfunNil : Wf.checkFun structs globals (allFuns.take pref.length) fd hosts ro = [] := by
            rw [htake]
            unfold Wf.checkFun
            dsimp only
            rw [distinct_eq_nil hnamesPw, List.nil_append]
            rw [List.append_eq_nil_iff, List.append_eq_nil_iff]
            exact ⟨⟨hinitNil, hbodyNil⟩, hretNil⟩
          obtain ⟨hfm'B, hfmNone, hfm'Get⟩ := NatMap.insertNew_spec hfmB hi
          have hfm'Eq : ∀ f, fm'.get (strKey f) =
              ((pref ++ [fd]).find? (fun fd' => fd'.name == f)).map (fun fd' => (fd'.params.map Prod.snd, fd'.ret)) := by
            intro f
            rw [hfm'Get (strKey f), hfmEq f, find?_append_none]
            cases hf : pref.find? (fun fd' => fd'.name == f) with
            | some v =>
              have hne : strKey f ≠ strKey fd.name := fun e => by
                have h0 := hfmEq f
                rw [e, hfmNone, hf] at h0; cases h0
              simp [hne]
            | none =>
              simp only [Option.map_none, List.find?_cons, List.find?_nil]
              by_cases hfn : f = fd.name
              · subst hfn; simp
              · have hne : strKey f ≠ strKey fd.name := fun e => hfn (strKey_inj e)
                have hbn : (fd.name == f) = false := beq_eq_false_iff_ne.mpr (Ne.symm hfn)
                simp [hne, hbn]
          obtain ⟨hrestNone, hrestPw, hrestNil⟩ :=
            checkFunsFast_sound (allFuns := allFuns) hsm hfld hgm hrm hhm (pref := pref ++ [fd]) (rest := rest)
              hfm'B hfm'Eq (by rw [hallEq]; simp) hrest
          refine ⟨?_, ?_, ?_⟩
          · intro s hs
            simp only [List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact hfmNone
            · have h1 := hrestNone s hs
              rw [hfm'Get (strKey s)] at h1
              by_cases hsf : strKey s = strKey fd.name
              · simp [hsf] at h1
              · simpa [hsf] using h1
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun b hb heq => ?_, hrestPw⟩
            subst heq
            have h1 := hrestNone fd.name hb
            rw [hfm'Get (strKey fd.name)] at h1
            simp at h1
          · simp only [List.zipIdx_cons, List.flatMap_cons, List.append_eq_nil_iff]
            exact ⟨hfunNil, by simpa [List.length_append] using hrestNil⟩

/-- **Universal soundness of `WfFast`**: any program accepted by `WfFast` is well-formed
under the standard `CSubset.Program.wf` checker. -/
theorem wf_of_wfFast {p : Program} (h : WfFast p = true) : p.wf = true := by
  unfold WfFast at h
  cases hsm : buildStructMap p.structs .leaf with
  | none => rw [hsm] at h; cases h
  | some sm =>
    rw [hsm] at h; dsimp only at h
    cases hsb : checkStructsBodies sm p.structs .leaf with
    | false => simp [hsb] at h
    | true =>
      simp only [hsb, Bool.true_and] at h
      cases hgm : buildGlobMap sm p.globals .leaf with
      | none => rw [hgm] at h; cases h
      | some gm =>
        rw [hgm] at h; dsimp only at h
        cases hrm : buildRoMap sm gm p.ro .leaf with
        | none => rw [hrm] at h; cases h
        | some rm =>
          rw [hrm] at h; dsimp only at h
          obtain ⟨_, _, hstPw, hstFpw, hsmSpec⟩ := buildStructMap_sound (m := .leaf) trivial hsm
          have hsmIs : ∀ sn, (sm.get (strKey sn)).isSome = (p.structs.map StructDef.name).contains sn :=
            fun sn => by simpa [NatMap.get] using (hsmSpec sn).1
          have hfld : ∀ sn f, (match sm.get (strKey sn) with | none => none | some fm => fm.get (strKey f)) =
              match p.structs.find? (fun sd => sd.name == sn) with
              | none => none
              | some sd => (sd.fields.find? (fun fv => fv.1 == f)).map Prod.snd :=
            fun sn f => by simpa [NatMap.get] using (hsmSpec sn).2 f
          have hstBodies := checkStructsBodies_sound hsmIs (pref := []) (sds := p.structs) (em := .leaf)
            trivial (fun _ => rfl) hstFpw rfl hsb
          have hchkStructs : Wf.checkStructs p.structs = [] := by
            unfold Wf.checkStructs
            rw [distinct_eq_nil hstPw, List.nil_append]
            exact hstBodies
          obtain ⟨_, _, hgmPw, hgmChk, hgmGet⟩ := buildGlobMap_sound hsmIs (m := .leaf) trivial hgm
          have hgmEq : ∀ g, gm.get (strKey g) = (p.globals.find? (fun d => d.name == g)).map GlobalDef.ty :=
            fun g => by simpa [NatMap.get] using hgmGet g
          obtain ⟨_, hroDisj, hrmPw, hrmChk, hrmGet⟩ := buildRoMap_sound (gm := gm) hsmIs (m := .leaf) trivial hrm
          have hrmEq : ∀ g, rm.get (strKey g) = (p.ro.find? (fun d => d.name == g)).map GlobalDef.ty :=
            fun g => by simpa [NatMap.get] using hrmGet g
          have hallGlobsPw : ((Wf.allGlobals p.globals p.ro).map GlobalDef.name).Pairwise (· ≠ ·) := by
            cases hro : p.ro with
            | nil => simpa [Wf.allGlobals] using hgmPw
            | cons r rs =>
              simp only [Wf.allGlobals, List.map_append]
              rw [hro] at hroDisj hrmPw
              refine pairwise_append_of_disjoint hgmPw hrmPw fun x hx y hy heq => ?_
              subst heq
              have hnone := (hroDisj x hy).1
              rw [hgmEq x] at hnone
              have hsome : (p.globals.find? (fun d => d.name == x)).isSome = true := by
                rw [← mem_map_iff_find?_isSome (key := GlobalDef.name)]
                exact List.contains_iff_mem.mpr hx
              cases hf : p.globals.find? (fun d => d.name == x) with
              | none => simp [hf] at hsome
              | some v => simp [hf] at hnone
          have hchkGlobals : Wf.checkGlobals p.structs p.globals p.ro = [] := by
            unfold Wf.checkGlobals
            dsimp only
            rw [distinct_eq_nil hallGlobsPw, List.nil_append]
            cases hro : p.ro with
            | nil => simpa [Wf.allGlobals] using hgmChk
            | cons r rs =>
              simp only [Wf.allGlobals, List.flatMap_append, List.append_eq_nil_iff]
              rw [hro] at hrmChk
              exact ⟨hgmChk, hrmChk⟩
          obtain ⟨_, hhmGet⟩ := buildHostMap_sound (hs := p.hosts) (m := .leaf) trivial
          have hhmEq : ∀ f, (buildHostMap p.hosts .leaf).get (strKey f) =
              (p.hosts.find? (fun h => h.name == f)).map (fun h => (h.params, h.ret)) :=
            fun f => by simpa [NatMap.get] using hhmGet f
          obtain ⟨_, hfunPw, hfunBodies⟩ :=
            checkFunsFast_sound hsmIs hfld hgmEq hrmEq hhmEq (pref := []) (rest := p.funs) (fm := .leaf)
              trivial (fun _ => rfl) rfl h
          have hchk : Wf.check p = [] := by
            unfold Wf.check
            rw [hchkStructs, hchkGlobals, distinct_eq_nil hfunPw]
            simpa using hfunBodies
          simp [Program.wf, hchk]

/-! ## 3. Fast C17 Extra Check (`C17ExtraOk`) -/

/-- The non-`wf` conjuncts of `CCompileProof.C17Ok`. -/
def C17ExtraOk (p : Program) : Bool :=
  CCompileProof.freeSpanSafe p &&
  p.funs.all fun fd =>
    fd.locals.all (fun l => CRep.exprIdxOk l.init) &&
    CCompileProof.stmtLoopOk fd.body &&
    CCompileProof.stmtIdxOk fd.body

theorem c17Ok_of_wf_and_extra {p : Program} (hwf : p.wf = true) (hex : C17ExtraOk p = true) :
    CCompileProof.C17Ok p = true := by
  unfold CCompileProof.C17Ok C17ExtraOk at *
  rw [hwf]; simpa using hex

/-! ## 4. Fast ASCII `identFastOk` & `PrintableOkFast` -/

def isIdStartN (n : Nat) : Bool :=
  (Nat.ble 97 n && Nat.ble n 122) || (Nat.ble 65 n && Nat.ble n 90) || Nat.beq n 95

def isIdCharN (n : Nat) : Bool :=
  (Nat.ble 97 n && Nat.ble n 122) || (Nat.ble 65 n && Nat.ble n 90) ||
  Nat.beq n 95 || (Nat.ble 48 n && Nat.ble n 57)

def buildUnitSet : List String → NatMap Unit → NatMap Unit
  | [], m => m
  | s :: rest, m => buildUnitSet rest (m.insertKeep (strKey s) ())

def reservedKeySet : NatMap Unit := buildUnitSet reservedIdents .leaf

def identFastOk (s : String) : Bool :=
  match s.bytes.data.toList with
  | [] => false
  | b :: bs =>
    let n := b.toNat
    isIdStartN n && bs.all (fun x => isIdCharN x.toNat) &&
    -- Every reserved identifier starts with lowercase, '_', or 'N' (78, "NULL")
    (if Nat.ble 65 n && Nat.ble n 90 && !Nat.beq n 78 then true
     else (reservedKeySet.get (bytesToNatRev (b :: bs))).isNone)

private theorem isIdStartN_lt128 {n : Nat} (h : isIdStartN n = true) : n < 128 := by
  unfold isIdStartN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1
  · have := Nat.le_of_ble_eq_true h2; omega
  · have := Nat.le_of_ble_eq_true h2; omega
  · have := Nat.eq_of_beq_eq_true h1; omega

private theorem isIdCharN_lt128 {n : Nat} (h : isIdCharN n = true) : n < 128 := by
  unfold isIdCharN at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | ⟨h1, h2⟩
  · have := Nat.le_of_ble_eq_true h2; omega
  · have := Nat.le_of_ble_eq_true h2; omega
  · have := Nat.eq_of_beq_eq_true h1; omega
  · have := Nat.le_of_ble_eq_true h2; omega

private theorem char_ofNat_toNat_ascii {n : Nat} (hn : n < 128) :
    (Char.ofNat n).val.toNat = n := by
  have hv : n.isValidChar := by simp [Nat.isValidChar]; omega
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux]
  rfl

private theorem utf8EncodeChar_ascii (b : UInt8) (hb : b.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have hval : (Char.ofNat b.toNat).val.toNat = b.toNat := char_ofNat_toNat_ascii hb
  have hle : (Char.ofNat b.toNat).val.toNat ≤ 0x7f := by omega
  unfold String.utf8EncodeChar
  rw [if_pos hle, hval, UInt8.ofNat_toNat]

private theorem toByteArray_loop_data :
    ∀ (bs : List UInt8) (acc : ByteArray),
    (List.toByteArray.loop bs acc).data.toList = acc.data.toList ++ bs
  | [], acc => by simp [List.toByteArray.loop]
  | b :: rest, acc => by
    simp only [List.toByteArray.loop]
    rw [toByteArray_loop_data rest (acc.push b)]
    have hpush : (acc.push b).data.toList = acc.data.toList ++ [b] := by
      cases acc with | mk arr => simp [ByteArray.push]
    rw [hpush, List.append_assoc]
    rfl

private theorem utf8Encode_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    ((bs.map (fun b => Char.ofNat b.toNat)).utf8Encode).data.toList = bs := by
  have hflat : (bs.map (fun b => Char.ofNat b.toNat)).flatMap String.utf8EncodeChar = bs := by
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [utf8EncodeChar_ascii b (h b (List.mem_cons_self ..)),
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl
  unfold List.utf8Encode
  rw [hflat]
  unfold List.toByteArray
  rw [toByteArray_loop_data]
  rfl

private theorem string_toList_of_ascii_bytes (s : String)
    (h : ∀ b ∈ s.bytes.data.toList, b.toNat < 128) :
    s.toList = s.bytes.data.toList.map (fun b => Char.ofNat b.toNat) := by
  let bs := s.bytes.data.toList
  let cs := bs.map (fun b => Char.ofNat b.toNat)
  have hdata : (String.ofList cs).bytes.data.toList = s.bytes.data.toList := by
    rw [String.bytes_ofList, utf8Encode_ascii bs h]
  have hbytes : (String.ofList cs).bytes = s.bytes := by
    cases h1 : (String.ofList cs).bytes with
    | mk a1 =>
      cases h2 : s.bytes with
      | mk a2 =>
        cases a1 with
        | mk l1 =>
          cases a2 with
          | mk l2 =>
            simp only [h1, h2] at hdata
            subst hdata; rfl
  have heq : String.ofList cs = s := by
    cases h1 : String.ofList cs with
    | ofByteArray b1 v1 =>
      cases s with
      | ofByteArray b2 v2 =>
        simp only [h1] at hbytes
        subst hbytes
        rfl
  calc s.toList = (String.ofList cs).toList := by rw [heq]
    _ = cs := String.toList_ofList

private theorem isIdStart_fin128 :
    (List.range 128).all (fun n => !isIdStartN n || Parse.isIdStart (Char.ofNat n)) = true := by decide

private theorem isIdChar_fin128 :
    (List.range 128).all (fun n => !isIdCharN n || Parse.isIdChar (Char.ofNat n)) = true := by decide

private theorem parse_isIdStart_of_nat {n : Nat} (h : isIdStartN n = true) :
    Parse.isIdStart (Char.ofNat n) = true := by
  have hlt := isIdStartN_lt128 h
  have h1 := List.all_eq_true.mp isIdStart_fin128 n (List.mem_range.mpr hlt)
  simpa [h] using h1

private theorem parse_isIdChar_of_nat {n : Nat} (h : isIdCharN n = true) :
    Parse.isIdChar (Char.ofNat n) = true := by
  have hlt := isIdCharN_lt128 h
  have h1 := List.all_eq_true.mp isIdChar_fin128 n (List.mem_range.mpr hlt)
  simpa [h] using h1

private theorem reservedKeySet_all_present :
    reservedIdents.all (fun s => (reservedKeySet.get (strKey s)).isSome) = true := by decide

private theorem reservedIdents_no_upper_except_N :
    reservedIdents.all (fun s =>
      match s.bytes.data.toList with
      | [] => false
      | b :: _ => !(Nat.ble 65 b.toNat && Nat.ble b.toNat 90 && !Nat.beq b.toNat 78)) = true := by decide

theorem identFastOk_sound {s : String} (h : identFastOk s = true) : identOk s = true := by
  unfold identFastOk at h
  cases hbs : s.bytes.data.toList with
  | nil => simp [hbs] at h
  | cons b bs =>
    simp only [hbs, Bool.and_eq_true] at h
    obtain ⟨⟨hstart, hrest⟩, hnotres⟩ := h
    rw [List.all_eq_true] at hrest
    have hascii : ∀ x ∈ s.bytes.data.toList, x.toNat < 128 := by
      rw [hbs]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact isIdStartN_lt128 hstart
      · exact isIdCharN_lt128 (hrest x hx)
    have htl := string_toList_of_ascii_bytes s hascii
    rw [hbs] at htl
    have hnotMem : reservedIdents.contains s = false := by
      cases hc : reservedIdents.contains s with
      | false => rfl
      | true =>
        have hmem : s ∈ reservedIdents := List.contains_iff_mem.mp hc
        by_cases hup : (Nat.ble 65 b.toNat = true ∧ Nat.ble b.toNat 90 = true) ∧ (!Nat.beq b.toNat 78) = true
        · have hno := List.all_eq_true.mp reservedIdents_no_upper_except_N s hmem
          rw [hbs] at hno; dsimp only at hno
          have hupB : (Nat.ble 65 b.toNat && Nat.ble b.toNat 90 && !Nat.beq b.toNat 78) = true := by
            simp only [Bool.and_eq_true]; exact hup
          rw [hupB] at hno; cases hno
        · rw [if_neg hup] at hnotres
          have hpres := List.all_eq_true.mp reservedKeySet_all_present s hmem
          simp only [strKey, hbs] at hpres
          cases hg : reservedKeySet.get (bytesToNatRev (b :: bs)) with
          | none => simp [hg] at hpres
          | some _ => simp [hg] at hnotres
    unfold identOk
    rw [htl]
    simp only [List.map_cons, Bool.and_eq_true, hnotMem, Bool.not_false, and_true]
    refine ⟨parse_isIdStart_of_nat hstart, List.all_eq_true.mpr fun c hc => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact parse_isIdChar_of_nat (hrest x hx)

/-! ### Fast `PrintableOkFast` leveraging `p.wf = true` -/

def tyIdentsFast (skeys : NatMap Unit) : Ty → Bool
  | .scalar _ => true
  | .strct n => (skeys.get (strKey n)).isSome || identFastOk n
  | .arr t _ => tyIdentsFast skeys t
  | .ptr t => tyIdentsFast skeys t
  | .span => true

def valTyIdentsFast (skeys : NatMap Unit) : ValTy → Bool
  | .scalar _ => true
  | .ptr t => tyIdentsFast skeys t
  | .cptr t => tyIdentsFast skeys t
  | .span => true

def lvalNoShadow (scope : List Ident) : LVal → Bool
  | .var _ => true
  | .glob g => !scope.contains g
  | .deref _ => true
  | .fld l _ => lvalNoShadow scope l
  | .idx l _ => lvalNoShadow scope l

/-- Pure structural expression check (plus `tyIdentsFast` on `.null` and optional global shadow check). -/
def exprFastOk (skeys : NatMap Unit) (checkGlob : Bool) (scope : List Ident) (expKnown : Bool) : Expr → Bool
  | .lit (.u8 _) => expKnown
  | .lit _ => true
  | .null t => expKnown && tyIdentsFast skeys t
  | .rd l => !checkGlob || lvalNoShadow scope l
  | .addr l => !checkGlob || lvalNoShadow scope l
  | .un .lnot e => exprFastOk skeys checkGlob scope true e
  | .un .isNeg e => exprFastOk skeys checkGlob scope true e
  | .un .bnot e => exprFastOk skeys checkGlob scope expKnown e
  | .bin o a b =>
    if o == .land || o == .lor || Parse.isSignedBin o then
      exprFastOk skeys checkGlob scope true a && exprFastOk skeys checkGlob scope true b
    else
      let hintKnown := !Parse.isCmp o && expKnown
      if exprFlex a && !exprFlex b then
        exprFastOk skeys checkGlob scope hintKnown b && exprFastOk skeys checkGlob scope true a
      else
        exprFastOk skeys checkGlob scope hintKnown a && exprFastOk skeys checkGlob scope true b
  | .cast .u8 (.bin o a b) =>
    (if Print.arithOp o then
      !(if exprFlex a && !exprFlex b then canReadAsU8 b else canReadAsU8 a)
     else true) &&
    exprFastOk skeys checkGlob scope false (.bin o a b)
  | .cast .u8 (.un .bnot e) =>
    !canReadAsU8 e && exprFastOk skeys checkGlob scope false (.un .bnot e)
  | .cast _ e => exprFastOk skeys checkGlob scope false e
  | .cond c a b =>
    exprFastOk skeys checkGlob scope true c &&
    if exprFlex a && !exprFlex b then
      exprFastOk skeys checkGlob scope expKnown b && exprFastOk skeys checkGlob scope true a
    else
      exprFastOk skeys checkGlob scope expKnown a && exprFastOk skeys checkGlob scope true b
  | .spanOf l o n =>
    (!checkGlob || lvalNoShadow scope l) &&
    exprFastOk skeys checkGlob scope true o && exprFastOk skeys checkGlob scope true n
  | .spanLen e => exprFastOk skeys checkGlob scope true e
  | .spanAt e i => exprFastOk skeys checkGlob scope true e && exprFastOk skeys checkGlob scope true i
  | .spanSub e o n =>
    exprFastOk skeys checkGlob scope true e &&
    exprFastOk skeys checkGlob scope true o && exprFastOk skeys checkGlob scope true n

def stmtFastOk (skeys : NatMap Unit) (checkGlob : Bool) (scope : List Ident) : Stmt → Bool
  | .skip => true
  | .assign l e => (!checkGlob || lvalNoShadow scope l) && exprFastOk skeys checkGlob scope true e
  | .seq (.seq _ _) _ => false
  | .seq a b => stmtFastOk skeys checkGlob scope a && stmtFastOk skeys checkGlob scope b
  | .cond c a b =>
    exprFastOk skeys checkGlob scope true c &&
    stmtFastOk skeys checkGlob scope a && stmtFastOk skeys checkGlob scope b
  | .forN _ _ body => stmtFastOk skeys checkGlob scope body
  | .forW _ _ g body =>
    exprFastOk skeys checkGlob scope true g && stmtFastOk skeys checkGlob scope body
  | .call _ _ args => args.all (exprFastOk skeys checkGlob scope true)
  | .host _ _ args => args.all (exprFastOk skeys checkGlob scope true)
  | .ret none => true
  | .ret (some e) => exprFastOk skeys checkGlob scope true e
  | .trap _ => true
  | .alloc _ (.arr e _) (some _) => noArrTy e
  | .alloc _ (.arr _ _) none => false
  | .alloc _ t none => noArrTy t
  | .alloc _ _ (some _) => false
  | .free _ (.arr _ _) => true
  | .free _ t => noArrTy t

/-- Fast O(N) printability checker (with `identFastOk` checked only on declarations
and deduplicated across function parameters/locals via `NatMap`). -/
def PrintableOkFast (p : Program) : Bool :=
  let skeys := buildUnitSet (p.structs.map StructDef.name) .leaf
  let gkeys := buildUnitSet (p.globals.map GlobalDef.name ++ p.ro.map GlobalDef.name) .leaf
  let hkeys := buildUnitSet (p.hosts.map HostDecl.name) .leaf
  p.structs.all (fun sd => identFastOk sd.name && sd.fields.all (fun fv => identFastOk fv.1 && tyIdentsFast skeys fv.2)) &&
  p.consts.all (fun c => identFastOk c.name) &&
  p.globals.all (fun g => identFastOk g.name && tyIdentsFast skeys g.ty) &&
  p.ro.all (fun g => identFastOk g.name && tyIdentsFast skeys g.ty) &&
  p.hosts.all (fun h => identFastOk h.name) &&
  p.funs.all (fun fd =>
    (hkeys.get (strKey fd.name)).isNone &&
    identFastOk fd.name &&
    fd.params.all (fun pr => identFastOk pr.1 && valTyIdentsFast skeys pr.2) &&
    (match fd.ret with | none => true | some vt => valTyIdentsFast skeys vt) &&
    fd.locals.all (fun ld => identFastOk ld.name && valTyIdentsFast skeys ld.ty) &&
    let shadows :=
      fd.params.any (fun pr => (gkeys.get (strKey pr.1)).isSome) ||
      fd.locals.any (fun ld => (gkeys.get (strKey ld.name)).isSome)
    let scope := if shadows then fd.params.map Prod.fst ++ fd.locals.map LocalDef.name else []
    fd.locals.all (fun ld => exprFastOk skeys shadows scope true ld.init) &&
    stmtFastOk skeys shadows scope fd.body)

/-! ### Soundness of `PrintableOkFast` -/

private theorem buildUnitSet_sound :
    ∀ {xs : List String} {m : NatMap Unit},
    m.BST →
    (buildUnitSet xs m).BST ∧
    ∀ s, ((buildUnitSet xs m).get (strKey s)).isSome = ((m.get (strKey s)).isSome || xs.contains s)
  | [], m, hB => ⟨hB, fun s => by simp [buildUnitSet]⟩
  | a :: rest, m, hB => by
    obtain ⟨hB1, hm1Get⟩ := NatMap.insertKeep_spec (x := strKey a) (v := ()) hB
    obtain ⟨hB', hGet⟩ := buildUnitSet_sound (xs := rest) hB1
    refine ⟨hB', fun s => ?_⟩
    simp only [buildUnitSet, List.contains_cons]
    rw [hGet s, hm1Get (strKey s)]
    cases m.get (strKey s) with
    | some _ => simp
    | none =>
      by_cases hs : s = a
      · subst hs; simp
      · have hne : strKey s ≠ strKey a := fun e => hs (strKey_inj e)
        have hbn : (s == a) = false := beq_eq_false_iff_ne.mpr hs
        simp [hne, hbn]

private theorem tyIdentsFast_sound {skeys : NatMap Unit}
    (hs : ∀ n, (skeys.get (strKey n)).isSome = true → identOk n = true) :
    ∀ {t : Ty}, tyIdentsFast skeys t = true → tyIdentsOk t = true := by
  intro t
  induction t with
  | scalar _ | span => intro _; rfl
  | strct n =>
    intro h
    simp only [tyIdentsFast, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact hs n h1
    · exact identFastOk_sound h2
  | arr t _ ih | ptr t ih => exact ih

private theorem valTyIdentsFast_sound {skeys : NatMap Unit}
    (hs : ∀ n, (skeys.get (strKey n)).isSome = true → identOk n = true) :
    ∀ {vt : ValTy}, valTyIdentsFast skeys vt = true → valTyIdentsOk vt = true
  | .scalar _, _ => rfl
  | .span, _ => rfl
  | .ptr t, h => tyIdentsFast_sound hs h
  | .cptr t, h => tyIdentsFast_sound hs h

private theorem tyIdentsOk_of_allStructs_in {structs : List StructDef} {errMsg : Ident → String}
    (hstructs : ∀ sd ∈ structs, identOk sd.name = true) :
    ∀ {t : Ty},
    ((Ty.allStructs t).flatMap (fun n => if (structs.map StructDef.name).contains n then [] else [errMsg n])) = [] →
    tyIdentsOk t = true := by
  intro t
  induction t with
  | scalar _ | span => intro _; rfl
  | strct n =>
    intro h
    simp only [Ty.allStructs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    cases hc : (structs.map StructDef.name).contains n with
    | false => rw [hc] at h; cases h
    | true =>
      obtain ⟨sd, hsd, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      exact hstructs sd hsd
  | arr t _ ih | ptr t ih => exact ih

private theorem lvalPrintableOk_of_infer {c : Wf.Ctx} {scope : List Ident}
    (hloc : ∀ lv ∈ c.locals, identOk lv.1 = true)
    (hglob : ∀ g ∈ c.globals, identOk g.name = true)
    (hro : ∀ g ∈ c.ro, identOk g.name = true)
    (hfld : ∀ sd ∈ c.structs, ∀ fv ∈ sd.fields, identOk fv.1 = true)
    (hshadow : ∀ g, (c.global? g).isSome = true → scope.contains g = false → True)
    {checkGlob : Bool} {scopeChk : List Ident}
    (hglobOk : ∀ l, (!checkGlob || lvalNoShadow scopeChk l) = true →
      ∀ g, l = .glob g → (c.global? g).isSome = true → scope.contains g = false) :
    ∀ {l : LVal}, (Wf.inferLVal c l).isSome = true →
    (!checkGlob || lvalNoShadow scopeChk l) = true →
    lvalPrintableOk scope l = true
  | .var x, hinf, _ => by
    simp only [Wf.inferLVal, Wf.Ctx.local?, Option.isSome_map] at hinf
    cases hf : c.locals.find? (fun lv => lv.1 == x) with
    | none => simp [hf] at hinf
    | some lv =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
      subst heq; exact hloc lv hmem
  | .glob g, hinf, hns => by
    simp only [Wf.inferLVal, Option.isSome_map] at hinf
    have hnot : scope.contains g = false := hglobOk (.glob g) hns g rfl hinf
    have hid : identOk g = true := by
      unfold Wf.Ctx.global? at hinf
      cases hg : c.globals.find? (fun d => d.name == g) with
      | some d =>
        have heq : d.name = g := find?_key_eq (f := GlobalDef.name) hg
        subst heq; exact hglob d (List.mem_of_find?_eq_some hg)
      | none =>
        rw [hg] at hinf; dsimp only at hinf
        cases hr : c.ro.find? (fun d => d.name == g) with
        | none => rw [hr] at hinf; cases hinf
        | some d =>
          have heq : d.name = g := find?_key_eq (f := GlobalDef.name) hr
          subst heq; exact hro d (List.mem_of_find?_eq_some hr)
    simp only [lvalPrintableOk, hid, hnot, Bool.not_false, Bool.and_self]
  | .deref p, hinf, _ => by
    simp only [Wf.inferLVal, Wf.Ctx.local?] at hinf
    cases hf : c.locals.find? (fun lv => lv.1 == p) with
    | none => simp [hf] at hinf
    | some lv =>
      have heq : lv.1 = p := find?_key_eq (f := Prod.fst) hf
      subst heq; exact hloc lv (List.mem_of_find?_eq_some hf)
  | .fld l f, hinf, hns => by
    simp only [Wf.inferLVal] at hinf
    cases hl : Wf.inferLVal c l with
    | none => simp [hl] at hinf
    | some t =>
      cases t with
      | strct sn =>
        simp only [hl, Wf.Ctx.field?, Wf.Ctx.struct?, bind, Option.bind, pure] at hinf
        cases hs : c.structs.find? (fun sd => sd.name == sn) with
        | none => simp [hs] at hinf
        | some sd =>
          rw [hs] at hinf
          cases hf : sd.fields.find? (fun fv => fv.1 == f) with
          | none => simp [hf] at hinf
          | some fv =>
            have hfeq : fv.1 = f := find?_key_eq (f := Prod.fst) hf
            have hfid : identOk f = true := hfeq ▸ hfld sd (List.mem_of_find?_eq_some hs) fv (List.mem_of_find?_eq_some hf)
            have hlOk := lvalPrintableOk_of_infer hloc hglob hro hfld hshadow hglobOk (l := l)
              (by simp [hl]) (by cases checkGlob <;> simpa [lvalNoShadow] using hns)
            simp [lvalPrintableOk, hlOk, hfid]
      | _ => simp [hl] at hinf
  | .idx l i, hinf, hns => by
    simp only [Wf.inferLVal] at hinf
    cases hix : Wf.indexOk c i with
    | false => simp [hix] at hinf
    | true =>
      simp only [hix, ↓reduceIte] at hinf
      cases hl : Wf.inferLVal c l with
      | none => simp [hl] at hinf
      | some t =>
        have hlOk := lvalPrintableOk_of_infer hloc hglob hro hfld hshadow hglobOk (l := l)
          (by simp [hl]) (by cases checkGlob <;> simpa [lvalNoShadow] using hns)
        have hiOk : indexOkP i = true := by
          cases i with
          | lit _ => rfl
          | var x =>
            simp only [Wf.indexOk, Wf.Ctx.local?, beq_iff_eq] at hix
            cases hf : c.locals.find? (fun lv => lv.1 == x) with
            | none => simp [hf] at hix
            | some lv =>
              have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
              subst heq; exact hloc lv (List.mem_of_find?_eq_some hf)
        simp [lvalPrintableOk, hlOk, hiOk]

private theorem inferExpr_isSome_sub {c : Wf.Ctx} {e : Expr} :
    (Wf.inferExpr c e).isSome = true →
    match e with
    | .rd l => (Wf.inferLVal c l).isSome = true
    | .addr l => (Wf.inferLVal c l).isSome = true
    | .un _ a => (Wf.inferExpr c a).isSome = true
    | .bin _ a b => (Wf.inferExpr c a).isSome = true ∧ (Wf.inferExpr c b).isSome = true
    | .cast _ a => (Wf.inferExpr c a).isSome = true
    | .cond cc a b => (Wf.inferExpr c cc).isSome = true ∧ (Wf.inferExpr c a).isSome = true ∧ (Wf.inferExpr c b).isSome = true
    | .spanOf l o n => (Wf.inferLVal c l).isSome = true ∧ (Wf.inferExpr c o).isSome = true ∧ (Wf.inferExpr c n).isSome = true
    | .spanLen a => (Wf.inferExpr c a).isSome = true
    | .spanAt a b => (Wf.inferExpr c a).isSome = true ∧ (Wf.inferExpr c b).isSome = true
    | .spanSub a o n => (Wf.inferExpr c a).isSome = true ∧ (Wf.inferExpr c o).isSome = true ∧ (Wf.inferExpr c n).isSome = true
    | _ => True := by
  intro h
  cases e with
  | lit _ | null _ => trivial
  | rd l =>
    simp only [Wf.inferExpr] at h
    cases hl : Wf.inferLVal c l <;> simp [hl] at h ⊢
  | addr l =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hl : Wf.inferLVal c l <;> simp [hl] at h ⊢
  | un o a =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> simp [ha] at h ⊢
  | bin o a b =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> cases hb : Wf.inferExpr c b <;> simp [ha, hb] at h ⊢
  | cast t a =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> simp [ha] at h ⊢
  | cond cc a b =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hc : Wf.inferExpr c cc <;> cases ha : Wf.inferExpr c a <;> cases hb : Wf.inferExpr c b <;> simp [hc, ha, hb] at h ⊢
  | spanOf l o n =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases hl : Wf.inferLVal c l <;> cases ho : Wf.inferExpr c o <;> cases hn : Wf.inferExpr c n <;> simp [hl, ho, hn] at h ⊢
  | spanLen a =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> simp [ha] at h ⊢
  | spanAt a b =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> cases hb : Wf.inferExpr c b <;> simp [ha, hb] at h ⊢
  | spanSub a o n =>
    simp only [Wf.inferExpr, bind, Option.bind] at h
    cases ha : Wf.inferExpr c a <;> cases ho : Wf.inferExpr c o <;> cases hn : Wf.inferExpr c n <;> simp [ha, ho, hn] at h ⊢

private theorem exprFastOk_sound {c : Wf.Ctx} {skeys : NatMap Unit} {scope scopeChk : List Ident}
    {checkGlob : Bool}
    (hskeys : ∀ n, (skeys.get (strKey n)).isSome = true → identOk n = true)
    (hlval : ∀ l, (Wf.inferLVal c l).isSome = true →
      (!checkGlob || lvalNoShadow scopeChk l) = true → lvalPrintableOk scope l = true) :
    ∀ {e : Expr} {expKnown : Bool},
    (Wf.inferExpr c e).isSome = true →
    exprFastOk skeys checkGlob scopeChk expKnown e = true →
    exprPrintableOk scope expKnown e = true := by
  intro e
  induction e with
  | lit l => intro expKnown _ h; cases l <;> simpa [exprFastOk, exprPrintableOk] using h
  | null t =>
    intro expKnown _ h
    simp only [exprFastOk, Bool.and_eq_true] at h
    simp [exprPrintableOk, h.1, tyIdentsFast_sound hskeys h.2]
  | rd l => intro _ hinf h; exact hlval l (inferExpr_isSome_sub hinf) h
  | addr l => intro _ hinf h; exact hlval l (inferExpr_isSome_sub hinf) h
  | un u e ihe =>
    intro expKnown hinf h
    cases u <;> exact ihe (inferExpr_isSome_sub hinf) h
  | bin o a b iha ihb =>
    intro expKnown hinf h
    obtain ⟨ha, hb⟩ := inferExpr_isSome_sub hinf
    simp only [exprFastOk, exprPrintableOk] at h ⊢
    by_cases h1 : (o == .land || o == .lor || Parse.isSignedBin o) = true
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨iha ha h.1, ihb hb h.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (exprFlex a && !exprFlex b) = true
      · simp only [h2, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨ihb hb h.1, iha ha h.2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨iha ha h.1, ihb hb h.2⟩
  | cast s e ihe =>
    intro expKnown hinf h
    have he := inferExpr_isSome_sub hinf
    cases s with
    | u8 =>
      cases e with
      | bin o a b =>
        rw [exprFastOk, Bool.and_eq_true] at h
        rw [exprPrintableOk, Bool.and_eq_true]
        exact ⟨h.1, ihe he h.2⟩
      | un u a =>
        cases u with
        | bnot =>
          rw [exprFastOk, Bool.and_eq_true] at h
          rw [exprPrintableOk, Bool.and_eq_true]
          exact ⟨h.1, @ihe false he h.2⟩
        | lnot | isNeg => exact @ihe false he h
      | lit _ | null _ | rd _ | addr _ | cast _ _ | cond _ _ _ | spanOf _ _ _ | spanLen _ | spanAt _ _ | spanSub _ _ _ =>
        exact @ihe false he h
    | u32 | u64 | bool => exact @ihe false he h
  | cond cc a b ihc iha ihb =>
    intro expKnown hinf h
    obtain ⟨hc, ha, hb⟩ := inferExpr_isSome_sub hinf
    simp only [exprFastOk, exprPrintableOk, Bool.and_eq_true] at h ⊢
    obtain ⟨hcF, hbr⟩ := h
    refine ⟨ihc hc hcF, ?_⟩
    by_cases h2 : exprFlex a = true ∧ (!exprFlex b) = true
    · rw [if_pos h2, Bool.and_eq_true] at hbr ⊢
      exact ⟨ihb hb hbr.1, iha ha hbr.2⟩
    · rw [if_neg h2, Bool.and_eq_true] at hbr ⊢
      exact ⟨iha ha hbr.1, ihb hb hbr.2⟩
  | spanOf l o n iho ihn =>
    intro expKnown hinf h
    obtain ⟨hl, ho, hn⟩ := inferExpr_isSome_sub hinf
    simp only [exprFastOk, exprPrintableOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hlval l hl h.1.1, iho ho h.1.2⟩, ihn hn h.2⟩
  | spanLen e ihe =>
    intro expKnown hinf h
    exact ihe (inferExpr_isSome_sub hinf) h
  | spanAt e i ihe ihi =>
    intro expKnown hinf h
    obtain ⟨he, hi⟩ := inferExpr_isSome_sub hinf
    simp only [exprFastOk, exprPrintableOk, Bool.and_eq_true] at h ⊢
    exact ⟨ihe he h.1, ihi hi h.2⟩
  | spanSub e o n ihe iho ihn =>
    intro expKnown hinf h
    obtain ⟨he, ho, hn⟩ := inferExpr_isSome_sub hinf
    simp only [exprFastOk, exprPrintableOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihe he h.1.1, iho ho h.1.2⟩, ihn hn h.2⟩

private theorem stmtFastOk_sound {c : Wf.Ctx} {ret : Option ValTy} {skeys : NatMap Unit}
    {scope scopeChk : List Ident} {checkGlob : Bool}
    (hskeys : ∀ n, (skeys.get (strKey n)).isSome = true → identOk n = true)
    (hstructs : ∀ sd ∈ c.structs, identOk sd.name = true)
    (hloc : ∀ lv ∈ c.locals, identOk lv.1 = true ∧ valTyIdentsOk lv.2 = true)
    (hfuns : ∀ fd ∈ c.funs, identOk fd.name = true)
    (hhosts : ∀ hd ∈ c.hosts, identOk hd.name = true)
    (hlval : ∀ l, (Wf.inferLVal c l).isSome = true →
      (!checkGlob || lvalNoShadow scopeChk l) = true → lvalPrintableOk scope l = true) :
    ∀ {s : Stmt},
    Wf.checkStmt c ret s = [] →
    stmtFastOk skeys checkGlob scopeChk s = true →
    stmtPrintableOk scope s = true := by
  intro s
  induction s with
  | skip => intro _ _; rfl
  | assign l e =>
    intro hwf h
    simp only [stmtFastOk, Bool.and_eq_true] at h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    cases hl : Wf.inferLVal c l with
    | none => simp [hl] at hwf
    | some tl =>
      cases he : Wf.inferExpr c e with
      | none => simp [hl, he] at hwf
      | some te =>
        simp only [stmtPrintableOk, Bool.and_eq_true]
        exact ⟨hlval l (by simp [hl]) h.1, exprFastOk_sound hskeys hlval (by simp [he]) h.2⟩
  | seq a b iha ihb =>
    intro hwf h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    cases a with
    | seq _ _ => rw [stmtFastOk] at h; cases h
    | skip | assign _ _ | cond _ _ _ | forN _ _ _ | forW _ _ _ _ | call _ _ _ | host _ _ _ | ret _ | trap _ | alloc _ _ _ | free _ _ =>
      dsimp only [stmtFastOk] at h
      rw [Bool.and_eq_true] at h
      dsimp only [stmtPrintableOk]
      rw [Bool.and_eq_true]
      exact ⟨iha hwf.1 h.1, ihb hwf.2 h.2⟩
  | cond cc a b iha ihb =>
    intro hwf h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    obtain ⟨⟨⟨_, hce⟩, hwa⟩, hwb⟩ := hwf
    have hcInf : (Wf.inferExpr c cc).isSome = true := by
      cases hq : (Wf.inferExpr c cc == some (Ty.scalar .bool)) with
      | false => simp [hq] at hce
      | true => rw [beq_iff_eq] at hq; simp [hq]
    simp only [stmtFastOk, stmtPrintableOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprFastOk_sound hskeys hlval hcInf h.1.1, iha hwa h.1.2⟩, ihb hwb h.2⟩
  | forN x b body ihb =>
    intro hwf h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    obtain ⟨⟨⟨⟨hx, hidx⟩, _⟩, _⟩, hwb⟩ := hwf
    have hxOk : identOk x = true := by
      cases hq : (c.local? x == some (.scalar .u32)) with
      | false => simp [hq] at hx
      | true =>
        rw [beq_iff_eq] at hq; unfold Wf.Ctx.local? at hq
        cases hf : c.locals.find? (fun lv => lv.1 == x) with
        | none => simp [hf] at hq
        | some lv =>
          have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
          exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
    have hbOk : indexOkP b = true := by
      cases hq : Wf.indexOk c b with
      | false => simp [hq] at hidx
      | true =>
        cases b with
        | lit _ => rfl
        | var y =>
          simp only [Wf.indexOk, Wf.Ctx.local?, beq_iff_eq] at hq
          cases hf : c.locals.find? (fun lv => lv.1 == y) with
          | none => simp [hf] at hq
          | some lv =>
            have heq : lv.1 = y := find?_key_eq (f := Prod.fst) hf
            exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
    simp [stmtPrintableOk, hxOk, hbOk, ihb hwb h]
  | forW x b g body ihb =>
    intro hwf h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    obtain ⟨⟨⟨⟨⟨⟨hx, hidx⟩, _⟩, _⟩, _⟩, hg⟩, hwb⟩ := hwf
    have hxOk : identOk x = true := by
      cases hq : (c.local? x == some (.scalar .u32)) with
      | false => simp [hq] at hx
      | true =>
        rw [beq_iff_eq] at hq; unfold Wf.Ctx.local? at hq
        cases hf : c.locals.find? (fun lv => lv.1 == x) with
        | none => simp [hf] at hq
        | some lv =>
          have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
          exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
    have hbOk : indexOkP b = true := by
      cases hq : Wf.indexOk c b with
      | false => simp [hq] at hidx
      | true =>
        cases b with
        | lit _ => rfl
        | var y =>
          simp only [Wf.indexOk, Wf.Ctx.local?, beq_iff_eq] at hq
          cases hf : c.locals.find? (fun lv => lv.1 == y) with
          | none => simp [hf] at hq
          | some lv =>
            have heq : lv.1 = y := find?_key_eq (f := Prod.fst) hf
            exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
    have hgInf : (Wf.inferExpr c g).isSome = true := by
      cases hq : (Wf.inferExpr c g == some (Ty.scalar .bool)) with
      | false => simp [hq] at hg
      | true => rw [beq_iff_eq] at hq; simp [hq]
    simp only [stmtFastOk, stmtPrintableOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨hxOk, hbOk⟩, exprFastOk_sound hskeys hlval hgInf h.1⟩, ihb hwb h.2⟩
  | call dst f args =>
    intro hwf h
    simp only [Wf.checkStmt] at hwf
    cases hfd : c.fun? f with
    | none => simp [hfd] at hwf
    | some fd =>
      simp only [hfd, List.append_eq_nil_iff] at hwf
      obtain ⟨⟨_, hargs⟩, hdst⟩ := hwf
      have hfOk : identOk f = true := by
        unfold Wf.Ctx.fun? at hfd
        have heq : fd.name = f := find?_key_eq (f := FunDef.name) hfd
        exact heq ▸ hfuns fd (List.mem_of_find?_eq_some hfd)
      have hdstOk : (match dst with | none => true | some x => identOk x) = true := by
        cases dst with
        | none => rfl
        | some x =>
          dsimp only at hdst ⊢
          cases hrt : fd.ret with
          | none => rw [hrt] at hdst; cases hdst
          | some rt =>
            rw [hrt] at hdst; dsimp only [Wf.Ctx.local?] at hdst
            cases hf : c.locals.find? (fun lv => lv.1 == x) with
            | none => simp [hf] at hdst
            | some lv =>
              have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
              exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
      have hlen : args.length = fd.params.length := by
        cases hq : (args.length != fd.params.length) with
        | true => simp [hq] at hargs
        | false => simpa using hq
      simp only [show (args.length != fd.params.length) = false by simp [hlen],
        Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff] at hargs
      simp only [stmtFastOk, List.all_eq_true] at h
      have hargsOk : args.all (exprPrintableOk scope true) = true := by
        rw [List.all_eq_true]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi' : i < fd.params.length := hlen ▸ hi
        have hmemZ : (args[i], fd.params[i]) ∈ List.zip args fd.params := by
          have hzlen : i < (List.zip args fd.params).length := by rw [List.length_zip]; omega
          have hzeq : (List.zip args fd.params)[i]'hzlen = (args[i], fd.params[i]) := List.getElem_zip
          rw [← hzeq]
          exact List.getElem_mem hzlen
        have hap := hargs (args[i], fd.params[i]) hmemZ
        have haInf : (Wf.inferExpr c args[i]).isSome = true := by
          cases hq : (Wf.inferExpr c args[i] == some fd.params[i].2.toTy && (!Wf.exprIsRoPtr c args[i] || fd.params[i].2.isCptr)) with
          | false => rw [hq] at hap; cases hap
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hq
            simp [hq.1]
        exact exprFastOk_sound hskeys hlval haInf (h args[i] (List.getElem_mem hi))
      cases dst with
      | none => simp [stmtPrintableOk, hfOk, hargsOk]
      | some x =>
        dsimp only at hdstOk
        simp [stmtPrintableOk, hdstOk, hfOk, hargsOk]
  | host dst f args =>
    intro hwf h
    simp only [Wf.checkStmt] at hwf
    cases hhd : c.host? f with
    | none => simp [hhd] at hwf
    | some hd =>
      simp only [hhd, List.append_eq_nil_iff] at hwf
      obtain ⟨⟨_, hargs⟩, hdst⟩ := hwf
      have hfOk : identOk f = true := by
        unfold Wf.Ctx.host? at hhd
        have heq : hd.name = f := find?_key_eq (f := HostDecl.name) hhd
        exact heq ▸ hhosts hd (List.mem_of_find?_eq_some hhd)
      have hdstOk : (match dst with | none => true | some x => identOk x) = true := by
        cases dst with
        | none => rfl
        | some x =>
          dsimp only at hdst ⊢
          cases hrt : hd.ret with
          | none => rw [hrt] at hdst; cases hdst
          | some rt =>
            rw [hrt] at hdst; dsimp only [Wf.Ctx.local?] at hdst
            cases hf : c.locals.find? (fun lv => lv.1 == x) with
            | none => simp [hf] at hdst
            | some lv =>
              have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
              exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
      have hlen : args.length = hd.params.length := by
        cases hq : (args.length != hd.params.length) with
        | true => simp [hq] at hargs
        | false => simpa using hq
      simp only [show (args.length != hd.params.length) = false by simp [hlen],
        Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff] at hargs
      simp only [stmtFastOk, List.all_eq_true] at h
      have hargsOk : args.all (exprPrintableOk scope true) = true := by
        rw [List.all_eq_true]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hi' : i < hd.params.length := hlen ▸ hi
        have hmemZ : (args[i], hd.params[i]) ∈ List.zip args hd.params := by
          have hzlen : i < (List.zip args hd.params).length := by rw [List.length_zip]; omega
          have hzeq : (List.zip args hd.params)[i]'hzlen = (args[i], hd.params[i]) := List.getElem_zip
          rw [← hzeq]
          exact List.getElem_mem hzlen
        have hap := hargs (args[i], hd.params[i]) hmemZ
        have haInf : (Wf.inferExpr c args[i]).isSome = true := by
          cases hq : (Wf.inferExpr c args[i] == some hd.params[i].toTy && (!Wf.exprIsRoPtr c args[i] || hd.params[i].isCptr)) with
          | false => rw [hq] at hap; cases hap
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hq
            simp [hq.1]
        exact exprFastOk_sound hskeys hlval haInf (h args[i] (List.getElem_mem hi))
      cases dst with
      | none => simp [stmtPrintableOk, hfOk, hargsOk]
      | some x =>
        dsimp only at hdstOk
        simp [stmtPrintableOk, hdstOk, hfOk, hargsOk]
  | ret r =>
    intro hwf h
    cases r with
    | none => rfl
    | some e =>
      simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
      obtain ⟨_, hr⟩ := hwf
      have heInf : (Wf.inferExpr c e).isSome = true := by
        cases ret with
        | none => cases Wf.inferExpr c e <;> simp at hr
        | some rt =>
          cases he : Wf.inferExpr c e with
          | none => simp [he] at hr
          | some te => simp
      exact exprFastOk_sound hskeys hlval heInf h
  | trap _ => intro _ _; rfl
  | alloc x t n =>
    intro hwf h
    simp only [Wf.checkStmt, List.append_eq_nil_iff] at hwf
    obtain ⟨⟨⟨hx, _⟩, hst⟩, hcnt⟩ := hwf
    have hxOk : identOk x = true := by
      cases hq : (c.local? x == some (.ptr t)) with
      | false => simp [hq] at hx
      | true =>
        rw [beq_iff_eq] at hq; unfold Wf.Ctx.local? at hq
        cases hf : c.locals.find? (fun lv => lv.1 == x) with
        | none => simp [hf] at hq
        | some lv =>
          have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
          exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
    have htid : tyIdentsOk t = true := tyIdentsOk_of_allStructs_in hstructs hst
    cases t with
    | arr e k =>
      cases n with
      | none => simp [stmtFastOk] at h
      | some i =>
        have hiOk : indexOkP i = true := by
          simp only at hcnt
          cases hq : Wf.indexOk c i with
          | false => simp [hq] at hcnt
          | true =>
            cases i with
            | lit _ => rfl
            | var y =>
              simp only [Wf.indexOk, Wf.Ctx.local?, beq_iff_eq] at hq
              cases hf : c.locals.find? (fun lv => lv.1 == y) with
              | none => simp [hf] at hq
              | some lv =>
                have heq : lv.1 = y := find?_key_eq (f := Prod.fst) hf
                exact heq ▸ (hloc lv (List.mem_of_find?_eq_some hf)).1
        simp only [stmtFastOk] at h
        simp only [tyIdentsOk] at htid
        simp only [stmtPrintableOk, tyNameOk, h, htid, hxOk, hiOk, Bool.and_self]
    | scalar _ | strct _ | ptr _ | span =>
      cases n with
      | some _ => simp [stmtFastOk] at h
      | none =>
        simp only [stmtFastOk] at h
        simp only [stmtPrintableOk, tyNameOk, h, htid, hxOk, Bool.and_self]
  | free x t =>
    intro hwf h
    simp only [Wf.checkStmt] at hwf
    have hlocx : c.local? x = some (.ptr t) := by
      cases hq : (c.local? x == some (.ptr t)) with
      | false => simp [hq] at hwf
      | true => exact eq_of_beq hq
    unfold Wf.Ctx.local? at hlocx
    cases hf : c.locals.find? (fun lv => lv.1 == x) with
    | none => simp [hf] at hlocx
    | some lv =>
      simp only [hf, Option.map_some, Option.some.injEq] at hlocx
      have heq : lv.1 = x := find?_key_eq (f := Prod.fst) hf
      have ⟨hxOk, hvtOk⟩ := hloc lv (List.mem_of_find?_eq_some hf)
      rw [heq] at hxOk
      rw [hlocx] at hvtOk
      cases t with
      | arr _ _ => simp [stmtPrintableOk, hxOk]
      | scalar _ | strct _ | ptr _ | span =>
        simp only [stmtFastOk] at h
        simp only [stmtPrintableOk, tyNameOk, hxOk, h, valTyIdentsOk] at hvtOk ⊢
        simp [hvtOk]

/-- **Universal soundness of `PrintableOkFast`**: for any well-formed program `p`,
passing the fast O(N) `PrintableOkFast` check implies full `PrintParseProof.PrintableOk p = true`. -/
theorem printableOk_of_fast {p : Program} (hwf : p.wf = true) (hfast : PrintableOkFast p = true) :
    PrintableOk p = true := by
  unfold PrintableOkFast at hfast
  simp only [Bool.and_eq_true] at hfast
  obtain ⟨⟨⟨⟨⟨hstructsF, hconstsF⟩, hglobsF⟩, hroF⟩, hhostsF⟩, hfunsF⟩ := hfast
  let skeys := buildUnitSet (p.structs.map StructDef.name) .leaf
  let gkeys := buildUnitSet (p.globals.map GlobalDef.name ++ p.ro.map GlobalDef.name) .leaf
  let hkeys := buildUnitSet (p.hosts.map HostDecl.name) .leaf
  have hskeysEq := (buildUnitSet_sound (xs := p.structs.map StructDef.name) (m := .leaf) trivial).2
  have hgkeysEq := (buildUnitSet_sound (xs := p.globals.map GlobalDef.name ++ p.ro.map GlobalDef.name) (m := .leaf) trivial).2
  have hhkeysEq := (buildUnitSet_sound (xs := p.hosts.map HostDecl.name) (m := .leaf) trivial).2
  rw [List.all_eq_true] at hstructsF hconstsF hglobsF hroF hhostsF hfunsF
  have hskeysOk : ∀ n, (skeys.get (strKey n)).isSome = true → identOk n = true := by
    intro n hn
    have hc : (p.structs.map StructDef.name).contains n = true := by
      simpa [skeys, NatMap.get] using (hskeysEq n).symm.trans hn
    obtain ⟨sd, hsd, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have h1 := hstructsF sd hsd
    simp only [Bool.and_eq_true] at h1
    exact identFastOk_sound h1.1
  have hstructsOk : p.structs.all (fun sd => identOk sd.name && sd.fields.all (fun fv => identOk fv.1 && tyIdentsOk fv.2)) = true := by
    rw [List.all_eq_true]
    intro sd hsd
    have h1 := hstructsF sd hsd
    simp only [Bool.and_eq_true, List.all_eq_true] at h1 ⊢
    refine ⟨identFastOk_sound h1.1, fun fv hfv => ?_⟩
    have h2 := h1.2 fv hfv
    simp only [Bool.and_eq_true] at h2
    exact ⟨identFastOk_sound h2.1, tyIdentsFast_sound hskeysOk h2.2⟩
  have hconstsOk : p.consts.all (fun c => identOk c.name) = true :=
    List.all_eq_true.mpr fun c hc => identFastOk_sound (hconstsF c hc)
  have hglobsOk : p.globals.all (fun g => identOk g.name && tyIdentsOk g.ty) = true := by
    rw [List.all_eq_true]
    intro g hg
    have h1 := hglobsF g hg
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨identFastOk_sound h1.1, tyIdentsFast_sound hskeysOk h1.2⟩
  have hroOk : p.ro.all (fun g => identOk g.name && tyIdentsOk g.ty) = true := by
    rw [List.all_eq_true]
    intro g hg
    have h1 := hroF g hg
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨identFastOk_sound h1.1, tyIdentsFast_sound hskeysOk h1.2⟩
  have hhostsId : ∀ h ∈ p.hosts, identOk h.name = true :=
    fun h hh => identFastOk_sound (hhostsF h hh)
  have hstructsId : ∀ sd ∈ p.structs, identOk sd.name = true := fun sd hsd => by
    have h1 := List.all_eq_true.mp hstructsOk sd hsd
    simp only [Bool.and_eq_true] at h1; exact h1.1
  have hfldsId : ∀ sd ∈ p.structs, ∀ fv ∈ sd.fields, identOk fv.1 = true := fun sd hsd fv hfv => by
    have h1 := List.all_eq_true.mp hstructsOk sd hsd
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    exact (h1.2 fv hfv).1
  have hglobsId : ∀ g ∈ p.globals, identOk g.name = true := fun g hg =>
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hglobsOk g hg)).1
  have hroId : ∀ g ∈ p.ro, identOk g.name = true := fun g hg =>
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hroOk g hg)).1
  have hfunsId : ∀ fd ∈ p.funs, identOk fd.name = true := fun fd hfd => by
    have h1 := hfunsF fd hfd
    simp only [Bool.and_eq_true] at h1
    exact identFastOk_sound h1.1.1.1.1.2
  -- Unpack Wf.check on every function
  have hchkNil : Wf.check p = [] := by
    unfold Program.wf at hwf; exact List.isEmpty_iff.mp hwf
  unfold Wf.check at hchkNil
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hchkNil
  have hwfFuns := hchkNil.2
  have hfunsOk : p.funs.all (fun fd => !p.hosts.any (·.name == fd.name) && funPrintableOk fd) = true := by
    rw [List.all_eq_true]
    intro fd hfd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    have hmemZ : (p.funs[i], i) ∈ p.funs.zipIdx := by
      have : p.funs.zipIdx[i]'(by simp [hi]) = (p.funs[i], i) := by simp
      rw [← this]; exact List.getElem_mem _
    have hwfFd := hwfFuns (p.funs[i], i) hmemZ
    dsimp only at hwfFd
    unfold Wf.checkFun at hwfFd
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hwfFd
    obtain ⟨⟨⟨_, hwfInits⟩, hwfBody⟩, _⟩ := hwfFd
    have hf1 := hfunsF p.funs[i] (List.getElem_mem hi)
    simp only [Bool.and_eq_true] at hf1
    obtain ⟨⟨⟨⟨⟨hnoHost, hfdName⟩, hparamsF⟩, hretF⟩, hlocDeclsF⟩, hlocInitsF, hbodyF⟩ := hf1
    rw [List.all_eq_true] at hparamsF hlocDeclsF hlocInitsF
    have hnoHost' : (!p.hosts.any (·.name == p.funs[i].name)) = true := by
      simp only [Bool.not_eq_true', List.any_eq_false]
      intro hd hhd
      have hnone : (hkeys.get (strKey p.funs[i].name)).isSome = false := by
        change (hkeys.get (strKey p.funs[i].name)).isNone = true at hnoHost
        cases hq : hkeys.get (strKey p.funs[i].name) with
        | none => rfl
        | some _ => rw [hq] at hnoHost; cases hnoHost
      have hnc : (p.hosts.map HostDecl.name).contains p.funs[i].name = false := by
        simpa [hkeys, NatMap.get] using (hhkeysEq p.funs[i].name).symm.trans hnone
      have hnotMem : p.funs[i].name ∉ p.hosts.map HostDecl.name := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnc; cases hnc
      intro hq
      have heq : hd.name = p.funs[i].name := eq_of_beq hq
      exact hnotMem (heq ▸ List.mem_map_of_mem hhd)
    have hparamsOk : p.funs[i].params.all (fun pr => identOk pr.1 && valTyIdentsOk pr.2) = true := by
      rw [List.all_eq_true]
      intro pr hpr
      have h1 := hparamsF pr hpr
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨identFastOk_sound h1.1, valTyIdentsFast_sound hskeysOk h1.2⟩
    have hretOk : (match p.funs[i].ret with | none => true | some vt => valTyIdentsOk vt) = true := by
      cases hr : p.funs[i].ret with
      | none => rfl
      | some vt => simp only [hr] at hretF; exact valTyIdentsFast_sound hskeysOk hretF
    have hlocDeclsOk : ∀ ld ∈ p.funs[i].locals, identOk ld.name = true ∧ valTyIdentsOk ld.ty = true := by
      intro ld hld
      have h1 := hlocDeclsF ld hld
      simp only [Bool.and_eq_true] at h1
      exact ⟨identFastOk_sound h1.1, valTyIdentsFast_sound hskeysOk h1.2⟩
    let scope := p.funs[i].params.map Prod.fst ++ p.funs[i].locals.map LocalDef.name
    let shadows :=
      p.funs[i].params.any (fun pr => (gkeys.get (strKey pr.1)).isSome) ||
      p.funs[i].locals.any (fun ld => (gkeys.get (strKey ld.name)).isSome)
    let scopeChk := if shadows then scope else []
    have hglobNoShadow : ∀ (c : Wf.Ctx),
        c.globals = p.globals → c.ro = p.ro →
        ∀ l, (!shadows || lvalNoShadow scopeChk l) = true →
        ∀ g, l = .glob g → (c.global? g).isSome = true → scope.contains g = false := by
      intro c hcg hcr l hns g hlg hgis
      subst hlg
      by_cases hsh : shadows = true
      · simp only [hsh, Bool.not_true, Bool.false_or, lvalNoShadow, Bool.not_eq_true', scopeChk, ↓reduceIte] at hns
        exact hns
      · have hshF : shadows = false := Bool.eq_false_iff.mpr hsh
        simp only [shadows, Bool.or_eq_false_iff, List.any_eq_false] at hshF
        have hgin : (gkeys.get (strKey g)).isSome = true := by
          have hgmem : g ∈ p.globals.map GlobalDef.name ++ p.ro.map GlobalDef.name := by
            unfold Wf.Ctx.global? at hgis
            rw [hcg, hcr] at hgis
            cases hg1 : p.globals.find? (fun d => d.name == g) with
            | some d =>
              have heq : d.name = g := find?_key_eq (f := GlobalDef.name) hg1
              exact List.mem_append_left _ (heq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hg1))
            | none =>
              rw [hg1] at hgis
              cases hg2 : p.ro.find? (fun d => d.name == g) with
              | none => simp [hg2] at hgis
              | some d =>
                have heq : d.name = g := find?_key_eq (f := GlobalDef.name) hg2
                exact List.mem_append_right _ (heq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hg2))
          have h1 := hgkeysEq g
          simp only [NatMap.get, Option.isSome_none, Bool.false_or] at h1
          rw [h1]
          exact List.contains_iff_mem.mpr hgmem
        cases hc : scope.contains g with
        | false => rfl
        | true =>
          have hmem := List.contains_iff_mem.mp hc
          simp only [scope, List.mem_append] at hmem
          rcases hmem with hm | hm
          · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hm
            exact absurd hgin (hshF.1 pr hpr)
          · obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hm
            exact absurd hgin (hshF.2 ld hld)
    have hfullLocsOk : ∀ lv ∈ p.funs[i].params ++ p.funs[i].locals.map (fun l => (l.name, l.ty)),
        identOk lv.1 = true ∧ valTyIdentsOk lv.2 = true := by
      intro lv hlv
      rw [List.mem_append] at hlv
      rcases hlv with hp | hl
      · have h1 := List.all_eq_true.mp hparamsOk lv hp
        simp only [Bool.and_eq_true] at h1; exact h1
      · obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hl
        exact hlocDeclsOk ld hld
    have hlocInitsOk : p.funs[i].locals.all (fun ld => identOk ld.name && valTyIdentsOk ld.ty && exprPrintableOk scope true ld.init) = true := by
      rw [List.all_eq_true]
      intro ld hld
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hld
      have hmemZj : (p.funs[i].locals[j], j) ∈ p.funs[i].locals.zipIdx := by
        have : p.funs[i].locals.zipIdx[j]'(by simp [hj]) = (p.funs[i].locals[j], j) := by simp
        rw [← this]; exact List.getElem_mem _
      have hwfLd := hwfInits (p.funs[i].locals[j], j) hmemZj
      dsimp only at hwfLd
      obtain ⟨_, hwfLd⟩ := hwfLd
      let ctx : Wf.Ctx :=
        { structs := p.structs, globals := p.globals, funs := p.funs.take i,
          locals := p.funs[i].params ++ ((p.funs[i].locals.take j).map (fun l => (l.name, l.ty))),
          hosts := p.hosts, ro := p.ro }
      have hinf : (Wf.inferExpr ctx p.funs[i].locals[j].init).isSome = true := by
        change (match Wf.inferExpr ctx p.funs[i].locals[j].init with
          | none => _ | some _ => _) = [] at hwfLd
        cases hq : Wf.inferExpr ctx p.funs[i].locals[j].init with
        | none => rw [hq] at hwfLd; cases hwfLd
        | some _ => rfl
      have hctxLoc : ∀ lv ∈ ctx.locals, identOk lv.1 = true := by
        intro lv hlv
        have hsub : lv ∈ p.funs[i].params ++ p.funs[i].locals.map (fun l => (l.name, l.ty)) := by
          simp only [ctx, List.mem_append] at hlv ⊢
          rcases hlv with hp | hl
          · exact Or.inl hp
          · obtain ⟨ld', hld', rfl⟩ := List.mem_map.mp hl
            exact Or.inr (List.mem_map_of_mem (List.mem_of_mem_take hld'))
        exact (hfullLocsOk lv hsub).1
      have hlvalCtx : ∀ l, (Wf.inferLVal ctx l).isSome = true →
          (!shadows || lvalNoShadow scopeChk l) = true → lvalPrintableOk scope l = true :=
        fun l h1 h2 => lvalPrintableOk_of_infer hctxLoc hglobsId hroId hfldsId
          (fun _ _ _ => trivial) (hglobNoShadow ctx rfl rfl) h1 h2
      have hexpOk : exprPrintableOk scope true p.funs[i].locals[j].init = true :=
        exprFastOk_sound hskeysOk hlvalCtx hinf (hlocInitsF p.funs[i].locals[j] (List.getElem_mem hj))
      have ⟨hid, hvt⟩ := hlocDeclsOk p.funs[i].locals[j] (List.getElem_mem hj)
      simp [hid, hvt, hexpOk]
    let full : Wf.Ctx :=
      { structs := p.structs, globals := p.globals, funs := p.funs.take i,
        locals := p.funs[i].params ++ p.funs[i].locals.map (fun l => (l.name, l.ty)),
        hosts := p.hosts, ro := p.ro }
    have hlvalFull : ∀ l, (Wf.inferLVal full l).isSome = true →
        (!shadows || lvalNoShadow scopeChk l) = true → lvalPrintableOk scope l = true :=
      fun l h1 h2 => lvalPrintableOk_of_infer (fun lv hlv => (hfullLocsOk lv hlv).1)
        hglobsId hroId hfldsId (fun _ _ _ => trivial) (hglobNoShadow full rfl rfl) h1 h2
    have hbodyOk : stmtPrintableOk scope p.funs[i].body = true :=
      stmtFastOk_sound hskeysOk hstructsId hfullLocsOk
        (fun fd' hfd' => hfunsId fd' (List.mem_of_mem_take hfd')) hhostsId hlvalFull hwfBody hbodyF
    simp only [Bool.and_eq_true, hnoHost', true_and, funPrintableOk]
    exact ⟨⟨⟨⟨identFastOk_sound hfdName, hparamsOk⟩, hretOk⟩, hlocInitsOk⟩, hbodyOk⟩
  unfold PrintableOk
  simp [hstructsOk, hconstsOk, hglobsOk, hroOk, hfunsOk]

/-! ## 5. Fast Master Corollaries -/

/-- One-shot fast kernel print-parse round-trip theorem. -/
theorem program2_print_roundtrip_fast {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOkFast p = true) :
    Parse.program2 p.hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody p.structs (Codegen.impl p)) = some p :=
  program2_print_roundtrip hwf (printableOk_of_fast hwf hpr)

/-- One-shot fast kernel print-parse round-trip theorem modulo `normU8Band`
(for schemas such as `tier5_triage.ssim` whose `Pmask` masks use `u8` band casts). -/
theorem program2_print_normU8Band_roundtrip_fast {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOkFast (normU8Band p) = true) :
    Parse.program2 (normU8Band p).hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody (normU8Band p).structs (Codegen.impl p)) = some (normU8Band p) :=
  program2_print_normU8Band_roundtrip hwf (printableOk_of_fast (normU8Band_wf hwf) hpr)

/-- One-shot fast kernel print-parse round-trip theorem modulo `normSeq`
(re-associating left-nested `.seq (.seq a b) c` to the right, e.g., for VLang-compiled handlers). -/
theorem program2_print_normSeq_roundtrip_fast {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOkFast (normSeq p) = true) :
    Parse.program2 (normSeq p).hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody (normSeq p).structs (Codegen.impl p)) = some (normSeq p) :=
  program2_print_normSeq_roundtrip hwf (printableOk_of_fast (normSeq_wf hwf) hpr)

/-- One-shot fast kernel print-parse round-trip theorem modulo `normPrint := normSeq ∘ normU8Band`. -/
theorem program2_print_normPrint_roundtrip_fast {p : Program}
    (hwf : p.wf = true) (hpr : PrintableOkFast (normPrint p) = true) :
    Parse.program2 (normPrint p).hosts (Parse.headerBody (Codegen.header p))
      (Parse.implBody (normPrint p).structs (Codegen.impl p)) = some (normPrint p) :=
  program2_print_normPrint_roundtrip hwf (printableOk_of_fast (normPrint_wf hwf) hpr)

/-- Unified direct witness for per-schema kernel readback modules: `p` itself reads back
from its printed C header/source with `wf`, `C17Ok`, and identity semantics. -/
theorem program2_print_roundtrip_any_direct {p : Program}
    (hwf : p.wf = true) (hc17 : CCompileProof.C17Ok p = true) (hpr : PrintableOkFast p = true) :
    ∃ q, (q = p ∨ q = normU8Band p) ∧
      q.wf = true ∧
      CCompileProof.C17Ok q = true ∧
      (∀ d m fn args, Amcc.Logic.callAt q d m fn args = Amcc.Logic.callAt p d m fn args) ∧
      Parse.program2 q.hosts (Parse.headerBody (Codegen.header p))
        (Parse.implBody q.structs (Codegen.impl p)) = some q :=
  ⟨p, Or.inl rfl, hwf, hc17, fun _ _ _ _ => rfl, program2_print_roundtrip_fast hwf hpr⟩

/-- Unified normalized witness for per-schema kernel readback modules: `normU8Band p` reads
back from `p`'s printed C header/source with `wf`, `C17Ok`, and exact `callAt` equivalence. -/
theorem program2_print_roundtrip_any_norm {p : Program}
    (hwf : p.wf = true) (hc17 : CCompileProof.C17Ok p = true)
    (hpr : PrintableOkFast (normU8Band p) = true) :
    ∃ q, (q = p ∨ q = normU8Band p) ∧
      q.wf = true ∧
      CCompileProof.C17Ok q = true ∧
      (∀ d m fn args, Amcc.Logic.callAt q d m fn args = Amcc.Logic.callAt p d m fn args) ∧
      Parse.program2 q.hosts (Parse.headerBody (Codegen.header p))
        (Parse.implBody q.structs (Codegen.impl p)) = some q :=
  ⟨normU8Band p, Or.inr rfl, normU8Band_wf hwf, normU8Band_c17Ok hc17,
   fun d m fn args => normU8Band_callAt p d m fn args,
   program2_print_normU8Band_roundtrip_fast hwf hpr⟩

end FastCheck
end Codegen
