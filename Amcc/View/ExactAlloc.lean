import Amcc.View.AryMaybe
import Amcc.View.Laws

/-!
# Exact Allocator-State Tracking on the Database View (`Amcc.View.ExactAlloc`)

Purely additive lemmas tightening `Tpool`, `Tary`, and general `callAt`
specifications with exact post-state equalities for `(m.al, m.ah, m.next)`
(and for `Tary.AbsReserveMaybe`, the exact granted block `some m.next` and
exact grown capacity `max (max (2 * mx) n) 4`).

Zero existing AMCC theorem statements are modified.
-/

namespace Amcc.View.ExactAlloc

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View
open Amcc.Gen.Tpool (rowP encR PoolRep ZOk NextIn addRow refuseRow)
open Amcc.Gen.ThashC (allocM freeM readMem_free_ne readMem_alloc_ne allocM_fresh free_fresh)

/-! ## 1. Allocator-oracle and no-alloc/no-free preservation for `execAt` / `callAt` -/

theorem forLoop_inv {B : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {x : Ident} {P : CSubset.Store → CSubset.Store → Prop}
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hset : ∀ σ v, P σ (σ.setLocal x v))
    (hstep : ∀ σ σ' o, B σ = .ok (σ', o) → P σ σ') :
    ∀ (n i : Nat) (σ σ' : CSubset.Store) (o : Outcome),
      forLoop B x i n σ = .ok (σ', o) → P σ σ'
  | 0, _, σ, _, _, h => by cases h; exact hset σ _
  | n + 1, i, σ, σ', o, h => by
    simp only [forLoop, bind, Except.bind] at h
    cases h1 : B (σ.setLocal x (.u32 (UInt32.ofNat i))) with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      obtain ⟨σ1, o1⟩ := r1
      have hp1 : P σ σ1 := htrans _ _ _ (hset σ _) (hstep _ _ _ h1)
      cases o1 with
      | normal => exact htrans _ _ _ hp1 (forLoop_inv htrans hset hstep n (i + 1) σ1 σ' o h)
      | ret _ => cases h; exact hp1

theorem forLoopW_inv {B : CSubset.Store → Except Err (CSubset.Store × Outcome)}
    {g : Expr} {x : Ident} {P : CSubset.Store → CSubset.Store → Prop}
    (htrans : ∀ a b c, P a b → P b c → P a c)
    (hset : ∀ σ v, P σ (σ.setLocal x v))
    (hstep : ∀ σ σ' o, B σ = .ok (σ', o) → P σ σ') :
    ∀ (n i : Nat) (σ σ' : CSubset.Store) (o : Outcome),
      forLoopW B g x i n σ = .ok (σ', o) → P σ σ'
  | 0, _, σ, _, _, h => by cases h; exact hset σ _
  | n + 1, i, σ, σ', o, h => by
    simp only [forLoopW, bind, Except.bind] at h
    cases hg : evalExpr (σ.setLocal x (.u32 (UInt32.ofNat i))) g with
    | error _ => rw [hg] at h; cases h
    | ok vg =>
      rw [hg] at h
      cases vg with
      | bool b =>
        cases b with
        | false => cases h; exact hset σ _
        | true =>
          cases h1 : B (σ.setLocal x (.u32 (UInt32.ofNat i))) with
          | error _ => rw [h1] at h; cases h
          | ok r1 =>
            rw [h1] at h
            obtain ⟨σ1, o1⟩ := r1
            have hp1 : P σ σ1 := htrans _ _ _ (hset σ _) (hstep _ _ _ h1)
            cases o1 with
            | normal => exact htrans _ _ _ hp1 (forLoopW_inv htrans hset hstep n (i + 1) σ1 σ' o h)
            | ret _ => cases h; exact hp1
      | _ => cases h

theorem writePath_alloc_eq {σ σ' : CSubset.Store} {P : Path} {v : Value}
    (h : σ.writePath P v = some σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next := by
  simp only [CSubset.Store.writePath] at h
  cases hr : σ.rootVal P.root with
  | none => simp [hr] at h
  | some rv =>
    simp only [hr] at h
    cases hs : rv.setPath P.steps v with
    | none => simp [hs] at h
    | some rv' =>
      simp only [hs, Option.some.injEq] at h
      subst h
      cases P.root <;> exact ⟨rfl, rfl, rfl⟩

theorem writeLoc_alloc_eq {σ σ' : CSubset.Store} {loc : Loc} {v : Value}
    (h : writeLoc σ loc v = .ok σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hget : σ.getLocal x with
    | none => rw [hget] at h; cases h
    | some _ => rw [hget] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | glb P =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hw : σ.writePath P v with
      | none => rw [hw] at h; cases h
      | some σ1 => rw [hw] at h; cases h; exact writePath_alloc_eq hw

/-- Every `execAt` step keeps the allocator oracle `al` fixed. -/
theorem execAt_al {p : Program}
    {cc : Stmt → CSubset.Store → Except Err (CSubset.Store × Outcome)}
    (hcc : ∀ s σ σ' o, cc s σ = .ok (σ', o) → σ'.al = σ.al) :
    ∀ {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      execAt p cc s σ = .ok (σ', o) → σ'.al = σ.al
  | .skip, _, _, _, h => by cases h; rfl
  | .trap _, _, _, _, h => by cases h
  | .ret none, _, _, _, h => by cases h; rfl
  | .ret (some e), σ, σ', o, h => by
    obtain ⟨_, _, h⟩ := bindOk h; cases h; rfl
  | .assign l e, σ, σ', o, h => by
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ1, hw, h⟩ := bindOk h
    cases h; exact (writeLoc_alloc_eq hw).1
  | .seq a b, σ, σ', o, h => by
    obtain ⟨⟨σ1, o1⟩, ha, h⟩ := bindOk h
    have h1 := execAt_al hcc ha
    cases o1 with
    | normal => exact (execAt_al hcc h).trans h1
    | ret _ => cases h; exact h1
  | .cond e a b, σ, σ', o, h => by
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bv => cases bv <;> exact execAt_al hcc h
    | _ => cases h
  | .forN x b body, σ, σ', o, h => by
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_inv (P := fun a b => b.al = a.al)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ => rfl)
      (fun _ _ _ hs => execAt_al hcc hs) n 0 σ σ' o h
  | .forW x b g body, σ, σ', o, h => by
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_inv (P := fun a b => b.al = a.al)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ => rfl)
      (fun _ _ _ hs => execAt_al hcc hs) n 0 σ σ' o h
  | .call dst f args, σ, σ', o, h => by
    obtain ⟨fd, _, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨fr, _, h⟩ := bindOk h
    obtain ⟨⟨σ1, o1⟩, hc, h⟩ := bindOk h
    have h1 : σ1.al = σ.al := hcc fd.body (σ.toMem.toStore fr) σ1 o1 hc
    cases dst with
    | none => cases h; exact h1
    | some x =>
      cases o1 with
      | normal => cases h
      | ret rv =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact (writeLoc_alloc_eq hw).1.trans h1
  | .host dst f args, σ, σ', o, h => by
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | trap _ | stuck => simp [hr] at h
    | ret rv =>
      simp only [hr] at h
      cases dst with
      | none => cases h; rfl
      | some x =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact (writeLoc_alloc_eq hw).1
  | .alloc x t n, σ, σ', o, h => by
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    dsimp only at h
    split at h
    · obtain ⟨σ2, hw, h⟩ := bindOk h
      cases h; exact (writeLoc_alloc_eq hw).1
    · obtain ⟨σ2, hw, h⟩ := bindOk h
      cases h; exact (writeLoc_alloc_eq hw).1
  | .free x t, σ, σ', o, h => by
    dsimp only [execAt] at h
    cases hg : σ.getLocal x with
    | none => simp [hg] at h
    | some v =>
      simp only [hg] at h
      cases v with
      | ptr P =>
        cases P with
        | mk rt st =>
          cases rt with
          | blk b =>
            cases st with
            | nil =>
              cases hhp : σ.hp.get? b with
              | none => simp [hhp] at h
              | some _ => simp only [hhp, Except.ok.injEq, Prod.mk.injEq] at h; cases h.1; rfl
            | cons _ _ => cases h
          | glob _ | ro _ => cases h
      | _ => cases h

theorem execStmt_al {p : Program} :
    ∀ {d : Nat} {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      execStmt p d s σ = .ok (σ', o) → σ'.al = σ.al
  | 0, _, _, _, _, h => execAt_al (fun _ _ _ _ hc => by cases hc) h
  | d + 1, _, _, _, _, h => execAt_al (fun _ _ _ _ hc => execStmt_al hc) h

/-- Every `callAt` preserves the allocator oracle `m.al`. -/
theorem callAt_al {p : Program} {d : Nat} {m m' : Mem} {f : Ident} {vs : List Value} {r : Option Value}
    (h : callAt p d m f vs = .ok (m', r)) : m'.al = m.al := by
  obtain ⟨_, _, _, _, _, _, h3, rfl, _⟩ := callAt_inv h
  exact execStmt_al h3

/-- Syntactic check: `s` contains no `.alloc`, no `.free`, and every `.call` targets a function in `okCall`. -/
def stmtNoAF (okCall : Ident → Bool) : Stmt → Bool
  | .seq a b      => stmtNoAF okCall a && stmtNoAF okCall b
  | .cond _ a b   => stmtNoAF okCall a && stmtNoAF okCall b
  | .forN _ _ b   => stmtNoAF okCall b
  | .forW _ _ _ b => stmtNoAF okCall b
  | .call _ f _   => okCall f
  | .alloc _ _ _  => false
  | .free _ _     => false
  | _             => true

@[simp] theorem stmtNoAF_block (okCall : Ident → Bool) : ∀ ss : List Stmt,
    stmtNoAF okCall (Stmt.block ss) = ss.all (stmtNoAF okCall)
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: rest => by
    change stmtNoAF okCall (.seq s (Stmt.block (t :: rest))) = _
    simp only [stmtNoAF, List.all_cons, stmtNoAF_block okCall (t :: rest)]

@[simp] theorem stmtNoAF_blk (okCall : Ident → Bool) (ss : List Stmt) :
    stmtNoAF okCall (blk ss) = ss.all (stmtNoAF okCall) := stmtNoAF_block okCall ss

theorem execAt_noAF {p : Program} {okCall : Ident → Bool}
    {cc : Stmt → CSubset.Store → Except Err (CSubset.Store × Outcome)}
    (hcc : ∀ f fd, okCall f = true → lookupFun p f = .ok fd →
      ∀ σ σ' o, cc fd.body σ = .ok (σ', o) → σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next) :
    ∀ {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      stmtNoAF okCall s = true → execAt p cc s σ = .ok (σ', o) →
      σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next
  | .skip, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | .trap _, _, _, _, _, h => by cases h
  | .ret none, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | .ret (some e), σ, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bindOk h; cases h; exact ⟨rfl, rfl, rfl⟩
  | .assign l e, σ, _, _, _, h => by
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ1, hw, h⟩ := bindOk h
    cases h; exact writeLoc_alloc_eq hw
  | .seq a b, σ, _, _, hno, h => by
    simp only [stmtNoAF, Bool.and_eq_true] at hno
    obtain ⟨⟨σ1, o1⟩, ha, h⟩ := bindOk h
    have h1 := execAt_noAF hcc hno.1 ha
    cases o1 with
    | normal =>
      have h2 := execAt_noAF hcc hno.2 h
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    | ret _ => cases h; exact h1
  | .cond e a b, σ, _, _, hno, h => by
    simp only [stmtNoAF, Bool.and_eq_true] at hno
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bv =>
      cases bv with
      | false => exact execAt_noAF hcc hno.2 h
      | true => exact execAt_noAF hcc hno.1 h
    | _ => cases h
  | .forN x b body, σ, σ', o, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_inv (P := fun a b => b.al = a.al ∧ b.ah = a.ah ∧ b.next = a.next)
      (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ hs => execAt_noAF hcc hno hs) n 0 σ σ' o h
  | .forW x b g body, σ, σ', o, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_inv (P := fun a b => b.al = a.al ∧ b.ah = a.ah ∧ b.next = a.next)
      (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩)
      (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ hs => execAt_noAF hcc hno hs) n 0 σ σ' o h
  | .call dst f args, σ, _, _, hno, h => by
    simp only [stmtNoAF] at hno
    obtain ⟨fd, hlk, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨fr, _, h⟩ := bindOk h
    obtain ⟨⟨σ1, o1⟩, hc, h⟩ := bindOk h
    have h1 := hcc f fd hno hlk (σ.toMem.toStore fr) σ1 o1 hc
    cases dst with
    | none => cases h; exact h1
    | some x =>
      cases o1 with
      | normal => cases h
      | ret rv =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h
          have h2 := writeLoc_alloc_eq hw
          exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  | .host dst f args, σ, _, _, _, h => by
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | trap _ | stuck => simp [hr] at h
    | ret rv =>
      simp only [hr] at h
      cases dst with
      | none => cases h; exact ⟨rfl, rfl, rfl⟩
      | some x =>
        cases rv with
        | none => cases h
        | some v =>
          obtain ⟨σ2, hw, h⟩ := bindOk h
          cases h; exact writeLoc_alloc_eq (σ := { σ with tr := σ.tr ++ [(f, vs)] }) hw
  | .alloc _ _ _, _, _, _, hno, _ => by cases hno
  | .free _ _, _, _, _, hno, _ => by cases hno

theorem execStmt_noAF_closed {p : Program} {okCall : Ident → Bool}
    (hclosed : ∀ f fd, okCall f = true → lookupFun p f = .ok fd → stmtNoAF okCall fd.body = true) :
    ∀ {d : Nat} {s : Stmt} {σ σ' : CSubset.Store} {o : Outcome},
      stmtNoAF okCall s = true → execStmt p d s σ = .ok (σ', o) →
      σ'.al = σ.al ∧ σ'.ah = σ.ah ∧ σ'.next = σ.next
  | 0, _, _, _, _, hno, h => execAt_noAF (fun _ _ _ _ _ _ _ hc => by cases hc) hno h
  | d + 1, _, _, _, _, hno, h =>
    execAt_noAF (fun f fd hok hlk _ _ _ hc => execStmt_noAF_closed hclosed (hclosed f fd hok hlk) hc) hno h

/-- Any call inside a closed set of alloc-free/free-free functions preserves `(al, ah, next)`. -/
theorem callAt_noAF_closed {p : Program} {okCall : Ident → Bool}
    (hclosed : ∀ f fd, okCall f = true → lookupFun p f = .ok fd → stmtNoAF okCall fd.body = true)
    {d : Nat} {m m' : Mem} {f : Ident} {vs : List Value} {r : Option Value}
    (hf : okCall f = true) (h : callAt p d m f vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨fd, _, _, _, hlk, _, h3, rfl, _⟩ := callAt_inv h
  exact execStmt_noAF_closed hclosed (hclosed f fd hf hlk) h3

/-- `zeroAtF` emits only `.assign` statements (no `.alloc`, `.free`, or `.call`). -/
theorem zeroAtF_noAF (okCall : Ident → Bool) (ss : List StructDef) :
    ∀ (n : Nat) (l : LVal) (t : Ty), (zeroAtF ss n l t).all (stmtNoAF okCall) = true
  | 0, _, _ => rfl
  | _ + 1, _, .scalar _ => rfl
  | _ + 1, _, .ptr (.strct _) => rfl
  | _ + 1, _, .ptr (.scalar _) | _ + 1, _, .ptr (.arr _ _) | _ + 1, _, .ptr (.ptr _) | _ + 1, _, .ptr .span => rfl
  | _ + 1, _, .span => rfl
  | n + 1, l, .strct s => by
    unfold zeroAtF
    cases ss.find? (fun d => d.name == s) with
    | none => rfl
    | some sd =>
      rw [List.all_eq_true]
      intro st hst
      rcases List.mem_flatMap.mp hst with ⟨fv, _, hst'⟩
      exact List.all_eq_true.mp (zeroAtF_noAF okCall ss n (.fld l fv.1) fv.2) st hst'
  | n + 1, l, .arr t k => by
    unfold zeroAtF
    rw [List.all_eq_true]
    intro st hst
    rcases List.mem_flatMap.mp hst with ⟨i, _, hst'⟩
    exact List.all_eq_true.mp (zeroAtF_noAF okCall ss n (.idx l (.lit i)) t) st hst'

/-- `copyAtF` emits only `.assign` statements (no `.alloc`, `.free`, or `.call`). -/
theorem copyAtF_noAF (okCall : Ident → Bool) (ss : List StructDef) :
    ∀ (n : Nat) (dst src : LVal) (t : Ty), (copyAtF ss n dst src t).all (stmtNoAF okCall) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, _, .scalar _ => rfl
  | _ + 1, _, _, .ptr _ => rfl
  | _ + 1, _, _, .span => rfl
  | n + 1, dst, src, .strct s => by
    unfold copyAtF
    cases ss.find? (fun d => d.name == s) with
    | none => rfl
    | some sd =>
      rw [List.all_eq_true]
      intro st hst
      rcases List.mem_flatMap.mp hst with ⟨fv, _, hst'⟩
      exact List.all_eq_true.mp (copyAtF_noAF okCall ss n (.fld dst fv.1) (.fld src fv.1) fv.2) st hst'
  | n + 1, dst, src, .arr t k => by
    unfold copyAtF
    rw [List.all_eq_true]
    intro st hst
    rcases List.mem_flatMap.mp hst with ⟨i, _, hst'⟩
    exact List.all_eq_true.mp (copyAtF_noAF okCall ss n (.idx dst (.lit i)) (.idx src (.lit i)) t) st hst'

/-- `wrP` never touches `al`, `ah`, or `next`. -/
@[simp] theorem wrP_al (m : Mem) (P : Path) (f : Ident) (v : Value) : (wrP m P f v).al = m.al := by
  unfold wrP
  cases hw : (m.toStore []).writePath (fldPath P f) v with
  | none => rfl
  | some σ => exact (writePath_alloc_eq hw).1

@[simp] theorem wrP_ah (m : Mem) (P : Path) (f : Ident) (v : Value) : (wrP m P f v).ah = m.ah := by
  unfold wrP
  cases hw : (m.toStore []).writePath (fldPath P f) v with
  | none => rfl
  | some σ => exact (writePath_alloc_eq hw).2.1

/-! ## 2. Exact `Tpool.AllocMaybe` on `V.Abs` -/

section PoolExact

variable {p : Program} {V : VSch p} {m : Mem} {s : View.State V.np V.ni}

/-- Helper: `Tpool.AllocMaybe` on a non-empty free list executes only the `if (_r != NULL)` branch
(no `.alloc` / `.free` / `.call`), so `(m'.al, m'.ah, m'.next) = (m.al, m.ah, m.next)`. -/
theorem tpool_allocMaybe_head_alloc_eq {c : FieldCtx} {structs : List StructDef}
    {o : Path} {b : Nat} {F L : List Nat} {d : Nat}
    (hlk : lookupFun p (c.fn "AllocMaybe") = .ok (Tpool.allocMaybeDef c structs))
    (hown : OwnerAt c o) (hr : PoolRep c structs m o (b :: F) L)
    {m' : Mem} {r : Option Value}
    (hc : callAt p d m (c.fn "AllocMaybe") (argsV c o) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have hfr := Tpool.allocMaybe_frame (structs := structs) hown (hr.glob hown)
  generalize hloc : frameOf c o [] [] [ptrL "_r" c.elem] = loc at hfr
  have hpar : loc.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hr0 : loc.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  -- Unfold `callAt` directly on the non-null branch
  simp only [callAt, hlk, hfr, bind, Except.bind] at hc
  cases hex : execStmt p d (Tpool.allocMaybeDef c structs).body (m.toStore loc) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    rw [Tpool.allocMaybe_body] at hex
    have hblkEq : Stmt.block [set (lv "_r") (c.rpf "free"),
        ifte (notNull "_r" c.elem)
          ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem))
          [.alloc "_r" (.strct c.elem) none],
        ret (rv "_r")] =
      .seq (set (lv "_r") (c.rpf "free"))
        (.seq (ifte (notNull "_r" c.elem)
          ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem))
          [.alloc "_r" (.strct c.elem) none]) (ret (rv "_r"))) := rfl
    have hcond : evalExpr (m.toStore (loc.set "_r" (encR (some b)))) (notNull "_r" c.elem) = .ok (.bool true) := by
      simpa using Tpool.ev_ne_null_encR (t := .strct c.elem) (by rw [Env.get?_set_self, hr0]; rfl)
    have hbrNoAF : stmtNoAF (fun _ => false)
        (blk ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem))) = true := by
      rw [stmtNoAF_blk, List.all_append, Bool.and_eq_true]
      exact ⟨by rfl, zeroAtF_noAF (fun _ => false) structs _ (.deref "_r") (.strct c.elem)⟩
    have hstep : ∀ cc, execAt p cc (Stmt.block [set (lv "_r") (c.rpf "free"),
        ifte (notNull "_r" c.elem)
          ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem))
          [.alloc "_r" (.strct c.elem) none],
        ret (rv "_r")]) (m.toStore loc) = .ok (σf, outf) →
        σf.al = m.al ∧ σf.ah = m.ah ∧ σf.next = m.next := by
      intro cc hex'
      have hx1 : execAt p cc (Gen.set (lv "_r") (c.rpf "free")) (m.toStore loc) =
          .ok (m.toStore (loc.set "_r" (encR (some b))), .normal) :=
        x_set_var hr0 (ev_pq hpar hr.head)
      rw [hblkEq, execAt_seq', hx1] at hex'
      simp only [bind, Except.bind] at hex'
      rw [execAt_seq'] at hex'
      have hcond1 : execAt p cc
          (ifte (notNull "_r" c.elem)
            ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem))
            [.alloc "_r" (.strct c.elem) none])
          (m.toStore (loc.set "_r" (encR (some b)))) =
          execAt p cc
            (blk ([set (c.pf "free") (rf "_r" (Tpool.nextF c))] ++ zeroAt structs (.deref "_r") (.strct c.elem)))
            (m.toStore (loc.set "_r" (encR (some b)))) := by
        simp only [ifte, execAt, hcond, bind, Except.bind]
      rw [hcond1] at hex'
      obtain ⟨⟨σ1, o1⟩, hbr, hex''⟩ := bindOk hex'
      have h1 := execAt_noAF (fun _ _ h => by cases h) hbrNoAF hbr
      cases o1 with
      | ret _ => cases hex''; exact h1
      | normal =>
        have h2 := execAt_noAF (okCall := fun _ => false) (fun _ _ h => by cases h) (s := ret (rv "_r")) rfl hex''
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    cases d with
    | zero => exact hstep _ hex
    | succ d' => exact hstep _ hex

/-- **Exact `Tpool.AllocMaybe` from a non-empty free list at owner `po`**: returns `some b`,
keeps `(al, ah, next)` unchanged. -/
theorem pool_allocMaybe_head_exact (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} {b : Nat} {rest : List Nat}
    (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = b :: rest)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some b))) ∧
      (∀ t', b ∉ V.allLive s t') ∧ V.Abs m' (V.allocAt s t po b) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  obtain ⟨m', hc, hbl, hA'⟩ := pool_allocMaybeAt_head_callAt hN hZ ⟨F, hAF⟩ hpo hf hlkM hz d
  have hF : F t po = b :: rest := (hAF.freeN t po).trans hf
  have hr := hAF.pool t po hpo; rw [hF] at hr
  exact ⟨m', hc, hbl, hA', tpool_allocMaybe_head_alloc_eq hlkM hown hr hc⟩

/-- **Exact `Tpool.AllocMaybe` from an empty free list at owner `po`, granted**: returns `some m.next`,
increments `next`, pushes `.alloc req m.next` onto `ah`, keeps `al`. -/
theorem pool_allocMaybe_empty_grant_exact (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = [])
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p)
    (hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some (encR (some m.next))) ∧
      (∀ t', m.next ∉ V.allLive s t') ∧ V.Abs m' (V.allocAt s t po m.next) ∧
      m'.al = m.al ∧
      m'.ah = .alloc ⟨.strct (V.pool t).elem, none⟩ m.next :: m.ah ∧
      m'.next = m.next + 1 := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  obtain ⟨b, m', hc, hbl, rfl, hnx, hA'⟩ := pool_allocAt_grant hN hZ hAF hpo hf hlkM hz hown hg d
  have hF : F t po = [] := (hAF.freeN t po).trans hf
  have hr := hAF.pool t po hpo; rw [hF] at hr
  obtain ⟨z, hz0, -⟩ := hz.zero
  have he := Tpool.allocMaybe_empty hlkM hown hr hz0 d
  rw [hg, if_pos rfl, hc] at he
  cases he
  exact ⟨_, hc, hbl, hA', rfl, rfl, rfl⟩

/-- **Exact `Tpool.AllocMaybe` from an empty free list at owner `po`, refused**: returns `NULL`,
keeps `s`, `al`, `next`, pushes `.refuse req` onto `ah`. -/
theorem pool_allocMaybe_empty_refuse_exact (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hf : s.free t po = [])
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hz : ZOk (V.pool t) V.structs p)
    (hg : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) = .ok (m', some .null) ∧
      V.Abs m' s ∧
      m'.al = m.al ∧
      m'.ah = .refuse ⟨.strct (V.pool t).elem, none⟩ :: m.ah ∧
      m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  have hF : F t po = [] := (hAF.freeN t po).trans hf
  have hr := hAF.pool t po hpo; rw [hF] at hr
  obtain ⟨hc, hr'⟩ := Tpool.allocMaybe_refused hlkM hz hown hr hg d
  exact ⟨refuseRow m (V.pool t).elem, hc,
    ⟨F, abs_nowrite hAF ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuseRow m _ r⟩ hr'.fresh⟩,
    rfl, rfl, rfl⟩

/-! ## 3. Exact `Tpool.Delete` on `V.Abs` (both with `Unxref` and without) -/

/-- `Unxref` on a row with all `in` flags `false` executes no `.alloc`, `.free`, or `.call`,
so `(m'.al, m'.ah, m'.next) = (m.al, m.ah, m.next)`. -/
theorem unxref_off_alloc_eq {elem : Ident} {xs : List XrefIx} {q : Path} {d : Nat} {m m' : Mem} {r : Option Value}
    (hlk : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hflag : ∀ x ∈ xs, rdP m q (x.ix.ctx.xfN "in") = some (.bool false))
    (hvia : ∀ x ∈ xs, ∀ v, x.via = some v → (rdP m q v).isSome)
    (hc : callAt p d m s!"{elem}_Unxref" [.ptr q] = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have np := Xref.unxref_names elem xs
  generalize hL' : (unxrefDef elem xs).locals = ls at np
  have hfr := Xref.unxref_frame (m := m) (q := q) elem xs
  rw [hL'] at hfr
  have hmem : ∀ r ∈ xs.zipIdx.reverse, r.1 ∈ xs ∧ r ∈ xs.zipIdx := fun r hr =>
    ⟨by have := List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mp hr); rwa [List.zipIdx_map_fst] at this,
      List.mem_reverse.mp hr⟩
  let P : Mem → Prop := fun m1 => m1.al = m.al ∧ m1.ah = m.ah ∧ m1.next = m.next
  obtain ⟨m1, hc1, h1⟩ := callAt_none (d := d) (P := P) hlk hfr (Xref.unxref_body' elem xs) (by
    refine Xref.ex_rem_off _ _ rfl
      (fun r hr => hflag r.1 (hmem r hr).1) (fun r hr _ => hvia r.1 (hmem r hr).1)
      (fun r hr hg => Xref.get?_append_isSome _ _ (Xref.nlv_isSome ls (np _ _ (hmem r hr).2 hg))) ?_
    intro loc' hrow'
    suffices ∀ (vs : List (Ident × Ident)) (m1 : Mem) (loc1 : Env),
        loc1.get? "row" = some (.ptr q) →
        (∀ w ∈ vs, (rdP m1 q w.1).isSome) →
        m1.al = m.al → m1.ah = m.ah → m1.next = m.next →
        Ex p (cl p d) (vs.map (fun w => set (fx "row" w.1) (nul w.2))) (m1.toStore loc1)
          (fun σ o => outV o = none ∧ P σ.toMem) by
      exact this (Xref.viasOf xs) m loc' hrow' (fun w hw => by
        obtain ⟨x, hx, hv⟩ := Xref.of_mem_viasOf hw
        exact hvia x hx _ hv) rfl rfl rfl
    intro vs
    induction vs with
    | nil => intro m1 loc1 _ _ hal hah hnx; exact ex_nil ⟨rfl, hal, hah, hnx⟩
    | cons w ws ih =>
      intro m1 loc1 hrow1 hvs hal hah hnx
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hvs w (by simp))
      simp only [List.map_cons]
      refine ex_cons (x_set_pq hrow1 hv0 rfl) (ih (wrP m1 q w.1 .null) loc1 hrow1 ?_ ?_ ?_ ?_)
      · intro w' hw'
        by_cases heq : w'.1 = w.1
        · rw [heq, rdP_wrP_self (by rw [hv0]; rfl)]; rfl
        · rw [rdP_wrP_fld _ _ heq]; exact hvs w' (by simp [hw'])
      · rw [wrP_al]; exact hal
      · rw [wrP_ah]; exact hah
      · rw [wrP_next]; exact hnx)
  rw [hc1] at hc
  cases hc
  exact h1

/-- **Exact `Tpool.Delete` (with `Unxref`) at owner `po` on `V.Abs`**: keeps `(al, ah, next)` unchanged. -/
theorem pool_delete_exact (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t po) (hout : ∀ k o, b ∉ s.ix k o)
    (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    {elem : Ident} {xs : List XrefIx} (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t) (d : Nat) :
    ∃ m', callAt p (d + 1) m ((V.pool t).fn "Delete") (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.deallocAt s t po b) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hbAll : b ∈ V.allLive s t := (V.mem_allLive_iff hN.poolOrd s t b).mpr ⟨po, hpo, hb⟩
  obtain ⟨m', hc, hA'⟩ := pool_deleteAt_callAt hN hZ ⟨F, hAF⟩ hpo hflat hn hz hb hout hown0 hownP0 hlkU hlkD hxs hvs d
  have hflag : ∀ x ∈ xs, rdP m (rowP b) (x.ix.ctx.xfN "in") = some (.bool false) := by
    intro x hx
    obtain ⟨k, hk, he⟩ := hxs x hx
    have hr := hAF.ready k b (he ▸ hbAll) (hout k)
    have := (V.spec s k).readyFlag (((V.ix k).ready_tv _ _ (rowP b) [] _).mpr hr)
    rw [← hk]; exact this
  have hvia : ∀ x ∈ xs, ∀ v, x.via = some v → (rdP m (rowP b) v).isSome := fun x hx v hv => by
    have h1 : rdP m (rowP b) v = some (s.val (.row b) v) := field_read hAF (y := .row b) ⟨t, hbAll, hvs x hx v hv⟩
    rw [h1]; rfl
  -- Trace `Delete`'s body: 1 call to `Unxref` + 2 `set`s
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  have hfr := Tpool.delete_frame (c := V.pool t) (o := po.path) (b := b) (some s!"{elem}_Unxref")
    hown ((hAF.pool t po hpo).glob hown)
  simp only [callAt, hlkD, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 1) (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")).body _ with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    refine ⟨m', ?_, hA', ?_⟩
    · simp only [callAt, hlkD, hfr, hex, bind, Except.bind]; exact hc
    · rw [← hmf]
      have hbody : (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")).body =
          .seq (call s!"{elem}_Unxref" [rv "row"])
            (.seq (set (fx "row" (Tpool.nextF (V.pool t))) ((V.pool t).rpf "free"))
                  (set ((V.pool t).pf "free") (rv "row"))) := rfl
      rw [hbody, execStmt, execAt_seq'] at hex
      -- Step 1: call `Unxref`
      have hrow0 : (frameOf (V.pool t) po.path [("row", (V.pool t).eT)] [.ptr (rowP b)] []).get? "row" = some (.ptr (rowP b)) := by
        frame_get hown
      have hargU : ([rv "row"] : List Expr).mapM (evalExpr (m.toStore (frameOf (V.pool t) po.path [("row", (V.pool t).eT)] [.ptr (rowP b)] []))) =
          .ok [.ptr (rowP b)] := mapM_evalExpr_cons (ev_var hrow0) rfl
      obtain ⟨m1, hu, -, -⟩ := Xref.unxref_off (d := d) hlkU hflag hvia
      have h1alloc := unxref_off_alloc_eq hlkU hflag hvia hu
      have hxU : execAt p (execStmt p d) (call s!"{elem}_Unxref" [rv "row"])
          (m.toStore (frameOf (V.pool t) po.path [("row", (V.pool t).eT)] [.ptr (rowP b)] [])) =
          .ok (m1.toStore (frameOf (V.pool t) po.path [("row", (V.pool t).eT)] [.ptr (rowP b)] []), .normal) :=
        x_call_none hargU hu
      rw [hxU] at hex; simp only [bind, Except.bind] at hex
      -- Step 2: two pure `set` statements
      have hno2 : stmtNoAF (fun _ => false)
          (.seq (set (fx "row" (Tpool.nextF (V.pool t))) ((V.pool t).rpf "free"))
                (set ((V.pool t).pf "free") (rv "row"))) = true := rfl
      have h2alloc := execAt_noAF (fun _ _ h => by cases h) hno2 hex
      exact ⟨h2alloc.1.trans h1alloc.1, h2alloc.2.1.trans h1alloc.2.1, h2alloc.2.2.trans h1alloc.2.2⟩

/-- **Exact `Tpool.Delete` (without `Unxref`) at owner `po` on `V.Abs`**: for pools whose elements have no xrefs. -/
theorem pool_delete_noUnxref_exact (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po) (hflat : V.flatB t = true)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    {b : Nat} (hb : b ∈ s.live t po) (hout : ∀ k o, b ∉ s.ix k o)
    (hown0 : ∀ k o, OfRow b o → s.ix k o = [])
    (hownP0 : ∀ t' o, OfRow b o → s.live t' o = [] ∧ s.free t' o = [])
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) none)) (d : Nat) :
    ∃ m', callAt p d m ((V.pool t).fn "Delete") (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) = .ok (m', none) ∧
      V.Abs m' (V.deallocAt s t po b) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  have hbAll : b ∈ V.allLive s t := (V.mem_allLive_iff hN.poolOrd s t b).mpr ⟨po, hpo, hb⟩
  have hcl := hAF.clear t hflat b hbAll
  obtain ⟨m', hc, hpool', hpw⟩ := Tpool.delete_spec hlkD hz hn hown (hAF.pool t po hpo) hb hcl d
  have hf' : m'.Fresh := (callAt_fresh hc).2 hAF.fresh
  have hAF' := dealloc_frame hN hZ hAF hpo hflat hn hb hout hown0 hownP0 hpw
    (fun w hw => hw.elim (fun h => Or.inl (by rw [h]; rfl)) Or.inr) hf' hpool'
  have hnoD : stmtNoAF (fun _ => false) (Tpool.deleteDef (V.pool t) none).body = true := rfl
  have halloc := callAt_noAF_closed (okCall := fun nm => nm == (V.pool t).fn "Delete")
    (fun f fd hok hlk => by
      have heq : f = (V.pool t).fn "Delete" := eq_of_beq hok
      subst heq; rw [hlkD] at hlk; cases hlk; exact hnoD)
    (beq_self_eq_true _) hc
  exact ⟨m', hc, ⟨_, hAF'⟩, halloc⟩

/-! ### Exact `Tpool.Reserve(n)` simulation and `V.Abs` theorem -/

/-- The `k` fresh row ids pushed onto the free list by `Tpool.Reserve` starting from `next`,
in free-list head-first order (`next + k - 1 :: ... :: next :: []`). -/
def freshRows (next k : Nat) : List Nat :=
  (List.range k).reverse.map (next + ·)

@[simp] theorem freshRows_zero (next : Nat) : freshRows next 0 = [] := rfl

theorem freshRows_succ (next k : Nat) :
    freshRows next (k + 1) = (next + k) :: freshRows next k := by
  simp [freshRows, List.range_succ]

theorem freshRows_length (next k : Nat) : (freshRows next k).length = k := by
  simp [freshRows]

theorem mem_freshRows_iff {next k b : Nat} :
    b ∈ freshRows next k ↔ next ≤ b ∧ b < next + k := by
  simp only [freshRows, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨b - next, by omega, by omega⟩

theorem freshRows_nodup (next k : Nat) : (freshRows next k).Nodup := by
  induction k with
  | zero => simp [freshRows]
  | succ k ih =>
    rw [freshRows_succ, List.nodup_cons]
    refine ⟨fun h => ?_, ih⟩
    have := mem_freshRows_iff.mp h
    omega

theorem freshRows_eq_newRows (m : Mem) (k : Nat) :
    freshRows m.next k = Tpool.newRows m k := rfl

/-- Exact deterministic simulation of `Tpool.Reserve(n)` on allocator state `(al, ah, next)`:
returns `(k, ah', next')` where `k ≤ n` new rows (`freshRows next k`) are pushed onto the
free list, stopping at the first allocator refusal (if any). -/
def poolReserveSim (al : Alloc) (e : Ident) : Nat → List AllocEv → Nat → (Nat × List AllocEv × Nat)
  | 0, ah, next => (0, ah, next)
  | n + 1, ah, next =>
    let req : AllocReq := ⟨.strct e, none⟩
    if al.grant ah req then
      let r := poolReserveSim al e n (.alloc req next :: ah) (next + 1)
      (r.1 + 1, r.2.1, r.2.2)
    else
      (0, .refuse req :: ah, next)

theorem poolReserveSim_le (al : Alloc) (e : Ident) :
    ∀ n ah next, (poolReserveSim al e n ah next).1 ≤ n
  | 0, _, _ => Nat.le_refl 0
  | n + 1, ah, next => by
    simp only [poolReserveSim]
    split
    · have ih := poolReserveSim_le al e n (.alloc ⟨.strct e, none⟩ next :: ah) (next + 1)
      omega
    · omega

theorem poolReserveSim_next (al : Alloc) (e : Ident) :
    ∀ n ah next, (poolReserveSim al e n ah next).2.2 = next + (poolReserveSim al e n ah next).1
  | 0, _, _ => rfl
  | n + 1, ah, next => by
    simp only [poolReserveSim]
    split
    · have ih := poolReserveSim_next al e n (.alloc ⟨.strct e, none⟩ next :: ah) (next + 1)
      dsimp only at ih ⊢
      omega
    · simp

/-- Database view after prepending `fresh` rows to pool `t`'s free list at owner `po`. -/
def poolReserveDb {p : Program} (V : VSch p) (s : View.State V.np V.ni)
    (t : Fin V.np) (po : Obj) (fresh : List Nat) : View.State V.np V.ni :=
  { s with free := fun t' o => if t' == t && o == po then fresh ++ s.free t po else s.free t' o }

/-- Exact `Tpool.Reserve(n)` on `PoolRep`: reproduces `(k, ah', next') = poolReserveSim m.al c.elem n.toNat m.ah m.next`. -/
theorem tpool_reserve_exact {c : FieldCtx} {structs : List StructDef}
    (hlk : lookupFun p (c.fn "Reserve") = .ok (Tpool.reserveDef c))
    (hz : ZOk c structs p) (hn : NextIn c structs)
    {m : Mem} {o : Path} {F L : List Nat}
    (hown : OwnerAt c o) (hr : PoolRep c structs m o F L) (n : UInt32) (d : Nat) :
    let res := poolReserveSim m.al c.elem n.toNat m.ah m.next
    ∃ m', callAt p d m (c.fn "Reserve") (argsV c o ++ [.u32 n]) =
        .ok (m', some (.u32 (UInt32.ofNat res.1))) ∧
      PoolRep c structs m' o (freshRows m.next res.1 ++ F) L ∧
      PWrites (Tpool.ReserveW c o m) m m' ∧
      m'.al = m.al ∧ m'.ah = res.2.1 ∧ m'.next = res.2.2 := by
  obtain ⟨z, hz0, -⟩ := hz.zero
  have hfr := Tpool.reserve_frame (m := m) hown (hr.glob hown) n
  generalize hloc : frameOfV c o [("n", .scalar .u32)] [.u32 n] [ptrL "_r" c.elem, u32L "_i", u32L "_k", boolL "_stop"] = loc0 at hfr
  have hpar0 : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; frame_get hown
  have hn0 : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; frame_get hown
  have hr0 : loc0.get? "_r" = some .null := by rw [← hloc]; frame_get hown
  have hi0 : loc0.get? "_i" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hk0 : loc0.get? "_k" = some (.u32 0) := by rw [← hloc]; frame_get hown
  have hs0 : loc0.get? "_stop" = some (.bool false) := by rw [← hloc]; frame_get hown
  let res0 := poolReserveSim m.al c.elem n.toNat m.ah m.next
  let Locs (loc : Env) (k : Nat) (st : Bool) : Prop :=
    loc.get? "parent" = some (.ptr o) ∧ loc.get? "_k" = some (.u32 (UInt32.ofNat k)) ∧
      loc.get? "_stop" = some (.bool st) ∧ (loc.get? "_r").isSome ∧ (loc.get? "_i").isSome
  let SimRel (i k : Nat) (st : Bool) (mi : Mem) : Prop :=
    if st then
      k = res0.1 ∧ mi.ah = res0.2.1 ∧ mi.next = res0.2.2
    else
      k = i ∧
      let r := poolReserveSim m.al c.elem (n.toNat - i) mi.ah mi.next
      res0 = (i + r.1, r.2.1, r.2.2)
  let St (i k : Nat) (st : Bool) (mi : Mem) : Prop :=
    PoolRep c structs mi o (freshRows m.next k ++ F) L ∧ mi.al = m.al ∧ mi.next = m.next + k ∧
      PWrites (Tpool.ReserveW c o m) m mi ∧ SimRel i k st mi
  let I (i : Nat) (σ : CSubset.Store) : Prop :=
    ∃ k st mi loc, σ = mi.toStore loc ∧ Locs loc k st ∧ St i k st mi
  let E (σ : CSubset.Store) : Prop :=
    ∃ mi loc, σ = mi.toStore loc ∧ loc.get? "_k" = some (.u32 (UInt32.ofNat res0.1)) ∧
      PoolRep c structs mi o (freshRows m.next res0.1 ++ F) L ∧
      PWrites (Tpool.ReserveW c o m) m mi ∧
      mi.al = m.al ∧ mi.ah = res0.2.1 ∧ mi.next = res0.2.2
  have hLi : ∀ loc k st (w : Value), Locs loc k st → Locs (loc.set "_i" w) k st := by
    intro loc k st w ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by rw [Env.get?_set_ne _ (by decide), h1], by rw [Env.get?_set_ne _ (by decide), h2],
      by rw [Env.get?_set_ne _ (by decide), h3], by rw [Env.get?_set_ne _ (by decide)]; exact h4,
      by rw [Env.isSome_get?_set]; exact h5⟩
  have hfinal : ∀ σ', E σ' → Ex p (cl p d) [ret (rv "_k")] σ'
      (fun σ out => ∃ v, outV out = some v ∧
        (fun m' w => w = .u32 (UInt32.ofNat res0.1) ∧
          PoolRep c structs m' o (freshRows m.next res0.1 ++ F) L ∧
          PWrites (Tpool.ReserveW c o m) m m' ∧
          m'.al = m.al ∧ m'.ah = res0.2.1 ∧ m'.next = res0.2.2) σ.toMem v) := by
    rintro σ' ⟨mi, loc, rfl, hk, hp, hw, hal', hah', hnx'⟩
    exact ex_ret (x_ret_some (ev_var hk)) ⟨_, rfl, rfl, hp, hw, hal', hah', hnx'⟩
  obtain ⟨m', w, hcall, rfl, hp', hw', hal', hah', hnx'⟩ := callAt_some (d := d)
      (P := fun m' w => w = .u32 (UInt32.ofNat res0.1) ∧
          PoolRep c structs m' o (freshRows m.next res0.1 ++ F) L ∧
          PWrites (Tpool.ReserveW c o m) m m' ∧
          m'.al = m.al ∧ m'.ah = res0.2.1 ∧ m'.next = res0.2.2)
      hlk hfr (Tpool.reserve_body (c := c)) (by
    refine ex_forW_inv (n := n.toNat) (by simp [evalIndex, Store.getLocal, Mem.toStore, hn0]) I E ?_ ?_ ?_ hfinal
    · -- one iteration
      rintro i σ hi ⟨k, st, mi, loc, rfl, hL, ⟨hP, hal, hnx, hW, hSim⟩⟩
      rw [toStore_setLocal]
      have hL1 := hLi loc k st (.u32 (UInt32.ofNat i)) hL
      obtain ⟨hpar1, hk1, hs1, hr1, hi1⟩ := hL1
      have hg : evalExpr (mi.toStore (loc.set "_i" (.u32 (UInt32.ofNat i)))) (lnot (rv "_stop")) = .ok (.bool (!st)) :=
        ev_lnot (ev_var hs1)
      cases st with
      | true =>
        simp only [SimRel, if_true] at hSim
        obtain ⟨rfl, hah, hnx0⟩ := hSim
        exact Or.inl ⟨hg, mi, _, rfl, hk1, hP, hW, hal, hah, hnx0⟩
      | false =>
        simp only [SimRel, Bool.false_eq_true, if_false] at hSim
        obtain ⟨rfl, hResEq⟩ := hSim
        refine Or.inr ⟨hg, ?_⟩
        obtain ⟨rv0, hrv0⟩ := Option.isSome_iff_exists.mp hr1
        have hreq : allocReq p (mi.toStore (loc.set "_i" (.u32 (UInt32.ofNat k)))) (.strct c.elem) none =
            .ok (⟨.strct c.elem, none⟩, z) := by simp [allocReq, hz0]
        let loc1 := loc.set "_i" (.u32 (UInt32.ofNat k))
        have hsub : n.toNat - k = (n.toNat - (k + 1)) + 1 := by omega
        rw [hsub] at hResEq
        simp only [poolReserveSim] at hResEq
        cases hgr : mi.al.grant mi.ah ⟨.strct c.elem, none⟩ with
        | false =>
          have hgr' : m.al.grant mi.ah ⟨.strct c.elem, none⟩ = false := by rw [← hal]; exact hgr
          simp only [hgr', Bool.false_eq_true, if_false] at hResEq
          refine ex_cons (x_alloc_none hrv0 hreq hgr) ?_
          have hrn : (loc1.set "_r" .null).get? "_r" = some .null := by rw [Env.get?_set_self, hrv0]; rfl
          refine ex_if (ev_eq_null hrn _ |>.trans rfl) ?_
          simp only [if_true]
          refine s_var (by rw [Env.isSome_get?_set]; simp [hs1]) (ev_lit_bool true) ?_
          refine ex_nil ⟨rfl, k, true, Tpool.refuseRow mi c.elem, _, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩,
            ⟨hP.refuse _, hal, hnx, ?_, ?_⟩⟩
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hpar1
          · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hk1
          · rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), hs1]; rfl
          · rw [Env.get?_set_ne _ (by decide), hrn]; rfl
          · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hi1
          · exact ⟨hW.1, fun r hr' hrs => by rw [Tpool.readMem_refuseRow]; exact hW.2 r hr' hrs⟩
          · simp only [SimRel, if_true, Tpool.refuseRow]
            rw [hResEq]; simp
        | true =>
          have hgr' : m.al.grant mi.ah ⟨.strct c.elem, none⟩ = true := by rw [← hal]; exact hgr
          simp only [hgr', if_true] at hResEq
          refine ex_cons (x_alloc_some hrv0 hreq hgr) ?_
          have hrn : (loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)).get? "_r" = some (.ptr (rowP mi.next)) := by
            rw [Env.get?_set_self, hrv0]; rfl
          refine ex_if (ev_eq_null hrn _ |>.trans rfl) ?_
          simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
          have hpar2 : (loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)).get? "parent" = some (.ptr o) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hpar1
          have hP1 := hP.add z c.elem
          let mAdd := Tpool.addRow mi z c.elem
          let loc2 := loc1.set "_r" (.ptr ⟨.blk mi.next, []⟩)
          have hpushEx : Ex p (cl p d)
              ([set (fx "_r" (Tpool.nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r")] ++ [])
              (mAdd.toStore loc2)
              (fun σ out => out = .normal ∧ ∃ m3, σ = m3.toStore loc2 ∧
                PoolRep c structs m3 o (mi.next :: (freshRows m.next k ++ F)) ((mi.next :: L).erase mi.next) ∧
                PWrites (fun r => r = fldPath (rowP mi.next) (Tpool.nextF c) ∨ r = fldPath o (Tpool.freeF c)) mAdd m3 ∧
                m3.next = mAdd.next) :=
            Tpool.ex_push (as := []) hz hn hpar2 hrn hP1 (by simp)
              (Tpool.clearable_addRow hz mi hz0) (fun m3 hP3 hW3 hN3 => ex_nil ⟨rfl, m3, rfl, hP3, hW3, hN3⟩)
          obtain ⟨σp, outp, hexp, rfl, m3, hσp, hP3, hW3, hN3⟩ := hpushEx
          have hnoPush : stmtNoAF (fun _ => false)
              (Stmt.block ([set (fx "_r" (Tpool.nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r")] ++ [])) = true := rfl
          have h3meta := execAt_noAF (fun _ _ h => by cases h) hnoPush hexp
          rw [hσp] at h3meta hexp
          have h3al : m3.al = m.al := h3meta.1.trans hal
          have h3ah : m3.ah = .alloc ⟨.strct c.elem, none⟩ mi.next :: mi.ah := h3meta.2.1
          have h3nx : m3.next = m.next + (k + 1) := by rw [hN3]; simp [mAdd, Tpool.addRow, hnx]; omega
          have h3nx' : m3.next = mi.next + 1 := by rw [hN3]; rfl
          have hk2 : loc2.get? "_k" = some (.u32 (UInt32.ofNat k)) := by
            rw [Env.get?_set_ne _ (by decide)]; exact hk1
          -- Step through the 2 push statements + `_k = _k + 1`
          have hStepPush : Ex p (cl p d)
              ([set (fx "_r" (Tpool.nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r"),
                set (lv "_k") (add (rv "_k") (u32l 1))]) (mAdd.toStore loc2)
              (fun σ out => out = .normal ∧ I (k + 1) σ) := by
            have hstepK : Ex p (cl p d) [set (lv "_k") (add (rv "_k") (u32l 1))] (m3.toStore loc2)
                (fun σ out => out = .normal ∧ I (k + 1) σ) := by
              refine s_var (by rw [hk2]; rfl)
                (ev_bin_ok (by decide) (by decide) (ev_var hk2) (ev_lit_u32 1) rfl) ?_
              refine ex_nil ⟨rfl, k + 1, false, m3, _, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩,
                ⟨?_, h3al, h3nx, ?_, ?_⟩⟩
              · rw [Env.get?_set_ne _ (by decide)]; exact hpar2
              · rw [Env.get?_set_self, hk2]; simp [UInt32.ofNat_add]
              · rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs1
              · rw [Env.get?_set_ne _ (by decide), hrn]; rfl
              · rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact hi1
              · rw [freshRows_succ, ← hnx]
                simpa [List.erase_cons_head] using hP3
              · refine hW.trans (PWrites.trans ⟨by simp [Tpool.addRow],
                  fun r _ hrs => Tpool.readMem_addRow (Tpool.root_ne_next hP.fresh hrs)⟩
                  (hW3.mono fun r hr' => ?_))
                rcases hr' with rfl | rfl
                · exact Or.inr ⟨mi.next, by omega, rfl⟩
                · exact Or.inl rfl
              · simp only [SimRel, Bool.false_eq_true, if_false, true_and]
                rw [h3ah, h3nx', hResEq]
                simp [Nat.add_assoc, Nat.add_comm]
            obtain ⟨σk, outk, hexk, hqk⟩ := hstepK
            refine ⟨σk, outk, ?_, hqk⟩
            have hseq : Stmt.block [set (fx "_r" (Tpool.nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r"),
                set (lv "_k") (add (rv "_k") (u32l 1))] =
                .seq (set (fx "_r" (Tpool.nextF c)) (c.rpf "free"))
                  (.seq (set (c.pf "free") (rv "_r")) (set (lv "_k") (add (rv "_k") (u32l 1)))) := rfl
            have hseq2 : Stmt.block ([set (fx "_r" (Tpool.nextF c)) (c.rpf "free"), set (c.pf "free") (rv "_r")] ++ []) =
                .seq (set (fx "_r" (Tpool.nextF c)) (c.rpf "free")) (set (c.pf "free") (rv "_r")) := rfl
            rw [hseq2, execAt_seq'] at hexp
            cases hs1 : execAt p (cl p d) (set (fx "_r" (Tpool.nextF c)) (c.rpf "free")) (mAdd.toStore loc2) with
            | error e => rw [hs1] at hexp; cases hexp
            | ok r1 =>
              rw [hs1] at hexp
              obtain ⟨σ1, o1⟩ := r1
              cases o1 with
              | ret _ => simp [bind, Except.bind] at hexp
              | normal =>
                simp only [bind, Except.bind] at hexp
                rw [hseq, execAt_seq', hs1]
                simp only [bind, Except.bind, execAt_seq', hexp]
                exact hexk
          exact hStepPush
    · -- out of iterations
      rintro σ ⟨k, st, mi, loc, rfl, hL, ⟨hP, hal, hnx, hW, hSim⟩⟩
      rw [toStore_setLocal]
      cases st with
      | true =>
        simp only [SimRel, if_true] at hSim
        obtain ⟨hkEq, hah, hnx0⟩ := hSim
        rw [hkEq] at hL hP
        exact ⟨mi, _, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hL.2.1, hP, hW, hal, hah, hnx0⟩
      | false =>
        simp only [SimRel, Bool.false_eq_true, if_false] at hSim
        obtain ⟨hkEq, hResEq⟩ := hSim
        simp only [Nat.sub_self, poolReserveSim, Nat.add_zero] at hResEq
        have h1 : k = res0.1 := by rw [hkEq, hResEq]
        have h2 : mi.ah = res0.2.1 := by rw [hResEq]
        have h3 : mi.next = res0.2.2 := by rw [hResEq]
        rw [h1] at hL hP
        exact ⟨mi, _, rfl, by rw [Env.get?_set_ne _ (by decide)]; exact hL.2.1, hP, hW, hal, h2, h3⟩
    · -- base case `i = 0`
      exact ⟨0, false, m, loc0, rfl, ⟨hpar0, hk0, hs0, by rw [hr0]; rfl, by rw [hi0]; rfl⟩,
        ⟨hr, rfl, rfl, PWrites.refl _ _, by simp [SimRel, res0]⟩⟩)
  exact ⟨m', hcall, hp', hw', hal', hah', hnx'⟩

/-- Prepending a list `xs` to one branch `t ∈ l` of a nodup `flatMap` permutes with prepending `xs` to the whole `flatMap`. -/
theorem flatMap_prepend_perm {α β : Type} [DecidableEq α] {f : α → List β} {t : α}
    {l : List α} (hnd : l.Nodup) (ht : t ∈ l) :
    ∀ xs : List β,
      (l.flatMap fun a => if a == t then xs ++ f a else f a).Perm (xs ++ l.flatMap f)
  | [] => by
    have hEq : (l.flatMap fun a => if a == t then [] ++ f a else f a) = l.flatMap f := by
      congr 1; funext a; cases (a == t) <;> rfl
    rw [hEq]; exact List.Perm.refl _
  | x :: xs => by
    have ih := flatMap_prepend_perm (f := f) hnd ht xs
    have hstep := flatMap_insert_perm (f := fun a => if a == t then xs ++ f a else f a) (x := x) hnd ht
    have hfun : (fun a => if a = t then x :: (if a == t then xs ++ f a else f a)
        else (if a == t then xs ++ f a else f a)) =
        (fun a => if a == t then (x :: xs) ++ f a else f a) := by
      funext a
      by_cases he : a = t
      · subst he; simp
      · simp [he]
    rw [hfun] at hstep
    exact hstep.trans (ih.cons x)

/-- **Exact `Tpool.Reserve(n)` at owner `po` on `V.Abs`**: puts `k` fresh rows (`freshRows m.next k`)
onto pool `t`'s free list at `po`, updates `(ah, next)` identically to `poolReserveSim`, and preserves
`V.Abs` on `poolReserveDb V s t po (freshRows m.next k)`. -/
theorem pool_reserve_exact (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : V.Abs m s)
    {t : Fin V.np} {po : Obj} (hpo : V.OwnerK s (V.poolOwn t) po)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    (hlkR : lookupFun p ((V.pool t).fn "Reserve") = .ok (Tpool.reserveDef (V.pool t)))
    (n : UInt32) (d : Nat) :
    let res := poolReserveSim m.al (V.pool t).elem n.toNat m.ah m.next
    ∃ m', callAt p d m ((V.pool t).fn "Reserve") (argsV (V.pool t) po.path ++ [.u32 n]) =
        .ok (m', some (.u32 (UInt32.ofNat res.1))) ∧
      V.Abs m' (poolReserveDb V s t po (freshRows m.next res.1)) ∧
      m'.al = m.al ∧ m'.ah = res.2.1 ∧ m'.next = res.2.2 := by
  obtain ⟨F, hAF⟩ := hA
  have hown : OwnerAt (V.pool t) po.path := VSch.ownerAt_pool hZ hpo
  obtain ⟨m', hc, hpool', hpw, hal', hah', hnx'⟩ :=
    tpool_reserve_exact hlkR hz hn hown (hAF.pool t po hpo) n d
  let res := poolReserveSim m.al (V.pool t).elem n.toNat m.ah m.next
  let fresh := freshRows m.next res.1
  let s' := poolReserveDb V s t po fresh
  let F' : Fin V.np → Obj → List Nat := fun t' o => if t' == t && o == po then fresh ++ F t po else F t' o
  have hf' : m'.Fresh := hpool'.fresh
  have hpo_inlOk : V.InlOk s po := poolOwn_inlOk hN hpo
  -- Every readable path in `m` not overlapping `fldPath po.path (freeF (V.pool t))` is preserved.
  have ag : ∀ r, (readMem m r).isSome →
      (fldPath po.path (Tpool.freeF (V.pool t))).overlaps r = false → readMem m' r = readMem m r := by
    intro r hrs hno
    refine hpw.2 r (fun w hw => ?_) hrs
    rcases hw with rfl | ⟨b, hb, hroot⟩
    · exact hno
    · apply overlaps_of_root_ne
      intro heq
      rw [hroot] at heq
      have hlt : b < m.next := readMem_root_lt hAF.fresh heq.symm hrs
      omega
  have noClash_pool : ∀ (y : Obj) (g : Ident), V.InlOk s y → V.NotInl s y g →
      (y = po → g ≠ Tpool.freeF (V.pool t)) → ¬ Clash po (Tpool.freeF (V.pool t)) y g := by
    intro y g hyI hyN hne hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨r, i, -, hye⟩ | ⟨r, i, rfl, hpoe⟩
    · exact hne rfl rfl
    · obtain ⟨yb, rfl, hybi⟩ := hyI r (Tpool.freeF (V.pool t)) i hye
      exact hN.freeInl t (V.inlAt_name hybi)
    · obtain ⟨pb, rfl, hpbi⟩ := hpo_inlOk r g i hpoe
      exact hyN pb rfl hpbi
  have agObj : ∀ (y : Obj) (g : Ident), ¬ Clash po (Tpool.freeF (V.pool t)) y g →
      (rdP m y.path g).isSome → rdP m' y.path g = rdP m y.path g := fun y g hnc hrs =>
    ag _ hrs (Bool.eq_false_iff.mpr fun hov => hnc (ofp_clash po y _ g hov))
  -- po is not an array block
  have po_not_arr : ∀ b' vs, readMem m ⟨.blk b', []⟩ = some (.arr vs) → po.path.root ≠ .blk b' := by
    intro b' vs hvs er
    have hhead : (readMem m (fldPath po.path (Tpool.freeF (V.pool t)))).isSome := by
      have := (hAF.pool t po hpo).head; simp only [rdP] at this; rw [this]; rfl
    rw [readMem_blk_root] at hvs
    unfold VSch.OwnerK at hpo
    cases hpw' : V.poolOwn t with
    | root => rw [hpw'] at hpo; subst hpo; simp at er
    | rows _ =>
      rw [hpw'] at hpo; obtain ⟨pb, -, rfl⟩ := hpo
      have e : pb = b' := by simpa using er
      subst e
      simp [readMem, Store.readPath, Store.rootVal, Mem.toStore, fldPath, hvs, Value.getPath, Value.getStep] at hhead
    | inl _ a _ =>
      rw [hpw'] at hpo; obtain ⟨pb, -, i, -, rfl⟩ := hpo
      have e : pb = b' := by simpa using er
      subst e
      simp [readMem, Store.readPath, Store.rootVal, Mem.toStore, fldPath, hvs, Value.getPath, Value.getStep] at hhead
  have ownR : ∀ k o, V.Owner s k o → ∀ f ∈ (V.spec s k).on, rdP m' o.path f = rdP m o.path f := by
    intro k o ho f hf
    have hf' : f ∈ (V.ix k).on := by rw [← (V.ix k).on_eq (V.key s k)]; exact hf
    exact agObj o f (noClash_pool o f (V.owner_inlOk hN ho) (V.notInl_of_name (hN.inlI k f (Or.inl hf')))
      (fun _ ef => hN.free k t (ef ▸ hf'))) ((V.spec s k).repReadable (hAF.rep k o ho) _ (Or.inl ⟨o.path, f, rfl, hf, rfl⟩))
  have auxS : ∀ k o, V.Owner s k o → ∀ w, (V.ix k).aux m' o.path w ↔ (V.ix k).aux m o.path w := by
    intro k o ho w
    have := (V.spec s k).auxReads (m := m) (m' := m') (o := o.path)
      (fun r ⟨x, f, hx, hf, e⟩ => by subst hx; subst e; exact ownR k o ho f hf) w
    rw [(V.ix k).aux_eq] at this; exact this
  have hlt : ∀ t' o' x, x ∈ F t' o' ++ s.live t' o' → x < m.next := fun t' o' x hx => by
    by_cases ho' : V.OwnerK s (V.poolOwn t') o'
    · exact (hAF.pool t' o' ho').lt x hx
    · obtain ⟨h1, h2⟩ := hAF.pempty t' o' ho'; rw [h1, h2] at hx; cases hx
  have hnd' : (V.poolRows s' F').Nodup := by
    have hpo_nd : (V.ownersOf s (V.poolOwn t)).Nodup := V.ownersOf_nodup hN.poolOrd hAF.nodup (V.poolOwn t)
    have hpo_mem : po ∈ V.ownersOf s (V.poolOwn t) := (V.mem_ownersOf_iff' s _ _).mpr hpo
    have hperm : (V.poolRows s' F').Perm (fresh ++ V.poolRows s F) := by
      unfold VSch.poolRows
      have hown_eq : ∀ w, V.ownersOf s' w = V.ownersOf s w := fun _ => rfl
      refine (nodup_perm_flatMap (g := fun t' =>
          if t' == t then fresh ++ (V.ownersOf s (V.poolOwn t')).flatMap (fun o => F t' o ++ s.live t' o)
          else (V.ownersOf s (V.poolOwn t')).flatMap (fun o => F t' o ++ s.live t' o)) (fun t' => ?_) _).trans
        (flatMap_prepend_perm (finRange_nodup V.np) (List.mem_finRange t) fresh)
      rw [hown_eq]
      change ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F' t' o ++ s.live t' o).Perm _
      by_cases he : t' = t
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte]
        have hEq : ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F' t' o ++ s.live t' o) =
            ((V.ownersOf s (V.poolOwn t')).flatMap fun o => if o == po then fresh ++ (F t' o ++ s.live t' o) else F t' o ++ s.live t' o) := by
          congr 1; funext o
          by_cases eo : o = po
          · subst eo; simp [F', List.append_assoc]
          · simp [F', eo]
        rw [hEq]
        exact flatMap_prepend_perm hpo_nd hpo_mem fresh
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        have hEq : ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F' t' o ++ s.live t' o) =
            ((V.ownersOf s (V.poolOwn t')).flatMap fun o => F t' o ++ s.live t' o) := by
          congr 1; funext o; simp [F', he]
        rw [hEq]
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨freshRows_nodup m.next res.1, hAF.nodup, fun a ha b hb heq => ?_⟩
    subst heq
    have ha1 := (mem_freshRows_iff.mp ha).1
    obtain ⟨t', -, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨o', -, hb''⟩ := List.mem_flatMap.mp hb'
    have hb1 := hlt t' o' a hb''
    omega
  refine ⟨m', hc, ⟨F', ?_⟩, hal', hah', hnx'⟩
  refine
    { fresh := hf'
      pool := fun t' po' hpo' => by
        by_cases he : t' = t ∧ po' = po
        · obtain ⟨rfl, rfl⟩ := he; simpa [F', s', poolReserveDb] using hpool'
        · have hne : (t', po') ≠ (t, po) := fun h => he (Prod.mk.inj h)
          have hbf : (t' == t && po' == po) = false := by
            cases h1 : t' == t <;> cases h2 : po' == po <;> simp_all
          simp only [F', poolReserveDb, hbf, Bool.false_eq_true, ↓reduceIte]
          refine pool_keepW (hAF.pool t' po' hpo') hpw hf' (fun w hw => ?_) (fun w hw b hb => ?_)
          · rcases hw with rfl | ⟨b, hb, hroot⟩
            · refine Bool.eq_false_iff.mpr fun hov => ?_
              refine noClash_pool po' (Tpool.freeF (V.pool t')) (poolOwn_inlOk hN hpo')
                (V.notInl_of_name (hN.freeInl t')) (fun epo ef => ?_) (ofp_clash po po' _ _ hov)
              subst epo
              have hnt : t' ≠ t := fun ht => hne (Prod.ext ht rfl)
              exact V.ownerK_apart hN.poolOrd hAF.nodup hAF.pempty hpo' hpo (hZ.free t' t hnt ef)
            · apply overlaps_of_root_ne
              have hhead : (readMem m (fldPath po'.path (Tpool.freeF (V.pool t')))).isSome := by
                have := (hAF.pool t' po' hpo').head; simp only [rdP] at this; rw [this]; rfl
              intro e; rw [hroot] at e
              have := readMem_root_lt hAF.fresh (P := fldPath po'.path (Tpool.freeF (V.pool t'))) e.symm hhead
              omega
          · rcases hw with rfl | ⟨b', hb', hroot⟩
            · simp only [fldPath]
              rcases V.owner_root' hpo with er | ⟨pt, pb, hpb, er⟩
              · simp [er]
              · rw [er]; intro eb; cases eb; exact V.live_not_free hN.poolOrd hAF.nodup hAF.pempty hpb hb
            · have := (hAF.pool t' po' hpo').lt b (List.mem_append_left _ hb)
              rw [hroot]; intro e; cases e; omega
      pempty := fun t' po' hno => by
        have hbf : (t' == t && po' == po) = false := by
          by_cases he : t' = t ∧ po' = po
          · obtain ⟨rfl, rfl⟩ := he; exact absurd hpo hno
          · cases h1 : t' == t <;> cases h2 : po' == po <;> simp_all
        simp only [F', poolReserveDb, hbf, Bool.false_eq_true, ↓reduceIte]
        exact hAF.pempty t' po' hno
      freeN := fun t' po' => by
        by_cases he : t' = t ∧ po' = po
        · obtain ⟨rfl, rfl⟩ := he; simp [F', poolReserveDb, hAF.freeN t' po', fresh, res]
        · have hbf : (t' == t && po' == po) = false := by
            cases h1 : t' == t <;> cases h2 : po' == po <;> simp_all
          simp only [F', poolReserveDb, hbf, Bool.false_eq_true, ↓reduceIte]
          exact hAF.freeN t' po'
      clear := fun t' hflat b hb z hz' => by
        have hcl := hAF.clear t' hflat b hb z hz'
        cases hov : (fldPath po.path (Tpool.freeF (V.pool t))).overlaps (pathApp (rowP b) z.1)
        · rw [ag _ hcl hov]; exact hcl
        · rw [overlaps_symm] at hov
          have heq : pathApp (rowP b) z.1 = fldPath po.path (Tpool.freeF (V.pool t)) := by
            have hlf := V.flat_leaf hflat z hz'
            cases hz1 : z.1 with
            | nil => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
            | cons s1 rest1 =>
              cases s1 with
              | idx _ => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
              | fld g1 =>
                cases rest1 with
                | nil =>
                  rw [hz1] at hlf hov
                  simp only [VSch.LeafB, Bool.not_eq_true'] at hlf
                  unfold VSch.OwnerK at hpo
                  cases hpw' : V.poolOwn t with
                  | root => rw [hpw'] at hpo; subst hpo; simp [pathApp, rowP, fldPath, Path.overlaps] at hov
                  | rows pt =>
                    rw [hpw'] at hpo; obtain ⟨pb, -, rfl⟩ := hpo
                    simp only [pathApp, rowP, Obj.path_row, fldPath, List.nil_append, Path.overlaps,
                      List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Root.blk.injEq,
                      PathStep.fld.injEq, and_true] at hov
                    obtain ⟨eb, eg⟩ := hov
                    rcases eg with rfl | rfl <;> simp [pathApp, rowP, fldPath, eb]
                  | inl pt pa pn =>
                    rw [hpw'] at hpo; obtain ⟨pb, hpb, pi, -, rfl⟩ := hpo
                    simp only [pathApp, rowP, Obj.path_inl, fldPath, List.nil_append, List.cons_append,
                      Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                      Root.blk.injEq, PathStep.fld.injEq, and_true, Bool.and_false] at hov
                    obtain ⟨eb, eg⟩ := hov
                    rcases eg with rfl | h
                    · obtain rfl := V.live_apart hN.poolOrd hAF.nodup hAF.pempty (eb ▸ hb) hpb
                      have hmem : (V.inls t').any (fun a => a.1 == g1) = true :=
                        List.any_eq_true.mpr ⟨(g1, pn), hN.poolOwnInl t t' g1 pn hpw', by simp⟩
                      rw [hmem] at hlf; cases hlf
                    · cases h
                | cons s2 rest2 =>
                  cases s2 with
                  | fld _ => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
                  | idx i2 =>
                    cases rest2 with
                    | nil => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
                    | cons s3 rest3 =>
                      cases s3 with
                      | idx _ => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
                      | fld g3 =>
                        cases rest3 with
                        | cons _ _ => rw [hz1] at hlf; simp [VSch.LeafB] at hlf
                        | nil =>
                          rw [hz1] at hlf hov
                          simp only [VSch.LeafB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlf
                          obtain ⟨⟨a0, n0⟩, ha0, ea0, -⟩ := hlf
                          simp only at ea0; subst ea0
                          unfold VSch.OwnerK at hpo
                          cases hpw' : V.poolOwn t with
                          | root => rw [hpw'] at hpo; subst hpo; simp [pathApp, rowP, fldPath, Path.overlaps] at hov
                          | rows pt =>
                            rw [hpw'] at hpo; obtain ⟨pb, -, rfl⟩ := hpo
                            simp only [pathApp, rowP, Obj.path_row, fldPath, List.nil_append, Path.overlaps,
                              List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Root.blk.injEq,
                              PathStep.fld.injEq, Bool.and_false, and_true] at hov
                            obtain ⟨-, eg⟩ := hov
                            rcases eg with h | eg
                            · cases h
                            · have hmem : a0 ∈ V.inlNames :=
                                List.mem_flatMap.mpr ⟨t', List.mem_finRange t', List.mem_map.mpr ⟨(a0, n0), ha0, rfl⟩⟩
                              exact absurd (eg ▸ hmem) (hN.freeInl t)
                          | inl pt pa pn =>
                            rw [hpw'] at hpo; obtain ⟨pb, -, pi, -, rfl⟩ := hpo
                            simp only [pathApp, rowP, Obj.path_inl, fldPath, List.nil_append, List.cons_append,
                              Path.overlaps, List.isPrefixOf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                              Root.blk.injEq, PathStep.fld.injEq, PathStep.idx.injEq, and_true] at hov
                            obtain ⟨eb, eg⟩ := hov
                            rcases eg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [pathApp, rowP, fldPath, eb]
          rw [heq]
          have hh := hpool'.head; simp only [rdP] at hh; rw [hh]; rfl
      nodup := hnd'
      val := fun y f hy => by
        have hval := hAF.val y f hy
        have hrs : (rdP m y.path f).isSome := by rw [hval]; rfl
        exact (agObj y f (noClash_pool y f (V.valAt_inlOk hy) (V.notInl_val hN hAF.nodup hAF.pempty hy)
          (fun _ ef => hN.freeV t (ef ▸ V.valAt_name hy))) hrs).trans hval
      rep := fun k o ho => (V.spec s k).repReads (hAF.rep k o ho) (fun r hr => by
        rcases hr with ⟨x, f, rfl, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | hx
        · exact ownR k o ho f hf
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (((V.ix k).rows_tv _ _ _).mp hx)
          have hf' : f ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hf
          exact agObj (.row b) f (noClash_pool (.row b) f (V.inlOk_row b)
            (V.notInl_of_name (hN.inlI k f (Or.inr hf'))) (fun _ ef => hN.freeR k t (ef ▸ hf')))
            ((V.spec s k).repReadable (hAF.rep k o ho) _ (Or.inr ⟨rowP b, f, hx, hf, rfl⟩))
        · obtain ⟨b, vs, rfl, hvs, -⟩ := (V.spec s k).auxPtr (hAF.rep k o ho) _ hx
          exact ag _ (by rw [hvs]; rfl) (overlaps_of_root_ne (by simp [fldPath]; exact po_not_arr b vs hvs)))
      empty := hAF.empty
      live := hAF.live
      uniq := hAF.uniq
      ready := fun k b hb hno => (V.ix k).rready_reads _ m m' _ (hAF.ready k b hb hno) (fun r ⟨x, f, hx, hf, e⟩ => by
        subst hx; subst e
        have hf' : f ∈ (V.ix k).rn := by rw [← (V.ix k).rn_eq (V.key s k)]; exact hf
        exact agObj (.row b) f (noClash_pool (.row b) f (V.inlOk_row b)
          (V.notInl_of_name (hN.inlI k f (Or.inr hf'))) (fun _ ef => hN.freeR k t (ef ▸ hf')))
          ((V.spec s k).readyReadable (((V.ix k).ready_tv _ _ (rowP b) [] _).mpr (hAF.ready k b hb hno)) _
            ⟨rowP b, f, rfl, hf, rfl⟩))
      room := fun k o ho => by
        rw [(V.ix k).room_reads m m' o.path (fun f hf => ownR k o ho f (by rw [(V.ix k).on_eq]; exact hf))]
        exact hAF.room k o ho
      ary := fun c w hcw o ho => by
        have hpo_step : ∃ g0 rest0, (fldPath po.path (Tpool.freeF (V.pool t))).steps = .fld g0 :: rest0 := by
          unfold VSch.OwnerK at hpo
          cases hpw' : V.poolOwn t with
          | root => rw [hpw'] at hpo; subst hpo; exact ⟨Tpool.freeF (V.pool t), [], rfl⟩
          | rows _ => rw [hpw'] at hpo; obtain ⟨_, _, rfl⟩ := hpo; exact ⟨Tpool.freeF (V.pool t), [], rfl⟩
          | inl _ a _ => rw [hpw'] at hpo; obtain ⟨_, _, i, _, rfl⟩ := hpo; exact ⟨a, [.idx i, .fld (Tpool.freeF (V.pool t))], rfl⟩
        refine ary_keep (hAF.ary c w hcw o ho) hpw (fun w0 hw0 => ⟨fun f hf => ?_, fun b hB i hi => ⟨?_, fun z hz' => ?_⟩⟩)
        · rcases hw0 with rfl | ⟨b, hb, hroot⟩
          · refine Bool.eq_false_iff.mpr fun hov => ?_
            exact noClash_pool o f (V.ownerK_inlOk hN hcw ho) (V.notInl_of_name (hN.tnames c w hcw f hf).1)
              (fun _ ef => (hN.tnames c w hcw f hf).2.2.2.2 t ef) (ofp_clash po o _ f hov)
          · apply overlaps_of_root_ne
            have hT := hAF.ary c w hcw o ho
            have hltO : o.path.root ≠ .blk b := by
              have hrd : (rdP m o.path (Tary.nF c)).isSome := by rw [hT.n]; rfl
              intro heq
              have := readMem_root_lt hAF.fresh (P := fldPath o.path (Tary.nF c)) heq hrd
              omega
            simpa [fldPath, hroot] using Ne.symm hltO
        · rcases hw0 with rfl | ⟨b', hb', hroot⟩
          · obtain ⟨g0, rest0, hst⟩ := hpo_step
            have h1 := fld_idx_disj (fldPath po.path (Tpool.freeF (V.pool t))).root (.blk b) g0 i rest0 []
            cases hp0 : fldPath po.path (Tpool.freeF (V.pool t)) with
            | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [Tary.elemP] using h1
          · apply overlaps_of_root_ne
            have hT := hAF.ary c w hcw o ho
            have hrd : (readMem m (Tary.elemP b i)).isSome := ((hT.arr b hB).1 i hi).1
            have hltB := readMem_root_lt hAF.fresh (P := Tary.elemP b i) rfl hrd
            simp only [Tary.elemP, hroot]
            intro e; cases e; omega
        · rcases hw0 with rfl | ⟨b', hb', hroot⟩
          · obtain ⟨g0, rest0, hst⟩ := hpo_step
            have h1 := fld_idx_disj (fldPath po.path (Tpool.freeF (V.pool t))).root (.blk b) g0 i rest0 z.1
            cases hp0 : fldPath po.path (Tpool.freeF (V.pool t)) with
            | mk r0 st0 => rw [hp0] at hst h1; simp only at hst h1; rw [hst]; simpa [pathApp, Tary.elemP] using h1
          · apply overlaps_of_root_ne
            have hT := hAF.ary c w hcw o ho
            have hrd : (readMem m (pathApp (Tary.elemP b i) z.1)).isSome := ((hT.arr b hB).1 i hi).2 z hz'
            have hltB := readMem_root_lt hAF.fresh (P := pathApp (Tary.elemP b i) z.1) rfl hrd
            simp only [pathApp, Tary.elemP, hroot]
            intro e; cases e; omega
      apos := hAF.apos
      aapart := hAF.aapart
      apart := fun k o k' o' ho ho' hne w a1 a2 =>
        hAF.apart k o k' o' ho ho' hne w ((auxS k o ho w).mp a1) ((auxS k' o' ho' w).mp a2) }

end PoolExact

/-! ## 4. Exact `Tary.AbsReserveMaybe` and `Tary` operations on `V.Abs` -/

/-- Exact capacity formula of `Tary.AbsReserveMaybe(n)` when growing from `mx < n`. -/
def taryGrowthCap (mx n : Nat) : Nat := max (max (2 * mx) n) 4

/-- Exact allocator-history update of `Tary.AbsReserveMaybe(n)` on a granted growth. -/
def taryGrowthAh (c : FieldCtx) (B : Option Nat) (nm next : Nat) (ah : List AllocEv) : List AllocEv :=
  match B with
  | some ob => .free ob :: .alloc ⟨.strct c.elem, some nm⟩ next :: ah
  | none    => .alloc ⟨.strct c.elem, some nm⟩ next :: ah

section TaryExact

variable {p : Program} {V : VSch p} {m : Mem} {s : View.State V.np V.ni}

/-- Low-level exact `Tary.AbsReserveMaybe` on `Tary.RepB`, tracking `(al, ah, next)`,
exact new block `some m.next`, and exact new capacity `taryGrowthCap mx n`. -/
theorem tary_absReserveMaybe_exact {c : FieldCtx} {structs : List StructDef}
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c structs))
    (hz : ZOk c structs p) {o : Path} {B : Option Nat} {mx : Nat} {es : List Tary.Row}
    (hown : OwnerAt c o) (hr : Tary.RepB c structs m o B mx es) (hfresh : m.Fresh)
    (hpos : ∀ b, B = some b → 0 < mx)
    (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (d : Nat) :
    (n.toNat ≤ mx →
      callAt p d m (c.fn "AbsReserveMaybe") (argsV c o ++ [.u32 n]) = .ok (m, some (.bool true))) ∧
    (mx < n.toNat →
      let nm := taryGrowthCap mx n.toNat
      let req : AllocReq := ⟨.strct c.elem, some nm⟩
      (m.al.grant m.ah req = false →
        callAt p d m (c.fn "AbsReserveMaybe") (argsV c o ++ [.u32 n]) =
          .ok ({ m with ah := .refuse req :: m.ah }, some (.bool false))) ∧
      (m.al.grant m.ah req = true →
        ∃ m', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
          Tary.RepB c structs m' o (some m.next) nm es ∧
          PWrites (Tary.opW c m o) m m' ∧ m'.Fresh ∧
          m'.al = m.al ∧ m'.ah = taryGrowthAh c B nm m.next m.ah ∧ m'.next = m.next + 1)) := by
  have hg := hr.glob hown
  obtain ⟨z, hz0, hzw⟩ := hz.zero
  have hfr := frame_fnPV (c := c) (m := m) hown hg (op := "AbsReserveMaybe") (ps := [("n", .scalar .u32)])
    (r := some (.scalar .bool)) (ls := Tary.absLs c) (body := Tary.absMSS c structs) rfl (by
      intro ld hld
      simp only [Tary.absLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.u32 n]) rfl
  generalize hloc : frameOfV c o [("n", .scalar .u32)] [.u32 n] (Tary.absLs c) = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [Tary.absLs, Tary.arrL]; frame_get hown
  have hnl : loc0.get? "n" = some (.u32 n) := by rw [← hloc]; simp only [Tary.absLs, Tary.arrL]; frame_get hown
  have hsome : ∀ y ∈ ["_old", "_nm", "_i", "_cnt", "_ob", "_nb"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [Tary.absLs, Tary.arrL]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> frame_get hown
  have hmxN : (UInt32.ofNat mx).toNat = mx := Tary.u32_toNat (by have := hr.bound; omega)
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (hsome "_old" (by simp))
  have hx1 := x_set_var (p := p) (c := cl p d) hw0 (ev_pq hpar hr.max)
  generalize hl1 : loc0.set "_old" (.u32 (UInt32.ofNat mx)) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_old" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1old : loc1.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by rw [← hl1, Env.get?_set_self, hw0]; rfl
  have hlt : evalExpr (m.toStore loc1) (lt (rv "_old") (rv "n")) = .ok (.bool (decide (mx < n.toNat))) := by
    refine (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var (by rw [h1 _ (by decide)]; exact hnl)) rfl).trans ?_
    simp [UInt32.lt_iff_toNat_lt, hmxN]
  refine ⟨fun hle => ?_, fun hgrow => ?_⟩
  · have hng : ¬ (mx < n.toNat) := by omega
    obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some (P := fun m' v => m' = m ∧ v = .bool true) hlk hfr
      Tary.absReserveMaybe_body (by
      simp only [Tary.absMSS]
      refine ex_cons hx1 (ex_when hlt ?_)
      simp only [hng, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
    exact hc
  · dsimp only
    have hmx29 : mx < 2 ^ 29 := by omega
    have hsome1 : ∀ y ∈ ["_nm", "_i", "_cnt", "_ob", "_nb"], (loc1.get? y).isSome := by
      intro y hy
      have hy' : y ≠ "_old" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h1 _ hy']; exact hsome y (List.mem_cons_of_mem _ hy)
    obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hsome1 "_nm" (by simp))
    have hx2 := x_set_var (p := p) (c := cl p d) (m := m) hw1
      (ev_bin_ok (by decide) (by decide) (ev_var h1old) (ev_var h1old) rfl :
        evalExpr (m.toStore loc1) (add (rv "_old") (rv "_old")) = .ok (.u32 (UInt32.ofNat mx + UInt32.ofNat mx)))
    generalize hx0 : UInt32.ofNat mx + UInt32.ofNat mx = x at hx2
    have hxN : x.toNat = 2 * mx := by
      rw [← hx0, UInt32.toNat_add, hmxN, Nat.mod_eq_of_lt (by omega)]; omega
    generalize hl2 : loc1.set "_nm" (.u32 x) = loc2 at hx2
    have h2nm : loc2.get? "_nm" = some (.u32 x) := by rw [← hl2, Env.get?_set_self, hw1]; rfl
    have h2 : ∀ y, y ≠ "_nm" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have hx3 := Tary.x_max_set (prog := p) (cc := cl p d) (m := m) h2nm
      (ev_var (by rw [h2 "n" (by decide), h1 "n" (by decide)]; exact hnl))
    generalize hx2v : (if x.toNat < n.toNat then n else x) = x2 at hx3
    generalize hl3 : loc2.set "_nm" (.u32 x2) = loc3 at hx3
    have h3nm : loc3.get? "_nm" = some (.u32 x2) := by rw [← hl3, Env.get?_set_self, h2nm]; rfl
    have hx4 := Tary.x_max_set (prog := p) (cc := cl p d) (m := m) (e := u32l 4) (b := Nat.toUInt32 4) h3nm rfl
    generalize hx3v : (if x2.toNat < (Nat.toUInt32 4).toNat then Nat.toUInt32 4 else x2) = x3 at hx4
    generalize hl4 : loc3.set "_nm" (.u32 x3) = loc4 at hx4
    have h4nm : loc4.get? "_nm" = some (.u32 x3) := by rw [← hl4, Env.get?_set_self, h3nm]; rfl
    have h4 : ∀ y, y ≠ "_nm" → loc4.get? y = loc1.get? y := fun y hy => by
      rw [← hl4, Env.get?_set_ne _ hy, ← hl3, Env.get?_set_ne _ hy, h2 y hy]
    have hx2N : x2.toNat = max (2 * mx) n.toNat := by
      rw [← hx2v]; split <;> simp_all <;> omega
    have hx3N : x3.toNat = taryGrowthCap mx n.toNat := by
      unfold taryGrowthCap
      rw [← hx3v]; split
      · rename_i h; rw [show (Nat.toUInt32 4).toNat = 4 from rfl] at h ⊢; rw [hx2N] at h; omega
      · rename_i h; rw [show (Nat.toUInt32 4).toNat = 4 from rfl] at h; rw [hx2N] at h ⊢; omega
    let nm := taryGrowthCap mx n.toNat
    have hnmB : nm ≤ 2 ^ 30 := by dsimp only [nm, taryGrowthCap]; omega
    have hnmU : UInt32.ofNat nm = x3 := by
      change UInt32.ofNat (taryGrowthCap mx n.toNat) = x3
      rw [← hx3N]; exact UInt32.ofNat_toNat
    have hreq : allocReq p (m.toStore loc4) (Tary.arrTy c) (some (.var "_nm")) =
        .ok (⟨.strct c.elem, some nm⟩, Value.arrOf nm z) := by
      have hle : taryGrowthCap mx n.toNat ≤ heapBound := by unfold heapBound taryGrowthCap; omega
      simp only [allocReq, evalIndex, Store.getLocal, Mem.toStore, h4nm, hx3N, Tary.arrTy, hle, if_true, hz0,
        bind, Except.bind]
      rfl
    obtain ⟨w5, hw5⟩ := Option.isSome_iff_exists.mp (show (loc4.get? "_nb").isSome by
      rw [h4 _ (by decide)]; exact hsome1 "_nb" (by simp))
    refine ⟨fun hgr => ?_, fun hgr => ?_⟩
    · have hx5 := x_alloc_none (p := p) (c := cl p d) hw5 hreq hgr
      have h5nb : (loc4.set "_nb" .null).get? "_nb" = some .null := by rw [Env.get?_set_self, hw5]; rfl
      obtain ⟨m', v, hc, rfl, rfl⟩ := callAt_some
        (P := fun m' v => m' = { m with ah := .refuse ⟨.strct c.elem, some nm⟩ :: m.ah } ∧ v = .bool false)
        hlk hfr Tary.absReserveMaybe_body (by
        simp only [Tary.absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_cons hx5 (ex_when (β := true) ?_ ?_))))
        · exact ev_bin_ok (o := .eq) (by decide) (by decide) (ev_var h5nb) rfl rfl
        · simp only [if_true, List.cons_append, List.nil_append]
          exact ex_ret (x_ret_some rfl) ⟨_, rfl, rfl, rfl⟩)
      exact hc
    · have hx5 := x_alloc_some (p := p) (c := cl p d) hw5 hreq hgr
      change execAt p (cl p d) _ (m.toStore loc4) =
        .ok ((allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩).toStore
          (loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩)), .normal) at hx5
      generalize hmA : allocM m (Value.arrOf nm z) ⟨.strct c.elem, some nm⟩ = mA at hx5
      generalize hl5 : loc4.set "_nb" (.ptr ⟨.blk m.next, []⟩) = loc5 at hx5
      have h5nb : loc5.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by rw [← hl5, Env.get?_set_self, hw5]; rfl
      have h5 : ∀ y, y ≠ "_nb" → y ≠ "_nm" → loc5.get? y = loc1.get? y := fun y a b => by
        rw [← hl5, Env.get?_set_ne _ a, h4 y b]
      have hoN : o.root ≠ .blk m.next := by
        have := Tpool.root_ne_next hfresh (P := fldPath o (Tary.nF c))
          (by rw [show readMem m (fldPath o (Tary.nF c)) = rdP m o (Tary.nF c) from rfl, hr.n]; rfl)
        simpa [fldPath] using this
      have hkA : ∀ r, r.root ≠ .blk m.next → readMem mA r = readMem m r := fun r h => by
        rw [← hmA]; exact readMem_alloc_ne h
      have hpA : ∀ f, rdP mA o f = rdP m o f := fun f => hkA _ (by simpa [fldPath] using hoN)
      have hx6 : execAt p (cl p d) (when (eq (rv "_nb") (.null (Tary.arrTy c))) [ret (bl false)]) (mA.toStore loc5) =
          .ok (mA.toStore loc5, .normal) := by
        have := ex_when (prog := p) (c := cl p d) (as := []) (Q := fun σ o => σ = mA.toStore loc5 ∧ o = .normal)
          (e := eq (rv "_nb") (.null (Tary.arrTy c))) (ss := [ret (bl false)])
          (β := false) (ev_bin_ok (o := .eq) (b := .null (Tary.arrTy c)) (vb := .null) (by decide) (by decide) (ev_var h5nb) rfl rfl)
          (ex_nil ⟨rfl, rfl⟩)
        obtain ⟨σ', o', hx, rfl, rfl⟩ := ThashC.Th.ex_single this
        exact hx
      obtain ⟨w6, hw6⟩ := Option.isSome_iff_exists.mp (show (loc5.get? "_ob").isSome by
        rw [h5 _ (by decide) (by decide)]; exact hsome1 "_ob" (by simp))
      have hpar5 : loc5.get? "parent" = some (.ptr o) := by rw [h5 _ (by decide) (by decide), h1 _ (by decide)]; exact hpar
      have hx7 := x_set_var (p := p) (c := cl p d) hw6 (ev_pq hpar5 (by rw [hpA]; exact hr.elems))
      generalize hl6 : loc5.set "_ob" (Tary.blkV B) = loc6 at hx7
      obtain ⟨w7, hw7⟩ := Option.isSome_iff_exists.mp (show (loc6.get? "_cnt").isSome by
        rw [← hl6, Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_cnt" (by simp))
      have hpar6 : loc6.get? "parent" = some (.ptr o) := by rw [← hl6, Env.get?_set_ne _ (by decide)]; exact hpar5
      have hx8 := x_set_var (p := p) (c := cl p d) hw7 (ev_pq hpar6 (by rw [hpA]; exact hr.n))
      generalize hl7 : loc6.set "_cnt" (.u32 (UInt32.ofNat es.length)) = loc7 at hx8
      have h7 : ∀ y, y ≠ "_cnt" → y ≠ "_ob" → loc7.get? y = loc5.get? y := fun y a b => by
        rw [← hl7, Env.get?_set_ne _ a, ← hl6, Env.get?_set_ne _ b]
      have h7ob : loc7.get? "_ob" = some (Tary.blkV B) := by
        rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6, Env.get?_set_self, hw6]; rfl
      have h7cnt : loc7.get? "_cnt" = some (.u32 (UInt32.ofNat es.length)) := by
        rw [← hl7, Env.get?_set_self, hw7]; rfl
      have hlenN : (UInt32.ofNat es.length).toNat = es.length := Tary.u32_toNat (by have := hr.le; omega)
      have hlenle : es.length ≤ nm := by have := hr.le; dsimp only [nm, taryGrowthCap]; omega
      have hmA_al : mA.al = m.al := by rw [← hmA]; rfl
      have hmA_ah : mA.ah = .alloc ⟨.strct c.elem, some nm⟩ m.next :: m.ah := by rw [← hmA]; rfl
      have hI0 : Tary.CopyInv (c := c) (structs := structs) m mA m.next nm es 0 := by
        refine ⟨by rw [← hmA]; rfl, by rw [← hmA]; exact allocM_fresh hfresh _ _, fun r _ h => hkA r h,
          fun i hi => ⟨?_, fun w hw => ?_⟩, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [← pathApp_nil (Tary.elemP m.next i), ← hmA, Tary.readMem_newArr hi]; rfl
        · rw [← hmA, Tary.readMem_newArr hi, hzw w hw]; rfl
      -- Copy step also preserves `al` and `ah` because `copyAt` has no `.alloc`/`.free`/`.call`
      have hcopyNoAF : stmtNoAF (fun _ => false) (blk (copyAt structs (Tary.at_ "_nb" "_i") (Tary.at_ "_ob" "_i") (.strct c.elem))) = true := by
        rw [stmtNoAF_blk]; exact copyAtF_noAF (fun _ => false) structs _ _ _ _
      obtain ⟨m', v, hc, rfl, hRep, hpw', hfr', hal', hah', hnx'⟩ := callAt_some
        (P := fun m' v => v = .bool true ∧ Tary.RepB c structs m' o (some m.next) nm es ∧
          PWrites (Tary.opW c m o) m m' ∧ m'.Fresh ∧
          m'.al = m.al ∧ m'.ah = taryGrowthAh c B nm m.next m.ah ∧ m'.next = m.next + 1)
        hlk hfr Tary.absReserveMaybe_body (by
        simp only [Tary.absMSS]
        refine ex_cons hx1 (ex_when hlt ?_)
        simp only [hgrow, decide_true, if_true, List.cons_append, List.nil_append]
        refine ex_cons hx2 (ex_cons hx3 (ex_cons hx4 (ex_cons hx5 (ex_cons hx6 (ex_cons hx7 (ex_cons hx8 ?_))))))
        refine ex_forN_inv (σ := mA.toStore loc7) (n := es.length)
          (by simp only [evalIndex, Store.getLocal, Mem.toStore, h7cnt, hlenN])
          (fun k σ => ∃ M loc', σ = M.toStore loc' ∧ (∀ y, y ≠ "_i" → loc'.get? y = loc7.get? y) ∧
            (loc'.get? "_i").isSome ∧ Tary.CopyInv (c := c) (structs := structs) m M m.next nm es k ∧
            M.al = m.al ∧ M.ah = .alloc ⟨.strct c.elem, some nm⟩ m.next :: m.ah)
          (fun i σ hi ⟨M, loc', hσ, hl', hli, hI, hMal, hMah⟩ => ?_)
          ⟨mA, loc7, rfl, fun _ _ => rfl, by rw [← hl7, Env.get?_set_ne _ (by decide), ← hl6,
            Env.get?_set_ne _ (by decide), h5 _ (by decide) (by decide)]; exact hsome1 "_i" (by simp),
            hI0, hmA_al, hmA_ah⟩
          (fun σ' ⟨Mc, loc', hσ, hl', hli, hIc, hMcal, hMcah⟩ => ?_)
        · subst hσ
          obtain ⟨ob, hB⟩ := hr.some_of_lt hi
          rw [toStore_setLocal]
          have hli' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_i" = some (.u32 (UInt32.ofNat i)) := by
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hli; rw [Env.get?_set_self, hw]; rfl
          have hnb' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
            rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
          have hob' : (loc'.set "_i" (.u32 (UInt32.ofNat i))).get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
            rw [Env.get?_set_ne _ (by decide), hl' _ (by decide), h7ob, hB]; rfl
          have hstep := Tary.copy_step (p := p) (cc := cl p d) hz hr hfresh hB hi hlenle hI hnb' hob' hli'
          obtain ⟨σ₁, o₁, hex1, rfl, M', hσ1, hI'⟩ := ThashC.Th.ex_single hstep
          have h1no := execAt_noAF (fun _ _ h => by cases h) hcopyNoAF hex1
          rw [hσ1] at hex1 h1no
          exact ⟨_, _, hex1, rfl, M', _, rfl,
            fun y hy => by rw [Env.get?_set_ne _ hy, hl' y hy], by rw [hli']; rfl, hI',
            h1no.1.trans hMal, h1no.2.1.trans hMah⟩
        · subst hσ
          rw [toStore_setLocal]
          generalize hl8 : loc'.set "_i" (.u32 (UInt32.ofNat es.length)) = loc8
          have h8 : ∀ y, y ≠ "_i" → loc8.get? y = loc7.get? y := fun y hy => by rw [← hl8, Env.get?_set_ne _ hy, hl' y hy]
          have h8old : loc8.get? "_old" = some (.u32 (UInt32.ofNat mx)) := by
            rw [h8 _ (by decide), h7 _ (by decide) (by decide), h5 _ (by decide) (by decide)]; exact h1old
          have h8par : loc8.get? "parent" = some (.ptr o) := by
            rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact hpar5
          have h8nb : loc8.get? "_nb" = some (.ptr ⟨.blk m.next, []⟩) := by
            rw [h8 _ (by decide), h7 _ (by decide) (by decide)]; exact h5nb
          have h8nm : loc8.get? "_nm" = some (.u32 (UInt32.ofNat nm)) := by
            rw [h8 _ (by decide), h7 _ (by decide) (by decide), ← hl5, Env.get?_set_ne _ (by decide), h4nm, hnmU]
          have h0lt : evalExpr (Mc.toStore loc8) (lt (u32l 0) (rv "_old")) = .ok (.bool (decide (0 < mx))) := by
            refine (ev_bin_ok (by decide) (by decide) rfl (ev_var h8old) rfl).trans ?_
            simp [UInt32.lt_iff_toNat_lt, hmxN]
          refine ex_when h0lt ?_
          -- Helper: `grow_final_then` only writes two fields (`elems`, `max`), preserving `(al, ah, next)`
          have hgf_noAF : stmtNoAF (fun _ => false)
              (blk [set (c.pf "elems") (rv "_nb"), set (c.pf "max") (rv "_nm"), ret (bl true)]) = true := rfl
          cases hB : B with
          | some ob =>
            have hmx0 : 0 < mx := hpos ob hB
            simp only [hmx0, decide_true, if_true, List.cons_append, List.nil_append]
            have hobN := Tary.arr_ne_next hr hfresh hB hmx0
            have hrd0 := ((hr.arr ob hB).1 0 hmx0).1
            have hMc0 : (readMem Mc (Tary.elemP ob 0)).isSome := by
              rw [hIc.keep _ hrd0 (by simp [Tary.elemP, hobN])]; exact hrd0
            have hblk : ∃ w, Mc.hp.get? ob = some w := by
              have := readMem_prefix (s := []) (t := [.idx 0]) (r := .blk ob) (by simpa [Tary.elemP] using hMc0)
              rw [readMem_blk_root] at this
              exact Option.isSome_iff_exists.mp this
            obtain ⟨wb, hwb⟩ := hblk
            have h8ob : loc8.get? "_ob" = some (.ptr ⟨.blk ob, []⟩) := by
              rw [h8 _ (by decide), h7ob, hB]; rfl
            refine ex_cons (x_free h8ob hwb) ?_
            change Ex p _ _ ((freeM Mc ob).toStore loc8) _
            have hgf := Tary.grow_final_then (p := p) (cc := cl p d)
              (Q := fun σ out => ∃ v, outV out = some v ∧ v = .bool true ∧
                Tary.RepB c structs σ.toMem o (some m.next) nm es ∧ PWrites (Tary.opW c m o) m σ.toMem ∧ σ.toMem.Fresh)
              hr hfresh hlenle hnmB (free_fresh hIc.fresh ob)
              (fun r hrr hr1 hr2 => by rw [readMem_free_ne (hr2 ob hB), hIc.keep r hrr hr1])
              (fun i hi => ⟨by
                have : Tary.elemP m.next i = ⟨.blk m.next, [.idx i]⟩ := rfl
                rw [this, readMem_free_ne (by simp [Ne.symm hobN])]; exact (hIc.arr i hi).1,
                fun w hw => by
                have : pathApp (Tary.elemP m.next i) w.1 = ⟨.blk m.next, [.idx i] ++ w.1⟩ := rfl
                rw [this, readMem_free_ne (by simp [Ne.symm hobN])]; exact (hIc.arr i hi).2 w hw⟩)
              (fun i hi => by
                rw [← hIc.rows i hi hi]
                simp only [Tary.leaves]
                exact List.map_congr_left (fun w _ => readMem_free_ne (by simp [pathApp, Tary.elemP, Ne.symm hobN])))
              ⟨by simp only [freeM]; have := hIc.next; omega, fun r hr' hs => by
                have hrN : r.root ≠ .blk m.next := Tpool.root_ne_next hfresh hs
                have hrO : r.root ≠ .blk ob := by
                  have := hr' _ (Or.inr (Or.inr (Or.inr ⟨ob, by rw [hr.elems, hB]; rfl, rfl⟩)))
                  intro e; simp [Path.overlaps, e] at this
                rw [readMem_free_ne hrO, hIc.keep r hs hrN]⟩
              h8par h8nb h8nm (as := [ret (bl true)])
              (fun M hM => ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hM.1, hM.2.1, hM.2.2⟩)
            obtain ⟨σf, of, hexf, v, hv, hvb, hRep', hpwF, hfrF⟩ := hgf
            have hno := execAt_noAF (fun _ _ h => by cases h) hgf_noAF hexf
            have hfal : (freeM Mc ob).al = m.al := hMcal
            have hfah : (freeM Mc ob).ah = taryGrowthAh c (some ob) nm m.next m.ah := by
              simp [freeM, taryGrowthAh, hMcah]
            have hfnx : (freeM Mc ob).next = m.next + 1 := hIc.next
            exact ⟨σf, of, hexf, v, hv, hvb, hRep', hpwF, hfrF,
              hno.1.trans hfal, hno.2.1.trans hfah, hno.2.2.trans hfnx⟩
          | none =>
            have hmx0 : ¬ (0 < mx) := by have := hr.none hB; omega
            simp only [hmx0, decide_false, Bool.false_eq_true, if_false, List.nil_append]
            have hgf := Tary.grow_final_then (p := p) (cc := cl p d)
              (Q := fun σ out => ∃ v, outV out = some v ∧ v = .bool true ∧
                Tary.RepB c structs σ.toMem o (some m.next) nm es ∧ PWrites (Tary.opW c m o) m σ.toMem ∧ σ.toMem.Fresh)
              hr hfresh hlenle hnmB hIc.fresh
              (fun r hrr hr1 _ => hIc.keep r hrr hr1) hIc.arr (fun i hi => hIc.rows i hi hi)
              ⟨by have := hIc.next; omega, fun r _ hs => hIc.keep r hs (Tpool.root_ne_next hfresh hs)⟩
              h8par h8nb h8nm (as := [ret (bl true)])
              (fun M hM => ex_ret (x_ret_some rfl) ⟨.bool true, rfl, rfl, hM.1, hM.2.1, hM.2.2⟩)
            obtain ⟨σf, of, hexf, v, hv, hvb, hRep', hpwF, hfrF⟩ := hgf
            have hno := execAt_noAF (fun _ _ h => by cases h) hgf_noAF hexf
            exact ⟨σf, of, hexf, v, hv, hvb, hRep', hpwF, hfrF,
              hno.1.trans hMcal, hno.2.1.trans (by simp [taryGrowthAh]; exact hMcah), hno.2.2.trans hIc.next⟩)
      exact ⟨m', hc, hRep, hpw', hfr', hal', hah', hnx'⟩

/-- **Exact `Tary.AbsReserveMaybe(n)` when room already suffices (`n ≤ amax`)**:
returns `true` with memory unchanged (`m' = m`). -/
theorem ary_absReserveMaybe_room_exact (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c V.structs))
    (hz : ZOk c V.structs p) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29) (hroom : n.toNat ≤ s.amax c o) (d : Nat) :
    callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m, some (.bool true)) := by
  obtain ⟨F, hAF⟩ := hA
  exact (tary_absReserveMaybe_exact hlk hz hown (hAF.ary c w hcw o ho) hAF.fresh
    (fun b hb => hAF.apos c w hcw o b ho hb) n hn d).1 hroom

/-- **Exact `Tary.AbsReserveMaybe(n)` on growth refusal**:
returns `false`, keeps `s`, `al`, `next`, pushes `.refuse req` onto `ah`. -/
theorem ary_absReserveMaybe_refuse_exact (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c V.structs))
    (hz : ZOk c V.structs p) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29)
    (hgrow : s.amax c o < n.toNat)
    (hg : m.al.grant m.ah ⟨.strct c.elem, some (taryGrowthCap (s.amax c o) n.toNat)⟩ = false) (d : Nat) :
    ∃ m', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool false)) ∧
      V.Abs m' s ∧
      m'.al = m.al ∧
      m'.ah = .refuse ⟨.strct c.elem, some (taryGrowthCap (s.amax c o) n.toNat)⟩ :: m.ah ∧
      m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  have hc := ((tary_absReserveMaybe_exact hlk hz hown (hAF.ary c w hcw o ho) hAF.fresh
    (fun b hb => hAF.apos c w hcw o b ho hb) n hn d).2 hgrow).1 hg
  exact ⟨_, hc, ⟨F, abs_nowrite hAF ⟨Nat.le_refl _, fun r _ _ => Tpool.readMem_refuse _ r⟩
    (fun x hx => hAF.fresh x hx)⟩, rfl, rfl, rfl⟩

/-- **Exact `Tary.AbsReserveMaybe(n)` on granted growth**:
returns `true`, updates `ablk := some m.next` and `amax := taryGrowthCap (s.amax c o) n.toNat`,
increments `next`, and records exact `taryGrowthAh` on `ah`. -/
theorem ary_absReserveMaybe_grant_exact (hN : V.NamesOk) (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef c V.structs))
    (hz : ZOk c V.structs p) (n : UInt32) (hn : n.toNat ≤ 2 ^ 29)
    (hgrow : s.amax c o < n.toNat)
    (hg : m.al.grant m.ah ⟨.strct c.elem, some (taryGrowthCap (s.amax c o) n.toNat)⟩ = true) (d : Nat) :
    let nm := taryGrowthCap (s.amax c o) n.toNat
    ∃ m', callAt p d m (c.fn "AbsReserveMaybe") (argsV c o.path ++ [.u32 n]) = .ok (m', some (.bool true)) ∧
      V.Abs m' (V.tupd s c o (s.ary c o) (some m.next) nm) ∧
      m'.al = m.al ∧
      m'.ah = taryGrowthAh c (s.ablk c o) nm m.next m.ah ∧
      m'.next = m.next + 1 := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hT', hpw, hf', hal', hah', hnx'⟩ :=
    ((tary_absReserveMaybe_exact hlk hz hown (hAF.ary c w hcw o ho) hAF.fresh
      (fun b hb => hAF.apos c w hcw o b ho hb) n hn d).2 hgrow).2 hg
  have hpos' : ∀ b', some m.next = some b' → 0 < taryGrowthCap (s.amax c o) n.toNat := by
    intro _ _; unfold taryGrowthCap; omega
  have hB' : some m.next = s.ablk c o ∨ ∀ b', some m.next = some b' → m.next ≤ b' :=
    Or.inr fun _ hb => by cases hb; exact Nat.le_refl _
  exact ⟨m', hc, ⟨F, ary_op hN hAF hcw ho hT' hpw hf' hB' hpos'⟩, hal', hah', hnx'⟩

/-- **Exact `Tary.RemoveLast` on `V.Abs`**: keeps `(al, ah, next)` unchanged. -/
theorem ary_removeLast_exact (hN : V.NamesOk) (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveLast") = .ok (Tary.removeLastDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveLast") (argsV c o.path) = .ok (m', none) ∧
      V.Abs m' (V.tupd s c o (s.ary c o).dropLast (s.ablk c o) (s.amax c o)) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨m', hc, hA'⟩ := ary_removeLast_callAt hN hA hcw ho hown hlk d
  have hno : stmtNoAF (fun _ => false) (Tary.removeLastDef c).body = true := rfl
  have halloc := callAt_noAF_closed (okCall := fun nm => nm == c.fn "RemoveLast")
    (fun f fd hok hlk' => by
      have heq : f = c.fn "RemoveLast" := eq_of_beq hok
      subst heq; rw [hlk] at hlk'; cases hlk'; exact hno)
    (beq_self_eq_true _) hc
  exact ⟨m', hc, hA', halloc⟩

/-- **Exact `Tary.RemoveAll` on `V.Abs`**: keeps `(al, ah, next)` unchanged. -/
theorem ary_removeAll_exact (hN : V.NamesOk) (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "RemoveAll") = .ok (Tary.removeAllDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "RemoveAll") (argsV c o.path) = .ok (m', none) ∧
      V.Abs m' (V.tupd s c o [] (s.ablk c o) (s.amax c o)) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨m', hc, hA'⟩ := ary_removeAll_callAt hN hA hcw ho hown hlk d
  have hno : stmtNoAF (fun _ => false) (Tary.removeAllDef c).body = true := rfl
  have halloc := callAt_noAF_closed (okCall := fun nm => nm == c.fn "RemoveAll")
    (fun f fd hok hlk' => by
      have heq : f = c.fn "RemoveAll" := eq_of_beq hok
      subst heq; rw [hlk] at hlk'; cases hlk'; exact hno)
    (beq_self_eq_true _) hc
  exact ⟨m', hc, hA', halloc⟩

/-- **Exact `Tary.Alloc` into reserved room (`len < amax`)**:
never allocates or frees, so `(m'.al, m'.ah, m'.next) = (m.al, m.ah, m.next)`. -/
theorem ary_alloc_room_exact (hN : V.NamesOk) (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Alloc") = .ok (Tary.allocDef c V.structs))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Tary.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Tary.absReserveDef c V.structs))
    (hz : ZOk c V.structs p)
    (hlen : (s.ary c o).length < 2 ^ 29) (hroom : (s.ary c o).length < s.amax c o) (d : Nat) :
    ∃ m', callAt p (d + 2) m (c.fn "Alloc") (argsV c o.path) =
        .ok (m', some (Tary.atV (s.ablk c o) (s.ary c o).length)) ∧
      V.Abs m' (V.tupd s c o (s.ary c o ++ [Tary.zrow c V.structs]) (s.ablk c o) (s.amax c o)) ∧
      m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hA'⟩ := ary_alloc_room_callAt hN ⟨F, hAF⟩ hcw ho hown hlk hlkR hlkA hz hlen hroom d
  -- Trace `Alloc`'s body: `Reserve(1)` takes the no-growth branch (`m1 = m`), then pure `zeroAt` + `set` + `ret`
  have hT := hAF.ary c w hcw o ho
  have h1 : (UInt32.ofNat 1).toNat = 1 := rfl
  have hres := Tary.reserve_spec hlkR hlkA hz hown hT hAF.fresh (UInt32.ofNat 1) (by omega) d
  rcases hres with ⟨_, _, _, _, hbad⟩ | ⟨m1, B1, mx1, hcR, -, -, -, -, -, hsame, -⟩
  · omega
  have h1m : m1 = m := (hsame (by omega)).1
  rw [h1m] at hcR
  have hfr := frame_fnPV (c := c) (m := m) hown (hT.glob hown) (op := "Alloc") (ps := []) (r := some c.eT)
    (ls := [u32L "_i", Tary.arrL c "_a"])
    (body := [ call (c.fn "Reserve") (c.args ++ [u32l 1])
             , set (lv "_i") (c.rpf "n")
             , set (lv "_a") (c.rpf "elems") ]
             ++ zeroAt V.structs (Tary.at_ "_a" "_i") (.strct c.elem)
             ++ [ set (c.pf "n") (add (rv "_i") (u32l 1))
                , ret (.addr (Tary.at_ "_a" "_i")) ])
    (by simp [blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf, fx, Gen.set, lv])
    (by simp [u32L, Tary.arrL, LocalDef.zeroed, ConstInit]) (vs := []) rfl
  rw [List.append_nil] at hfr
  change buildFrame m (Tary.allocDef c V.structs) (argsV c o.path) =
    .ok (frameOfV c o.path [] [] [u32L "_i", Tary.arrL c "_a"]) at hfr
  simp only [callAt, hlk, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Tary.allocDef c V.structs).body _ with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    refine ⟨m', ?_, hA', ?_⟩
    · simp only [callAt, hlk, hfr, hex, bind, Except.bind]; exact hc
    · rw [← hmf]
      have hbody : (Tary.allocDef c V.structs).body =
          .seq (call (c.fn "Reserve") (c.args ++ [u32l 1]))
            (blk ([set (lv "_i") (c.rpf "n"), set (lv "_a") (c.rpf "elems")]
              ++ zeroAt V.structs (Tary.at_ "_a" "_i") (.strct c.elem)
              ++ [set (c.pf "n") (add (rv "_i") (u32l 1)), ret (.addr (Tary.at_ "_a" "_i"))])) := by
        simp only [Tary.allocDef, FieldCtx.fnP, blk, List.cons_append, List.append_assoc, Stmt.block]
      rw [hbody, execStmt, execAt_seq'] at hex
      have hpar : (frameOfV c o.path [] [] [u32L "_i", Tary.arrL c "_a"]).get? "parent" = some (.ptr o.path) := by
        unfold OwnerAt at hown
        cases hcG : c.glob with
        | none => simp [frameOfV, hcG, Env.get?]
        | some g => simp [hcG] at hown; simp [frameOfV, hcG, hown]; rfl
      have hargsR : (c.args ++ [u32l 1]).mapM (evalExpr (m.toStore (frameOfV c o.path [] [] [u32L "_i", Tary.arrL c "_a"]))) =
          .ok (argsV c o.path ++ [.u32 (Nat.toUInt32 1)]) := by
        unfold FieldCtx.args argsV
        cases hcG : c.glob with
        | none =>
          simp only [List.cons_append, List.nil_append]
          exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons rfl rfl)
        | some _ =>
          simp only [List.nil_append]
          exact mapM_evalExpr_cons rfl rfl
      have hxR : execAt p (execStmt p (d + 1)) (call (c.fn "Reserve") (c.args ++ [u32l 1]))
          (m.toStore (frameOfV c o.path [] [] [u32L "_i", Tary.arrL c "_a"])) =
          .ok (m.toStore (frameOfV c o.path [] [] [u32L "_i", Tary.arrL c "_a"]), .normal) :=
        x_call_none hargsR hcR
      rw [hxR] at hex; simp only [bind, Except.bind] at hex
      have hnoRest : stmtNoAF (fun _ => false)
          (blk ([set (lv "_i") (c.rpf "n"), set (lv "_a") (c.rpf "elems")]
            ++ zeroAt V.structs (Tary.at_ "_a" "_i") (.strct c.elem)
            ++ [set (c.pf "n") (add (rv "_i") (u32l 1)), ret (.addr (Tary.at_ "_a" "_i"))])) = true := by
        rw [stmtNoAF_blk, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨rfl, zeroAtF_noAF (fun _ => false) V.structs _ _ _⟩, rfl⟩
      exact execAt_noAF (fun _ _ h => by cases h) hnoRest hex

/-- **Exact `Tary.Release()` on `V.Abs`**: frees the backing array block if allocated
(`s.ablk c o = some ob`), resets `ary := []`, `ablk := none`, `amax := 0`, preserves
`(al, next)`, and records `.free ob` on `ah` iff `s.ablk c o = some ob`. -/
theorem ary_release_exact (hN : V.NamesOk) (hA : V.Abs m s)
    {c : FieldCtx} {w : Own V.np} (hcw : (c, w) ∈ V.tarys) {o : Obj} (ho : V.OwnerK s w o)
    (hown : OwnerAt c o.path)
    (hlk : lookupFun p (c.fn "Release") = .ok (Tary.releaseDef c)) (d : Nat) :
    ∃ m', callAt p d m (c.fn "Release") (argsV c o.path) = .ok (m', none) ∧
      V.Abs m' (V.tupd s c o [] none 0) ∧
      m'.al = m.al ∧ m'.next = m.next ∧
      m'.ah = (s.ablk c o).elim m.ah (fun ob => .free ob :: m.ah) := by
  obtain ⟨F, hAF⟩ := hA
  obtain ⟨m', hc, hT', hpw, hf', hal', hnx', hah'⟩ :=
    Tary.release_spec hlk hown (hAF.ary c w hcw o ho) hAF.fresh
      (fun ob hob => hAF.apos c w hcw o ob ho hob) d
  have hAF' := ary_op hN hAF hcw ho hT' hpw hf'
    (Or.inr fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨m', hc, ⟨F, hAF'⟩, hal', hnx', hah'⟩

end TaryExact

end Amcc.View.ExactAlloc
