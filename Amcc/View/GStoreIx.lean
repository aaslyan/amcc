import Amcc.View.GStoreAry

/-!
# Generic Store — Index (`VIx`) and Red-Black Tree (`Rbtree`) Operations

Operations 12–22 of the schema-generic verified store (`docs/GENERIC-STORE.md`):
- **Generic `VIx` index ops** (indexed by `k : Fin V.ni`):
  - `ixInsert`: insert a live unindexed row into index `k` at owner `o`
    (works for both `noGrow = true` and capacity-checked growing indexes);
  - `ixRemove`: remove a row from index `k` at owner `o`;
  - `ixN`: pure read of `(db.ix k o).length` via `(V.ix k).cntF`;
  - `ixCap`: pure read of `db.cap k o` via `(V.ix k).roomC` / `(V.ix k).roomF`;
  - `ixFirst`: pure read of `(db.ix k o).head?` (for any `HasFirst V k`);
  - `ixNext`: pure read of `nextAfter (db.ix k o) b` at the unique owner of `b`
    (for any `HasNext V k`; uniqueness by `DbInv.ixUniq` / `AbsF.uniq`).
- **`Rbtree`-specific ordered reads** (for any `IsRbtree V k`):
  - `rbLast`, `rbPrev`, `rbFind`, `rbFirstGe`, `rbLastLt` (for any integer key
    width `u8` / `u32` / `u64`).

Every operation carries:
- Calling-convention shim (`gs_*`) + `shimC17Ok = true`;
- Computable `Bool` precondition on `View.State`;
- Deterministic `run` on `GState V` + `GWf` preservation;
- Allocator-free `spec` + unconditional `spec_holds` (from `GWf` where uniqueness
  is needed);
- Slot-based footprint `SameOutside` frame law;
- Trap-free `ExtOf`-lifted `callAt` rule preserving `GAbs`.
-/

set_option maxHeartbeats 1200000

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Shared index helpers, direct owner field access, and allocator-free lemmas -/

section IxHelpers

variable {p : Program} (V : VSch p)

/-- Direct `LVal` addressing field `f` of owner `w` inside a shim frame built by
`ownParams V w` and `ownLocals V w`. Uses `.glob V.g` for root owners so local
variable names never shadow the global. -/
def ownFieldLVal (w : Own V.np) (f : Ident) : LVal :=
  match w with
  | .root      => .fld (.glob V.g) f
  | .rows _    => .fld (.deref "own") f
  | .inl _ a _ => .fld (.idx (.fld (.deref "own") a) (.var "_oi")) f

theorem ownFieldLVal_idxOk (w : Own V.np) (f : Ident) :
    lvalIdxOk (ownFieldLVal V w f) = true := by
  cases w <;> rfl

/-- Evaluate `.rd (ownFieldLVal V w f)` to `v` whenever `rdP m o.path f = some v`. -/
theorem eval_ownFieldLVal {w : Own V.np} {oa : OwnArg} {o : Obj} {f : Ident} {v : Value}
    {m : Mem} {instV : Value} {extraE extraInit : Env}
    (ho : ownObj V w oa = some o)
    (hnoOi : extraE.get? "_oi" = none)
    (hrd : rdP m o.path f = some v) :
    evalExpr (m.toStore (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit))
      (.rd (ownFieldLVal V w f)) = .ok v := by
  cases w with
  | root =>
    cases oa <;> simp [ownObj] at ho
    subst ho
    have hrp : (m.toStore (("_inst", instV) :: ownEnv V .root .root ++ extraE ++
        ownLocEnv V .root .root ++ extraInit)).readPath (fldPath ⟨.glob V.g, []⟩ f) = some v := hrd
    have hres : resolve (m.toStore (("_inst", instV) :: ownEnv V .root .root ++ extraE ++
        ownLocEnv V .root .root ++ extraInit)) (.fld (.glob V.g) f) =
        .ok (.glb (fldPath ⟨.glob V.g, []⟩ f)) := by
      have hmem : (m.toStore (("_inst", instV) :: ownEnv V .root .root ++ extraE ++
          ownLocEnv V .root .root ++ extraInit)).readPath ⟨.glob V.g, [.fld f]⟩ = some v := hrd
      simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
      cases hglb : m.glb.get? V.g with
      | none => simp [hglb] at hmem
      | some rv =>
        simp only [hglb] at hmem
        simp only [resolve, Mem.toStore, hglb, Store.readPath, Store.rootVal, fldPath, List.nil_append,
          hmem, bind, Except.bind]
    simp only [ownFieldLVal, evalExpr, hres, readLoc, hrp, bind, Except.bind]
  | rows t =>
    cases oa with
    | row mb =>
      cases mb with
      | none => simp [ownObj] at ho
      | some b =>
        simp only [ownObj, Option.some.injEq] at ho
        subst ho
        let loc : Env := ("_inst", instV) :: ownEnv V (.rows t) (.row (some b)) ++ extraE ++
            ownLocEnv V (.rows t) (.row (some b)) ++ extraInit
        have hown : loc.get? "own" = some (.ptr (rowP b)) := by
          simp [loc, ownEnv, Env.get?, encR]
        exact ev_pq hown hrd
    | root | inl _ _ => simp [ownObj] at ho
  | inl t a n =>
    cases oa with
    | inl mb j =>
      cases mb with
      | none => simp [ownObj] at ho
      | some b =>
        simp only [ownObj] at ho
        split at ho
        · rename_i hjn
          simp only [Option.some.injEq] at ho
          subst ho
          let loc : Env := ("_inst", instV) :: ownEnv V (.inl t a n) (.inl (some b) j) ++ extraE ++
              ownLocEnv V (.inl t a n) (.inl (some b) j) ++ extraInit
          have hown : loc.get? "own" = some (.ptr (rowP b)) := by
            simp [loc, ownEnv, Env.get?, encR]
          have hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)) := by
            have hpre : Env.get? (("_inst", instV) :: ownEnv V (.inl t a n) (.inl (some b) j) ++ extraE) "_oi" = none := by
              simp only [ownEnv, List.cons_append, Env.get?]
              simpa using hnoOi
            show Env.get? ((("_inst", instV) :: ownEnv V (.inl t a n) (.inl (some b) j) ++ extraE) ++
                ownLocEnv V (.inl t a n) (.inl (some b) j) ++ extraInit) "_oi" = _
            rw [List.append_assoc, env_get?_append_right hpre]
            simp [ownLocEnv, Env.get?]
          have hrdSome : (rdP m (Obj.inl (.blk b) a j).path f).isSome = true := by rw [hrd]; rfl
          have haddr := eval_inl_addr hown hoi hjn.2 hrdSome
          simp only [evalExpr] at haddr
          cases hri : resolve (m.toStore loc) (.idx (.fld (.deref "own") a) (.var "_oi")) with
          | error e => simp [hri, bind, Except.bind] at haddr
          | ok lc =>
            simp only [hri, bind, Except.bind] at haddr
            cases lc with
            | lcl _ => cases haddr
            | glb pt =>
              simp only [Except.ok.injEq, Value.ptr.injEq] at haddr
              subst haddr
              have hrm : (m.toStore loc).readPath ⟨.blk b, [.fld a, .idx j, .fld f]⟩ = some v := hrd
              change (resolve (m.toStore loc) (.fld (.idx (.fld (.deref "own") a) (.var "_oi")) f) >>=
                  fun lc => readLoc (m.toStore loc) lc) = .ok v
              have hresF : resolve (m.toStore loc) (.fld (.idx (.fld (.deref "own") a) (.var "_oi")) f) =
                  .ok (.glb ⟨.blk b, [.fld a, .idx j, .fld f]⟩) := by
                unfold resolve
                rw [hri]
                simp [Obj.path, bind, Except.bind, hrm]
              rw [hresF]
              simp [bind, Except.bind, readLoc, hrm]
        · cases ho
    | root | row _ => simp [ownObj] at ho

/-- For any index `k` with a count field `cntF = some f`, an inline-array owner
has readable field `f` in any memory satisfying `V.Abs m db`. -/
theorem ix_inl_readable {m : Mem} {db : View.State V.np V.ni} {k : Fin V.ni}
    {f : Ident} {oa : OwnArg} {o : Obj}
    (hA : V.Abs m db) (hcnt : (V.ix k).cntF = some f)
    (ho : ownObj V (V.own k) oa = some o) (hok : V.Owner db k o) :
    ∀ t a n b j, V.own k = .inl t a n → oa = .inl (some b) j →
      ∃ g, (rdP m (Obj.inl (.blk b) a j).path g).isSome = true := by
  intro t a n b j hw hoa
  subst hoa
  rw [hw] at ho
  simp only [ownObj] at ho
  split at ho
  · simp only [Option.some.injEq] at ho
    subst ho
    obtain ⟨F, hAF⟩ := hA
    have hrd := (V.ix k).cntRead (V.key db k) m (Obj.inl (.blk b) a j).path _ f hcnt (hAF.rep k _ hok)
    exact ⟨f, by rw [hrd]; rfl⟩
  · cases ho

/-- Footprint for an index mutation at `(k, o)`: `{.ix k o}`. -/
def ixOnly_fp (k : Fin V.ni) (oa : OwnArg) (sl : Slot V) : Prop :=
  match ownObj V (V.own k) oa with
  | some o => sl = .ix k o
  | none   => False

theorem setIx_sameOutside {st : GState V} {k : Fin V.ni} {oa : OwnArg} {o : Obj}
    (ho : ownObj V (V.own k) oa = some o) (xs : List Nat) :
    SameOutside V (ixOnly_fp V k oa) st { st with db := st.db.setIx k o xs } := by
  intro sl hnot
  cases sl with
  | ix k' o' =>
    have hne : ¬ (k' = k ∧ o' = o) := by
      rintro ⟨rfl, rfl⟩
      exact hnot (by simp [ixOnly_fp, ho])
    simp [read, State.setIx, State.setIxC, hne]
  | pool _ | val _ _ | ary _ _ | alloc | oracle => rfl

/-- Closed set of `Rbtree` function names (all alloc-free and free-free). -/
def rbtreeNoAFSet (c : FieldCtx) (nm : Ident) : Bool :=
  nm == c.fn "Insert" || nm == c.fn "InsertImpl" ||
  nm == c.fn "Remove" || nm == c.fn "RemoveImpl" ||
  nm == c.fn "RotateLeft" || nm == c.fn "RotateRight" ||
  nm == c.fn "InsertFixup" || nm == c.fn "Place" ||
  nm == c.fn "Transplant" || nm == c.fn "FirstImpl" ||
  nm == c.fn "RemoveFixup" || nm == c.fn "TreeRemove" ||
  nm == c.fn "LowerBound"

private theorem rbtree_funs_noAF {t : RbtreeC.Tr}
    (hok : RbtreeC.TreeNamesOk p t)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Rbtree.insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Rbtree.removeDef t.c)) :
    ∀ f fd, rbtreeNoAFSet t.c f = true → lookupFun p f = .ok fd →
      stmtNoAF (rbtreeNoAFSet t.c) fd.body = true := by
  have h1 := RbtreeC.lk_rot (prog := p) hok true
  have h2 := RbtreeC.lk_rot (prog := p) hok false
  have h3 := RbtreeC.lk_insFix (prog := p) hok
  have h4 := RbtreeC.lk_place (prog := p) hok
  have h5 := RbtreeC.lk_transplant (prog := p) hok
  have h6 := RbtreeC.lk_min (prog := p) hok
  have h7 := RbtreeC.lk_delFix (prog := p) hok
  have h8 := RbtreeC.lk_remove (prog := p) hok
  have h9 := RbtreeC.lk_lb (prog := p) hok
  intro f fd hmem hlk
  simp only [rbtreeNoAFSet, Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · rw [hlkI] at hlk; cases hlk
    simp [Rbtree.insertDef, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, call, stmtNoAF, rbtreeNoAFSet]
  · rw [hlkII] at hlk; cases hlk
    simp [Rbtree.insertImplDef, Rbtree.fnI, blk, Stmt.block, ifte, call, callTo, Amcc.Gen.set, stmtNoAF, rbtreeNoAFSet]
  · rw [hlkR] at hlk; cases hlk
    simp [Rbtree.removeDef, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, call, stmtNoAF, rbtreeNoAFSet]
  · rw [hlkRI] at hlk; cases hlk
    simp [Rbtree.removeImplDef, Rbtree.fnI, blk, Stmt.block, ifte, call, Amcc.Gen.set, stmtNoAF, rbtreeNoAFSet]
  · simp only [RbtreeC.Tr.rot, Rbtree.rot, if_true] at h1
    rw [h1] at hlk; cases hlk
    simp [RbtreeC.Tr.rotFn, Rbtree.rotDef, Rbtree.fnI, blk, Stmt.block, ifte, when, Stmt.when, Amcc.Gen.set, Rbtree.ld, stmtNoAF]
  · simp only [RbtreeC.Tr.rot, Rbtree.rot, Bool.false_eq_true, if_false] at h2
    rw [h2] at hlk; cases hlk
    simp [RbtreeC.Tr.rotFn, Rbtree.rotDef, Rbtree.fnI, blk, Stmt.block, ifte, when, Stmt.when, Amcc.Gen.set, Rbtree.ld, stmtNoAF]
  · rw [h3] at hlk; cases hlk
    simp [RbtreeC.Tr.insFixFn, Rbtree.insFixDef, Rbtree.insFixHand, Rbtree.fnI, Rbtree.setBound,
      blk, Stmt.block, ifte, when, Stmt.when, call, Amcc.Gen.set, retv, Rbtree.ld, Rbtree.rot, stmtNoAF, rbtreeNoAFSet]
  · rw [h4] at hlk; cases hlk
    simp [RbtreeC.Tr.placeFn, Rbtree.placeDef, Rbtree.fnI, Rbtree.setBound,
      blk, Stmt.block, ifte, when, Stmt.when, Amcc.Gen.set, ret, Rbtree.ld, stmtNoAF]
  · rw [h5] at hlk; cases hlk
    simp [RbtreeC.Tr.transplantFn, Rbtree.transplantDef, Rbtree.fnI, blk, Stmt.block, ifte, when, Stmt.when, Amcc.Gen.set, Rbtree.ld, stmtNoAF]
  · rw [h6] at hlk; cases hlk
    simp [RbtreeC.Tr.minFn, Rbtree.minDef, Rbtree.fnI, Rbtree.setBound, blk, Stmt.block, when, Stmt.when, Amcc.Gen.set, ret, Rbtree.ld, stmtNoAF]
  · rw [h7] at hlk; cases hlk
    simp [RbtreeC.Tr.delFixFn, Rbtree.delFixDef, Rbtree.delFixHand, Rbtree.redOf, Rbtree.fnI, Rbtree.setBound,
      blk, Stmt.block, ifte, when, Stmt.when, call, Amcc.Gen.set, ret, Rbtree.ld, Rbtree.rot, stmtNoAF, rbtreeNoAFSet]
  · rw [h8] at hlk; cases hlk
    simp [RbtreeC.Tr.removeFn, Rbtree.treeRemoveDef, Rbtree.fnI, blk, Stmt.block, ifte, when, Stmt.when, call, callTo, Amcc.Gen.set,
      Rbtree.ld, stmtNoAF, rbtreeNoAFSet]
  · rw [h9] at hlk; cases hlk
    simp [RbtreeC.Tr.lbFn, Rbtree.lowerBoundDef, Rbtree.fnI, Rbtree.setBound, blk, Stmt.block, ifte, when, Stmt.when, Amcc.Gen.set, ret,
      Rbtree.ld, stmtNoAF]

/-- Every `Rbtree` `Insert` call preserves `(al, ah, next)`. -/
theorem rbtree_insert_noAF {t : RbtreeC.Tr}
    (hok : RbtreeC.TreeNamesOk p t)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Rbtree.insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Rbtree.removeDef t.c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (t.c.fn "Insert") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (rbtree_funs_noAF hok hlkII hlkI hlkRI hlkR)
    (by simp [rbtreeNoAFSet]) hc

/-- Every `Rbtree` `Remove` call preserves `(al, ah, next)`. -/
theorem rbtree_remove_noAF {t : RbtreeC.Tr}
    (hok : RbtreeC.TreeNamesOk p t)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Rbtree.insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Rbtree.removeDef t.c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (t.c.fn "Remove") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (rbtree_funs_noAF hok hlkII hlkI hlkRI hlkR)
    (by simp [rbtreeNoAFSet]) hc

/-- Every `Llist` `Insert` call preserves `(al, ah, next)`. -/
theorem llist_insert_noAF {c : FieldCtx}
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (c.fn "Insert") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (okCall := fun nm => nm == c.fn "Insert")
    (fun f fd hf hlk => by
      have heq : f = c.fn "Insert" := eq_of_beq hf
      subst heq; rw [hlkI] at hlk; cases hlk
      simp [Llist.insertDef, Llist.insertBody, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, ifte, Amcc.Gen.set, stmtNoAF])
    (beq_self_eq_true _) hc

/-- Every `Llist` `Remove` call preserves `(al, ah, next)`. -/
theorem llist_remove_noAF {c : FieldCtx}
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (c.fn "Remove") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (okCall := fun nm => nm == c.fn "Remove")
    (fun f fd hf hlk => by
      have heq : f = c.fn "Remove" := eq_of_beq hf
      subst heq; rw [hlkR] at hlk; cases hlk
      simp [Llist.removeDef, Llist.removeBody, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, ifte, Amcc.Gen.set, stmtNoAF])
    (beq_self_eq_true _) hc

/-! ### Capability bundles for generic `VIx` and `Rbtree` operations -/

/-- Per-index proof bundle for generic `ixInsert`, `ixRemove`, and `ixN`. -/
structure IxOps (V : VSch p) (k : Fin V.ni) where
  insOp : Ident
  insHasRet : Bool
  insOp_eq : ∀ key, ((V.ix k).S key).insOp = insOp
  insRet_eq : ∀ key, ((V.ix k).S key).insRet = if insHasRet then some (.bool true) else none
  insNoAF : ∀ m db o b m' r d,
    V.Abs m db → V.Owner db k o → b ∈ db.live (V.elem k) →
    (∀ o', b ∉ db.ix k o') → okBoundB V db k o = true →
    callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn insOp) (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', r) →
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next
  remNoAF : ∀ m db o b m' d,
    V.Abs m db → V.Owner db k o → b ∈ db.ix k o →
    callAt p (d + (V.ix k).kRem) m ((V.ixc k).fn "Remove") (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) = .ok (m', none) →
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next
  fitSound : FitSound V k
  cntField : Ident
  hcnt : (V.ix k).cntF = some cntField

/-- Source of capacity for `ixCap`: either a constant (`roomC`, e.g. `Llist`/`Rbtree`)
or a `u32` owner field (`roomF`, e.g. `Bheap`). -/
inductive IxCapSource (V : VSch p) (k : Fin V.ni) where
  | const (c : Nat) (h : (V.ix k).roomC = some c)
  | field (f : Ident) (h : (V.ix k).roomF = some f)

/-- Capability bundle for `ixFirst` (instantiated for `Rbtree` and `Llist`). -/
structure HasFirst (V : VSch p) (k : Fin V.ni) where
  dFirst : Nat
  cntField : Ident
  hcnt : (V.ix k).cntF = some cntField
  first_callAt : ∀ m db o d, V.Abs m db → V.Owner db k o →
    callAt p (d + dFirst) m ((V.ixc k).fn "First") (argsV (V.ixc k) o.path) =
      .ok (m, some (encR (db.ix k o).head?))

/-- Capability bundle for `ixNext` (instantiated for `Rbtree` and `Llist`). -/
structure HasNext (V : VSch p) (k : Fin V.ni) where
  dNext : Nat
  next_callAt : ∀ m db o b d, V.Abs m db → V.Owner db k o → b ∈ db.ix k o →
    callAt p (d + dNext) m ((V.ixc k).fn "Next") [.ptr (rowP b)] =
      .ok (m, some (encR (nextAfter (db.ix k o) b)))

/-- Capability bundle for `Rbtree`-specific ordered reads (`rbLast`, `rbPrev`,
`rbFind`, `rbFirstGe`, `rbLastLt`) plus derived `HasFirst`/`HasNext`. -/
structure IsRbtree (V : VSch p) (k : Fin V.ni) where
  t : RbtreeC.Tr
  hc : V.ixc k = t.c
  hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Xref.RRep t key m o v
  hv : t.Valid
  hok : RbtreeC.TreeNamesOk p t
  hkt : t.kt ≠ .bool
  hcnt : (V.ix k).cntF = some t.cnt
  hlkFirst   : lookupFun p (t.c.fn "First")   = .ok (Rbtree.firstDef t.c)
  hlkLast    : lookupFun p (t.c.fn "Last")    = .ok (Rbtree.lastDef t.c)
  hlkNext    : lookupFun p (t.c.fn "Next")    = .ok (Rbtree.nextDef t.c)
  hlkPrev    : lookupFun p (t.c.fn "Prev")    = .ok (Rbtree.prevDef t.c)
  hlkFind    : lookupFun p (t.c.fn "Find")    = .ok (Rbtree.findDef t.c t.key t.kt)
  hlkFirstGe : lookupFun p (t.c.fn "FirstGe") = .ok (Rbtree.firstGeDef t.c t.kt)
  hlkLastLt  : lookupFun p (t.c.fn "LastLt")  = .ok (Rbtree.lastLtDef t.c t.kt)

/-- Build `HasFirst` for any `Rbtree` index. -/
def IsRbtree.hasFirst {k : Fin V.ni} (hN : V.NamesOk) (rb : IsRbtree V k) : HasFirst V k where
  dFirst := 0
  cntField := rb.t.cnt
  hcnt := rb.hcnt
  first_callAt m db o d hA ho := by
    rw [rb.hc]
    exact rbtree_first_callAt hN ho (d + 0) rb.hc rb.hR rb.hlkFirst hA

/-- Build `HasNext` for any `Rbtree` index. -/
def IsRbtree.hasNext {k : Fin V.ni} (hN : V.NamesOk) (rb : IsRbtree V k) : HasNext V k where
  dNext := 0
  next_callAt m db o b d hA ho hb := by
    rw [rb.hc]
    exact rbtree_next_callAt hN ho (d + 0) rb.hc rb.hR rb.hlkNext hb hA

private theorem vix_eq_rbtree_props {c0 : FieldCtx} {ix0 : VIx p c0} {t : RbtreeC.Tr}
    (hc : c0 = t.c)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Rbtree.insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Rbtree.removeDef t.c))
    (hix : ix0 = hc ▸ rbtreeV t p hv hok hkz hlkII hlkI hlkRI hlkR) :
    (∀ key, (ix0.S key).insOp = "Insert") ∧
    (∀ key, (ix0.S key).insRet = none) ∧
    (∀ key, (ix0.S key).uniqKey = none) ∧
    (∀ key, (ix0.S key).getChk = false) ∧
    ix0.cntF = some t.cnt := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Build `IxOps` for any `Rbtree` index whose `V.ix k` is `rbtreeV`. -/
def ixOps_rbtree {k : Fin V.ni} {t : RbtreeC.Tr} (hc : V.ixc k = t.c)
    (hv : t.Valid) (hok : RbtreeC.TreeNamesOk p t)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkII : lookupFun p (t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Rbtree.insertDef t.c))
    (hlkRI : lookupFun p (t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef t.c))
    (hlkR : lookupFun p (t.c.fn "Remove") = .ok (Rbtree.removeDef t.c))
    (hix : V.ix k = hc ▸ rbtreeV t p hv hok hkz hlkII hlkI hlkRI hlkR) :
    IxOps V k :=
  let hpr := vix_eq_rbtree_props hc hv hok hkz hlkII hlkI hlkRI hlkR hix
  { insOp := "Insert"
    insHasRet := false
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun _ _ _ _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Insert" = t.c.fn "Insert" := congrArg (·.fn "Insert") hc
      rw [hfn] at hcall
      exact rbtree_insert_noAF hok hlkII hlkI hlkRI hlkR hcall
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = t.c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact rbtree_remove_noAF hok hlkII hlkI hlkRI hlkR hcall
    fitSound := fitSound_of_triv V (fun db => hpr.2.2.1 (V.key db k)) (fun db => hpr.2.2.2.1 (V.key db k))
    cntField := t.cnt
    hcnt := hpr.2.2.2.2 }

private theorem vix_eq_llist_props {c0 : FieldCtx} {ix0 : VIx p c0} {c : FieldCtx}
    (hc : c0 = c) (hv : Llist.Valid c)
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hix : ix0 = hc ▸ llistV c p hv hlkI hlkR) :
    (∀ key, (ix0.S key).insOp = "Insert") ∧
    (∀ key, (ix0.S key).insRet = none) ∧
    (∀ key, (ix0.S key).uniqKey = none) ∧
    (∀ key, (ix0.S key).getChk = false) ∧
    ix0.cntF = some (c.pfN "n") := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Build `IxOps` for any `Llist` index whose `V.ix k` is `llistV`. -/
def ixOps_llist {k : Fin V.ni} {c : FieldCtx} (hc : V.ixc k = c)
    (hv : Llist.Valid c)
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hix : V.ix k = hc ▸ llistV c p hv hlkI hlkR) :
    IxOps V k :=
  let hpr := vix_eq_llist_props hc hv hlkI hlkR hix
  { insOp := "Insert"
    insHasRet := false
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun _ _ _ _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Insert" = c.fn "Insert" := congrArg (·.fn "Insert") hc
      rw [hfn] at hcall
      exact llist_insert_noAF hlkI hcall
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact llist_remove_noAF hlkR hcall
    fitSound := fitSound_of_triv V (fun db => hpr.2.2.1 (V.key db k)) (fun db => hpr.2.2.2.1 (V.key db k))
    cntField := c.pfN "n"
    hcnt := hpr.2.2.2.2 }

/-- Build `HasFirst` for any `Llist` index. -/
def hasFirst_llist {k : Fin V.ni} (hN : V.NamesOk)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    (hcnt : (V.ix k).cntF = some ((V.ixc k).pfN "n"))
    (hlk : lookupFun p ((V.ixc k).fn "First") = .ok (Llist.firstDef (V.ixc k))) :
    HasFirst V k where
  dFirst := 0
  cntField := (V.ixc k).pfN "n"
  hcnt := hcnt
  first_callAt _ _ _ d hA ho := llist_first_callAt hN ho (d + 0) hR hlk hA

/-- Build `HasNext` for any `Llist` index. -/
def hasNext_llist {k : Fin V.ni} (hN : V.NamesOk)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v)
    (hlk : lookupFun p ((V.ixc k).fn "Next") = .ok (Llist.nextDef (V.ixc k))) :
    HasNext V k where
  dNext := 0
  next_callAt _ _ _ _ d hA ho hb := llist_next_callAt hN ho (d + 0) hR hlk hb hA

end IxHelpers

/-! ## 2. Operation 12: `ixInsert` -/

section IxInsert

variable {p : Program} (V : VSch p)

def ixInsertShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "Insert"}"

def ixInsertShim (instTy : Ty) (k : Fin V.ni) (insOp : Ident) (insHasRet : Bool) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := ixInsertShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("row", .ptr (.strct c.elem))]
    ret    := none
    locals := ownLocals V w ++
      if insHasRet then [{ name := "_ok", ty := .scalar .bool, init := .lit (.bool false) }] else []
    body   :=
      if insHasRet then
        .call (some "_ok") (c.fn insOp) (ownCallExprs V w ++ [rv "row"])
      else
        .call none (c.fn insOp) (ownCallExprs V w ++ [rv "row"]) }

theorem ixInsertShim_c17Ok (instTy : Ty) (k : Fin V.ni) (insOp : Ident) (insHasRet : Bool) :
    shimC17Ok (ixInsertShim V instTy k insOp insHasRet) = true := by
  cases insHasRet <;>
    (simp only [shimC17Ok, ixInsertShim, Bool.false_eq_true, if_false, if_true,
      funHasSpan, List.any_cons, List.any_append,
      ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
      stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]; rfl)

/-- Computable precondition for `ixInsert k`: valid live owner, non-null live row
outside index `k`, within length/room bound (`okBoundB`), and satisfying `fitB`. -/
def ixInsert_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) (mb : Option Nat) : Bool :=
  match ownObj V (V.own k) oa, mb with
  | some o, some b =>
    isOwnerB V db (V.own k) o &&
    (db.live (V.elem k)).contains b &&
    notInIxB V db k b &&
    okBoundB V db k o &&
    fitB V db k o b
  | _, _ => false

/-- Deterministic state transition for `ixInsert k` on `GState V`. -/
def ixInsert_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (mb : Option Nat) : GState V :=
  match ownObj V (V.own k) oa, mb with
  | some o, some b =>
    { st with db := st.db.setIx k o ((V.ix k).insN (V.key st.db k) (st.db.ix k o) b) }
  | _, _ => st

/-- Allocator-free relational specification of `ixInsert k`. -/
def ixInsert_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (mb : Option Nat) : Prop :=
  ∃ o b, ownObj V (V.own k) oa = some o ∧ mb = some b ∧
    db' = db.setIx k o ((V.ix k).insN (V.key db k) (db.ix k o) b)

theorem ixInsert_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg} {mb : Option Nat}
    (hpre : ixInsert_pre V k st.db oa mb = true) :
    ixInsert_spec V k st.db (ixInsert_run V k st oa mb).db oa mb := by
  unfold ixInsert_pre at hpre
  unfold ixInsert_run ixInsert_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mb with
    | none => simp [ho] at hpre
    | some b => exact ⟨o, b, rfl, rfl, rfl⟩

/-- `GWf` preservation for `ixInsert_run`. -/
theorem ixInsert_run_gWf (k : Fin V.ni) {st : GState V} {oa : OwnArg} {mb : Option Nat}
    (hwf : GWf V st) (hpre : ixInsert_pre V k st.db oa mb = true) :
    GWf V (ixInsert_run V k st oa mb) := by
  unfold ixInsert_pre at hpre
  unfold ixInsert_run
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mb with
    | none => simp [ho] at hpre
    | some b =>
      simp only [ho, Bool.and_eq_true, isOwnerB_iff, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨⟨⟨⟨hok, hlive⟩, hnotB⟩, _⟩, _⟩ := hpre
      have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
      have hout : ∀ o', b ∉ st.db.ix k o' := notInIxB_of_dbInv V hwf.dbInv hnotB
      exact ⟨dbInv_setIx_insert V hwf.dbInv hown hlive hout, hwf.ltNext⟩

theorem ixInsert_frame (k : Fin V.ni) (st : GState V) (oa : OwnArg) (mb : Option Nat) :
    SameOutside V (ixOnly_fp V k oa) st (ixInsert_run V k st oa mb) := by
  unfold ixInsert_run
  cases ho : ownObj V (V.own k) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    cases mb with
    | none => exact SameOutside.refl _ _
    | some b => exact setIx_sameOutside V ho _

/-- **`Iface`-shaped theorem for `ixInsert k`**:
never traps, exact post-state, preserves `(al, ah, next)` and `GAbs`, lifted along `ExtOf p q`. -/
theorem ixInsert_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (ops : IxOps V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixInsertShimName V k) = .ok (ixInsertShim V instTy k ops.insOp ops.insHasRet))
    (hpre : ixInsert_pre V k st.db oa mb = true) (d : Nat) :
    ∃ m', callAt q (d + (V.ix k).kIns + 1) m (ixInsertShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [encR mb]) = .ok (m', none) ∧
      GAbs V m' (ixInsert_run V k st oa mb) := by
  unfold ixInsert_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mb with
    | none => simp [ho] at hpre
    | some b =>
      simp only [ho, Bool.and_eq_true, isOwnerB_iff, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨⟨⟨⟨hok, hlive⟩, hnotB⟩, hboundB⟩, hfitB⟩ := hpre
      obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
      have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
      have hout : ∀ o', b ∉ st.db.ix k o' := notInIxB_sound V hAbs hnotB
      have ⟨_, hokB, hcapOf⟩ := okBoundB_sound V hboundB
      have hfit := ops.fitSound hAbs hown hlive hout hfitB
      have hinner : ∃ m', callAt p (d + (V.ix k).kIns) m ((V.ixc k).fn ops.insOp)
          (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) =
          .ok (m', if ops.insHasRet then some (.bool true) else none) ∧
          V.Abs m' (st.db.setIx k o ((V.ix k).insN (V.key st.db k) (st.db.ix k o) b)) := by
        cases hng : (V.ix k).noGrow with
        | true =>
          obtain ⟨m', hc, hA'⟩ := ix_insert_const_exact_callAt hN hAbs hown hlive hout hfit hng hokB d
          rw [show (V.spec st.db k).insOp = ops.insOp from ops.insOp_eq _,
              show (V.spec st.db k).insRet = (if ops.insHasRet then some (.bool true) else none) from ops.insRet_eq _] at hc
          exact ⟨m', hc, hA'⟩
        | false =>
          obtain ⟨m', hc, hA'⟩ := ix_insert_cap_exact_callAt hN hAbs hown hlive hout hfit hokB (hcapOf hng) d
          rw [show (V.spec st.db k).insOp = ops.insOp from ops.insOp_eq _,
              show (V.spec st.db k).insRet = (if ops.insHasRet then some (.bool true) else none) from ops.insRet_eq _] at hc
          exact ⟨m', hc, hA'⟩
      obtain ⟨m', hcP, hAbs'⟩ := hinner
      obtain ⟨hal', hah', hnx'⟩ := ops.insNoAF m st.db o b m' _ d hAbs hown hlive hout hboundB hcP
      have hcQ := callAt_extOf hE hcP
      have hGA' : GAbs V m' (ixInsert_run V k st oa (some b)) := by
        simp only [ixInsert_run, ho]
        exact ⟨hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx, aryEmpty_setIx V hae k o _⟩
      let extraE : Env := [("row", .ptr (rowP b))]
      let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE ++ ownLocEnv V (V.own k) oa
      have hrowNone : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "row" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have hrowPre : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "row" =
          some (.ptr (rowP b)) := by
        rw [env_get?_append_right hrowNone]; simp [extraE, Env.get?]
      cases hhr : ops.insHasRet with
      | false =>
        simp only [hhr, Bool.false_eq_true, if_false] at hlkS hcQ
        have hfr : buildFrame m (ixInsertShim V instTy k ops.insOp false)
            (instV :: ownArgVals V (V.own k) oa ++ [encR (some b)]) = .ok (baseLoc ++ []) := by
          have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
            (nm := ixInsertShimName V k) (ret := none)
            (body := (ixInsertShim V instTy k ops.insOp false).body)
            (extraP := [("row", .ptr (.strct (V.ixc k).elem))])
            (extraV := [.ptr (rowP b)]) (extraE := extraE) (by rfl)
            (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
          simpa [ixInsertShim, baseLoc] using h
        have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE) (extraInit := [])
          hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt ho hown)
        have hrowGet : baseLoc.get? "row" = some (.ptr (rowP b)) :=
          env_get?_append_left hrowPre
        have hargs : (ownCallExprs V (V.own k) ++ [rv "row"]).mapM
            (evalExpr (m.toStore (baseLoc ++ []))) =
            .ok (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) := by
          rw [List.mapM_append, hownArgs, List.append_nil]
          have hv := ev_var (m := m) hrowGet
          simp [rv, hv, bind, Except.bind, pure, Except.pure]
        refine ⟨m', ?_, hGA'⟩
        simp only [callAt, hlkS, hfr, bind, Except.bind]
        have hbody : (ixInsertShim V instTy k ops.insOp false).body =
            .call none ((V.ixc k).fn ops.insOp) (ownCallExprs V (V.own k) ++ [rv "row"]) := rfl
        rw [hbody, execStmt, x_call_none hargs hcQ]
        rfl
      | true =>
        simp only [hhr, if_true] at hlkS hcQ
        have hfr : buildFrame m (ixInsertShim V instTy k ops.insOp true)
            (instV :: ownArgVals V (V.own k) oa ++ [encR (some b)]) =
            .ok (baseLoc ++ [("_ok", .bool false)]) :=
          buildFrame_own_shim V ho instV
            (extraP := [("row", .ptr (.strct (V.ixc k).elem))])
            (extraV := [.ptr (rowP b)]) (extraE := extraE) (by rfl)
            (extraL := [{ name := "_ok", ty := .scalar .bool, init := .lit (.bool false) }])
            (extraInit := [("_ok", .bool false)])
            (by simp [evalExpr, bind, Except.bind, pure, Except.pure])
        have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE)
          (extraInit := [("_ok", .bool false)])
          hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt ho hown)
        have hrowGet : Env.get? (baseLoc ++ [("_ok", Value.bool false)]) "row" = some (.ptr (rowP b)) :=
          env_get?_append_left (env_get?_append_left hrowPre)
        have hargs : (ownCallExprs V (V.own k) ++ [rv "row"]).mapM
            (evalExpr (m.toStore (baseLoc ++ [("_ok", .bool false)]))) =
            .ok (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) := by
          rw [List.mapM_append, hownArgs]
          have hv := ev_var (m := m) hrowGet
          simp [rv, hv, bind, Except.bind, pure, Except.pure]
        have hokNone : baseLoc.get? "_ok" = none := by
          have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "_ok" = none := by
            simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
          have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "_ok" = none := by
            rw [env_get?_append_right h1]; simp [extraE, Env.get?]
          rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
        have hokGet : Env.get? (baseLoc ++ [("_ok", Value.bool false)]) "_ok" = some (.bool false) := by
          rw [env_get?_append_right hokNone]; simp [Env.get?]
        refine ⟨m', ?_, hGA'⟩
        simp only [callAt, hlkS, hfr, bind, Except.bind]
        have hbody : (ixInsertShim V instTy k ops.insOp true).body =
            .call (some "_ok") ((V.ixc k).fn ops.insOp) (ownCallExprs V (V.own k) ++ [rv "row"]) := rfl
        rw [hbody, execStmt, x_call_some hokGet hargs hcQ]
        rfl

end IxInsert

/-! ## 3. Operation 13: `ixRemove` -/

section IxRemove

variable {p : Program} (V : VSch p)

def ixRemoveShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "Remove"}"

def ixRemoveShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := ixRemoveShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("row", .ptr (.strct c.elem))]
    ret    := none
    locals := ownLocals V w
    body   := .call none (c.fn "Remove") (ownCallExprs V w ++ [rv "row"]) }

theorem ixRemoveShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (ixRemoveShim V instTy k) = true := by
  simp only [shimC17Ok, ixRemoveShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

/-- Computable precondition for `ixRemove k`: live owner and non-null row currently in `db.ix k o`. -/
def ixRemove_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) (mb : Option Nat) : Bool :=
  match ownObj V (V.own k) oa, mb with
  | some o, some b => isOwnerB V db (V.own k) o && (db.ix k o).contains b
  | _, _ => false

def ixRemove_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (mb : Option Nat) : GState V :=
  match ownObj V (V.own k) oa, mb with
  | some o, some b => { st with db := st.db.setIx k o ((st.db.ix k o).erase b) }
  | _, _ => st

def ixRemove_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) (mb : Option Nat) : Prop :=
  ∃ o b, ownObj V (V.own k) oa = some o ∧ mb = some b ∧
    db' = db.setIx k o ((db.ix k o).erase b)

theorem ixRemove_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg} {mb : Option Nat}
    (hpre : ixRemove_pre V k st.db oa mb = true) :
    ixRemove_spec V k st.db (ixRemove_run V k st oa mb).db oa mb := by
  unfold ixRemove_pre at hpre; unfold ixRemove_run ixRemove_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mb with
    | none => simp [ho] at hpre
    | some b => exact ⟨o, b, rfl, rfl, rfl⟩

theorem ixRemove_run_gWf (k : Fin V.ni) {st : GState V} {oa : OwnArg} {mb : Option Nat}
    (hwf : GWf V st) :
    GWf V (ixRemove_run V k st oa mb) := by
  unfold ixRemove_run
  cases ownObj V (V.own k) oa with
  | none => exact hwf
  | some o =>
    cases mb with
    | none => exact hwf
    | some b => exact ⟨dbInv_setIx_remove V hwf.dbInv k o b, hwf.ltNext⟩

theorem ixRemove_frame (k : Fin V.ni) (st : GState V) (oa : OwnArg) (mb : Option Nat) :
    SameOutside V (ixOnly_fp V k oa) st (ixRemove_run V k st oa mb) := by
  unfold ixRemove_run
  cases ho : ownObj V (V.own k) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    cases mb with
    | none => exact SameOutside.refl _ _
    | some b => exact setIx_sameOutside V ho _

theorem ixRemove_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (ops : IxOps V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixRemoveShimName V k) = .ok (ixRemoveShim V instTy k))
    (hpre : ixRemove_pre V k st.db oa mb = true) (d : Nat) :
    ∃ m', callAt q (d + (V.ix k).kRem + 1) m (ixRemoveShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [encR mb]) = .ok (m', none) ∧
      GAbs V m' (ixRemove_run V k st oa mb) := by
  unfold ixRemove_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    cases mb with
    | none => simp [ho] at hpre
    | some b =>
      simp only [ho, Bool.and_eq_true, isOwnerB_iff, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨hok, hmem⟩ := hpre
      obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
      have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
      obtain ⟨m', hcP, hAbs'⟩ := ix_remove_callAt hN hAbs hown hmem d
      obtain ⟨hal', hah', hnx'⟩ := ops.remNoAF m st.db o b m' d hAbs hown hmem hcP
      have hcQ := callAt_extOf hE hcP
      let extraE : Env := [("row", .ptr (rowP b))]
      let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE ++ ownLocEnv V (V.own k) oa
      have hfr : buildFrame m (ixRemoveShim V instTy k)
          (instV :: ownArgVals V (V.own k) oa ++ [encR (some b)]) = .ok (baseLoc ++ []) := by
        have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
          (nm := ixRemoveShimName V k) (ret := none) (body := (ixRemoveShim V instTy k).body)
          (extraP := [("row", .ptr (.strct (V.ixc k).elem))])
          (extraV := [.ptr (rowP b)]) (extraE := extraE) (by rfl)
          (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
        simpa [ixRemoveShim, baseLoc, encR] using h
      have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE) (extraInit := [])
        hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt ho hown)
      have hrowNone : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "row" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have hrowPre : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "row" =
          some (.ptr (rowP b)) := by
        rw [env_get?_append_right hrowNone]; simp [extraE, Env.get?]
      have hrowGet : baseLoc.get? "row" = some (.ptr (rowP b)) :=
        env_get?_append_left hrowPre
      have hargs : (ownCallExprs V (V.own k) ++ [rv "row"]).mapM
          (evalExpr (m.toStore (baseLoc ++ []))) =
          .ok (argsV (V.ixc k) o.path ++ [.ptr (rowP b)]) := by
        rw [List.mapM_append, hownArgs, List.append_nil]
        have hv := ev_var (m := m) hrowGet
        simp [rv, hv, bind, Except.bind, pure, Except.pure]
      simp only [ixRemove_run, ho]
      refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx, aryEmpty_setIx V hae k o _⟩
      simp only [callAt, hlkS, hfr, bind, Except.bind]
      have hbody : (ixRemoveShim V instTy k).body =
          .call none ((V.ixc k).fn "Remove") (ownCallExprs V (V.own k) ++ [rv "row"]) := rfl
      rw [hbody, execStmt, x_call_none hargs hcQ]
      rfl

end IxRemove

/-! ## 4. Operations 14 & 15: `ixN` and `ixCap` -/

section IxNCap

variable {p : Program} (V : VSch p)

def ixNShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "N"}"

def ixNShim (instTy : Ty) (k : Fin V.ni) (cntF : Ident) : FunDef :=
  let w := V.own k
  { name   := ixNShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.scalar .u64)
    locals := ownLocals V w
    body   := .ret (some (.cast .u64 (.rd (ownFieldLVal V w cntF)))) }

theorem ixNShim_c17Ok (instTy : Ty) (k : Fin V.ni) (cntF : Ident) :
    shimC17Ok (ixNShim V instTy k cntF) = true := by
  simp only [shimC17Ok, ixNShim, funHasSpan, List.any_cons, ownParams_noSpan, ownLocals_noSpan,
    ownLocals_idxOk, stmtLoopOk, stmtIdxOk, exprIdxOk, ownFieldLVal_idxOk]
  rfl

/-- Computable precondition for `ixN k`: live owner and `len < 2^32` (for exact `u32 → u64` widening). -/
def ixN_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && decide ((db.ix k o).length < 2 ^ 32)
  | none   => false

def ixN_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) : Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).length
  | none   => 0

def ixN_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) (res : Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧ res = (db.ix k o).length

def ixN_fp : Slot V → Prop := fun _ => False

theorem ixN_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg}
    (hpre : ixN_pre V k st.db oa = true) :
    ixN_spec V k st.db st.db oa (ixN_run V k st oa) := by
  unfold ixN_pre at hpre; unfold ixN_run ixN_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem ixN_frame (st : GState V) : SameOutside V (ixN_fp V) st st := SameOutside.refl _ _

/-- **`Iface`-shaped theorem for `ixN k`**: direct owner-field read, depth `d`, pure. -/
theorem ixN_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {cntF : Ident} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hA : GAbs V m st)
    (hcnt : (V.ix k).cntF = some cntF)
    (hlkS : lookupFun q (ixNShimName V k) = .ok (ixNShim V instTy k cntF))
    (hpre : ixN_pre V k st.db oa = true) (d : Nat) :
    callAt q d m (ixNShimName V k) (instV :: ownArgVals V (V.own k) oa) =
      .ok (m, some (.u64 (UInt64.ofNat (ixN_run V k st oa)))) := by
  unfold ixN_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨hok, hlen32⟩ := hpre
    obtain ⟨⟨F, hAF⟩, -, -, -, -⟩ := hA
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    have hrd := (V.ix k).cntRead (V.key st.db k) m o.path _ cntF hcnt (hAF.rep k o hown)
    rw [List.length_map] at hrd
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ [] ++ ownLocEnv V (V.own k) oa
    have hfr : buildFrame m (ixNShim V instTy k cntF) (instV :: ownArgVals V (V.own k) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := ixNShimName V k) (ret := some (.scalar .u64)) (body := (ixNShim V instTy k cntF).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [ixNShim, baseLoc] using h
    have hevRd := eval_ownFieldLVal V (instV := instV) (extraE := []) (extraInit := []) ho rfl hrd
    have hev : evalExpr (m.toStore baseLoc) (.cast .u64 (.rd (ownFieldLVal V (V.own k) cntF))) =
        .ok (.u64 (UInt64.ofNat (st.db.ix k o).length)) := by
      rw [List.append_nil] at hevRd
      change (evalExpr _ (.rd (ownFieldLVal V (V.own k) cntF)) >>= evalCast .u64) = _
      rw [hevRd]
      simp only [bind, Except.bind, evalCast]
      rw [u32_toUInt64_ofNat, u32_toNat_ofNat_lt hlen32]
    simp only [ixN_run, ho, callAt, hlkS, hfr, List.append_nil, bind, Except.bind]
    have hbody : (ixNShim V instTy k cntF).body =
        .ret (some (.cast .u64 (.rd (ownFieldLVal V (V.own k) cntF)))) := rfl
    rw [hbody]
    cases d <;> simp [execStmt, execAt, hev, bind, Except.bind]

/-- `ixCap` shim name. -/
def ixCapShimName (k : Fin V.ni) : Ident :=
  s!"gs_{(V.ixc k).fn "Cap"}"

def ixCapShim (instTy : Ty) (k : Fin V.ni) (src : IxCapSource V k) : FunDef :=
  let w := V.own k
  { name   := ixCapShimName V k
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.scalar .u64)
    locals := ownLocals V w
    body   := match src with
      | .const c _ => .ret (some (.lit (.u64 (UInt64.ofNat c))))
      | .field f _ => .ret (some (.cast .u64 (.rd (ownFieldLVal V w f)))) }

theorem ixCapShim_c17Ok (instTy : Ty) (k : Fin V.ni) (src : IxCapSource V k) :
    shimC17Ok (ixCapShim V instTy k src) = true := by
  cases src with
  | const c _ =>
    simp only [shimC17Ok, ixCapShim, funHasSpan, List.any_cons, ownParams_noSpan, ownLocals_noSpan,
      ownLocals_idxOk, stmtLoopOk, stmtIdxOk]
    rfl
  | field f _ =>
    simp only [shimC17Ok, ixCapShim, funHasSpan, List.any_cons, ownParams_noSpan, ownLocals_noSpan,
      ownLocals_idxOk, stmtLoopOk, stmtIdxOk, exprIdxOk, ownFieldLVal_idxOk]
    rfl

/-- Computable precondition for `ixCap k`: live owner and `cap < 2^32`. -/
def ixCap_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && decide (db.cap k o < 2 ^ 32)
  | none   => false

def ixCap_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) : Nat :=
  match ownObj V (V.own k) oa with
  | some o => st.db.cap k o
  | none   => 0

def ixCap_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) (res : Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧ res = db.cap k o

def ixCap_fp : Slot V → Prop := fun _ => False

theorem ixCap_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg}
    (hpre : ixCap_pre V k st.db oa = true) :
    ixCap_spec V k st.db st.db oa (ixCap_run V k st oa) := by
  unfold ixCap_pre at hpre; unfold ixCap_run ixCap_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem ixCap_frame (st : GState V) : SameOutside V (ixCap_fp V) st st := SameOutside.refl _ _

/-- **`Iface`-shaped theorem for `ixCap k`**: constant or direct owner-field read, depth `d`, pure. -/
theorem ixCap_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (src : IxCapSource V k) {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hA : GAbs V m st)
    (hlkS : lookupFun q (ixCapShimName V k) = .ok (ixCapShim V instTy k src))
    (hpre : ixCap_pre V k st.db oa = true) (d : Nat) :
    callAt q d m (ixCapShimName V k) (instV :: ownArgVals V (V.own k) oa) =
      .ok (m, some (.u64 (UInt64.ofNat (ixCap_run V k st oa)))) := by
  unfold ixCap_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨hok, hcap32⟩ := hpre
    obtain ⟨⟨F, hAF⟩, -, -, -, -⟩ := hA
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    have hroom := hAF.room k o hown
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ [] ++ ownLocEnv V (V.own k) oa
    have hfr : buildFrame m (ixCapShim V instTy k src) (instV :: ownArgVals V (V.own k) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := ixCapShimName V k) (ret := some (.scalar .u64)) (body := (ixCapShim V instTy k src).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [ixCapShim, baseLoc] using h
    cases src with
    | const c hrc =>
      have hcapEq : st.db.cap k o = c := hroom.symm.trans ((V.ix k).room_const c hrc m o.path)
      simp only [ixCap_run, ho, hcapEq, callAt, hlkS, hfr, bind, Except.bind]
      have hbody : (ixCapShim V instTy k (.const c hrc)).body =
          .ret (some (.lit (.u64 (UInt64.ofNat c)))) := rfl
      rw [hbody]
      cases d <;> simp [execStmt, execAt, evalExpr, bind, Except.bind]
    | field f hrf =>
      have hrd := (V.ix k).roomRead (V.key st.db k) m o.path _ f hrf (hAF.rep k o hown)
      rw [hroom] at hrd
      have hevRd := eval_ownFieldLVal V (instV := instV) (extraE := []) (extraInit := []) ho rfl hrd
      rw [List.append_nil] at hevRd
      have hev : evalExpr (m.toStore baseLoc) (.cast .u64 (.rd (ownFieldLVal V (V.own k) f))) =
          .ok (.u64 (UInt64.ofNat (st.db.cap k o))) := by
        change (evalExpr _ (.rd (ownFieldLVal V (V.own k) f)) >>= evalCast .u64) = _
        rw [hevRd]
        simp only [bind, Except.bind, evalCast]
        rw [u32_toUInt64_ofNat, u32_toNat_ofNat_lt hcap32]
      simp only [ixCap_run, ho, callAt, hlkS, hfr, List.append_nil, bind, Except.bind]
      have hbody : (ixCapShim V instTy k (.field f hrf)).body =
          .ret (some (.cast .u64 (.rd (ownFieldLVal V (V.own k) f)))) := rfl
      rw [hbody]
      cases d <;> simp [execStmt, execAt, hev, bind, Except.bind]

end IxNCap

/-! ## 5. Operations 16 & 17: `ixFirst` and `ixNext` -/

section IxFirstNext

variable {p : Program} (V : VSch p)

/-- Shared 2-line shim calling an owner-taking read `<Ix>_<op>` returning an element pointer. -/
def ixOwnReadShim (instTy : Ty) (k : Fin V.ni) (shimNm op : Ident) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := shimNm
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.ptr (.strct c.elem))
    locals := ownLocals V w ++ [ptrL "_r" c.elem]
    body   := Stmt.block [
      .call (some "_r") (c.fn op) (ownCallExprs V w),
      .ret (some (rv "_r"))
    ] }

theorem ixOwnReadShim_c17Ok (instTy : Ty) (k : Fin V.ni) (shimNm op : Ident) :
    shimC17Ok (ixOwnReadShim V instTy k shimNm op) = true := by
  simp only [shimC17Ok, ixOwnReadShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    ptrL, nul, Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

/-- Helper: execute `ixOwnReadShim` given a pure read `callAt` rule on `c.fn op`. -/
private theorem ixOwnReadShim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {shimNm op cntF : Ident} {m : Mem} {st : GState V}
    {oa : OwnArg} {o : Obj} {instV : Value} {res : Option Nat} {d : Nat}
    (hE : ExtOf p q) (hA : V.Abs m st.db) (hcnt : (V.ix k).cntF = some cntF)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (ho : ownObj V (V.own k) oa = some o) (hown : V.Owner st.db k o)
    (hlkS : lookupFun q shimNm = .ok (ixOwnReadShim V instTy k shimNm op))
    (hcP : callAt p d m ((V.ixc k).fn op) (argsV (V.ixc k) o.path) = .ok (m, some (encR res))) :
    callAt q (d + 1) m shimNm (instV :: ownArgVals V (V.own k) oa) = .ok (m, some (encR res)) := by
  have hcQ := callAt_extOf hE hcP
  let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ [] ++ ownLocEnv V (V.own k) oa
  have hfr : buildFrame m (ixOwnReadShim V instTy k shimNm op) (instV :: ownArgVals V (V.own k) oa) =
      .ok (baseLoc ++ [("_r", .null)]) := by
    have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
      (nm := shimNm) (ret := some (.ptr (.strct (V.ixc k).elem)))
      (body := (ixOwnReadShim V instTy k shimNm op).body)
      (extraP := []) (extraV := []) (extraE := []) rfl
      (extraL := [ptrL "_r" (V.ixc k).elem]) (extraInit := [("_r", .null)])
      (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
    simpa [ixOwnReadShim, baseLoc] using h
  have hrNone : baseLoc.get? "_r" = none := by
    have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "_r" = none := by
      simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
    have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ []) "_r" = none := by simpa using h1
    rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
  have hrGet : Env.get? (baseLoc ++ [("_r", Value.null)]) "_r" = some .null := by
    rw [env_get?_append_right hrNone]; simp [Env.get?]
  have hargs := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [("_r", .null)])
    hgl ho rfl (ix_inl_readable V hA hcnt ho hown)
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (ixOwnReadShim V instTy k shimNm op).body =
      .seq (.call (some "_r") ((V.ixc k).fn op) (ownCallExprs V (V.own k))) (.ret (some (rv "_r"))) := rfl
  rw [hbody, execStmt, execAt_seq', x_call_some hrGet hargs hcQ, ownEnv_set_last hrNone]
  have hrGet' : Env.get? (baseLoc ++ [("_r", encR res)]) "_r" = some (encR res) := by
    rw [env_get?_append_right hrNone]; simp [Env.get?]
  simp only [bind, Except.bind, execAt, rv, ev_var hrGet']
  rfl

/-- Shared 2-line shim calling a row-taking read `<Ix>_<op>(row)` returning an element pointer. -/
def ixRowReadShim (instTy : Ty) (k : Fin V.ni) (shimNm op : Ident) : FunDef :=
  let c := V.ixc k
  { name   := shimNm
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct c.elem))]
    ret    := some (.ptr (.strct c.elem))
    locals := [ptrL "_r" c.elem]
    body   := Stmt.block [
      .call (some "_r") (c.fn op) [rv "row"],
      .ret (some (rv "_r"))
    ] }

theorem ixRowReadShim_c17Ok (instTy : Ty) (k : Fin V.ni) (shimNm op : Ident) :
    shimC17Ok (ixRowReadShim V instTy k shimNm op) = true := rfl

private theorem ixRowReadShim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {shimNm op : Ident} {m : Mem} {b : Nat} {instV : Value} {res : Option Nat} {d : Nat}
    (hE : ExtOf p q)
    (hlkS : lookupFun q shimNm = .ok (ixRowReadShim V instTy k shimNm op))
    (hcP : callAt p d m ((V.ixc k).fn op) [.ptr (rowP b)] = .ok (m, some (encR res))) :
    callAt q (d + 1) m shimNm [instV, encR (some b)] = .ok (m, some (encR res)) := by
  have hcQ := callAt_extOf hE hcP
  have hfr : buildFrame m (ixRowReadShim V instTy k shimNm op) [instV, encR (some b)] =
      .ok [("_inst", instV), ("row", .ptr (rowP b)), ("_r", .null)] := by
    simp [buildFrame, bindParams, ixRowReadShim, ptrL, nul, encR, evalExpr,
      bind, Except.bind, pure, Except.pure]
  have hargs : [rv "row"].mapM
      (evalExpr (m.toStore [("_inst", instV), ("row", .ptr (rowP b)), ("_r", .null)])) =
      .ok [.ptr (rowP b)] := by
    simp [rv, evalExpr, resolve, Store.getLocal, Mem.toStore, Env.get?, readLoc,
      bind, Except.bind, pure, Except.pure]
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (ixRowReadShim V instTy k shimNm op).body =
      .seq (.call (some "_r") ((V.ixc k).fn op) [rv "row"]) (.ret (some (rv "_r"))) := rfl
  rw [hbody, execStmt, execAt_seq']
  have hstep := x_call_some (p := q) (d := d) (m := m)
    (loc := [("_inst", instV), ("row", .ptr (rowP b)), ("_r", .null)])
    (x := "_r") (f := (V.ixc k).fn op) (args := [rv "row"]) (vs := [.ptr (rowP b)])
    (v0 := .null) (by simp [Env.get?]) hargs hcQ
  rw [hstep]
  simp only [Env.set, bind, Except.bind, execAt, rv, evalExpr, resolve, Store.getLocal, Mem.toStore,
    readLoc]
  rfl

/-! ### `ixFirst` -/

def ixFirstShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "First"}"

def ixFirstShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  ixOwnReadShim V instTy k (ixFirstShimName V k) "First"

theorem ixFirstShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (ixFirstShim V instTy k) = true :=
  ixOwnReadShim_c17Ok V instTy k _ _

def ixFirst_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o
  | none   => false

def ixFirst_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).head?
  | none   => none

def ixFirst_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧ res = (db.ix k o).head?

def ixFirst_fp : Slot V → Prop := fun _ => False

theorem ixFirst_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg}
    (hpre : ixFirst_pre V k st.db oa = true) :
    ixFirst_spec V k st.db st.db oa (ixFirst_run V k st oa) := by
  unfold ixFirst_pre at hpre; unfold ixFirst_run ixFirst_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem ixFirst_frame (st : GState V) : SameOutside V (ixFirst_fp V) st st := SameOutside.refl _ _

theorem ixFirst_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (hf : HasFirst V k) {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (ixFirstShimName V k) = .ok (ixFirstShim V instTy k))
    (hpre : ixFirst_pre V k st.db oa = true) (d : Nat) :
    callAt q (d + hf.dFirst + 1) m (ixFirstShimName V k) (instV :: ownArgVals V (V.own k) oa) =
      .ok (m, some (encR (ixFirst_run V k st oa))) := by
  unfold ixFirst_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hpre
    simp only [ixFirst_run, ho]
    exact ixOwnReadShim_callAt V hE hA.1 hf.hcnt hgl ho hown hlkS (hf.first_callAt m st.db o d hA.1 hown)

/-! ### `ixNext` -/

def ixNextShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "Next"}"

def ixNextShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  ixRowReadShim V instTy k (ixNextShimName V k) "Next"

theorem ixNextShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (ixNextShim V instTy k) = true :=
  ixRowReadShim_c17Ok V instTy k _ _

def ixNext_pre (k : Fin V.ni) (db : View.State V.np V.ni) (mb : Option Nat) : Bool :=
  match mb with
  | some b => inIxB V db k b
  | none   => false

def ixNext_run (k : Fin V.ni) (st : GState V) (mb : Option Nat) : Option Nat :=
  match mb with
  | some b =>
    match ownerOfRow V st.db k b with
    | some o => nextAfter (st.db.ix k o) b
    | none   => none
  | none => none

def ixNext_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (mb res : Option Nat) : Prop :=
  db' = db ∧ ∃ b o, mb = some b ∧ V.Owner db k o ∧ b ∈ db.ix k o ∧ res = nextAfter (db.ix k o) b

def ixNext_fp : Slot V → Prop := fun _ => False

theorem ixNext_spec_holds (k : Fin V.ni) {st : GState V} {mb : Option Nat}
    (hwf : GWf V st) (hpre : ixNext_pre V k st.db mb = true) :
    ixNext_spec V k st.db st.db mb (ixNext_run V k st mb) := by
  unfold ixNext_pre at hpre
  cases mb with
  | none => simp at hpre
  | some b =>
    simp only [inIxB, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨o, hmemO, hb⟩ := hpre
    have hown : V.Owner st.db k o := (mem_ownersOf_ix_iff V st.db k o).mp hmemO
    have hownRow : ownerOfRow V st.db k b = some o := ownerOfRow_eq_some_of_dbInv V hwf.dbInv hb
    exact ⟨rfl, b, o, rfl, hown, hb, by simp [ixNext_run, hownRow]⟩

theorem ixNext_frame (st : GState V) : SameOutside V (ixNext_fp V) st st := SameOutside.refl _ _

theorem ixNext_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (hn : HasNext V k) {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m st)
    (hlkS : lookupFun q (ixNextShimName V k) = .ok (ixNextShim V instTy k))
    (hpre : ixNext_pre V k st.db mb = true) (d : Nat) :
    callAt q (d + hn.dNext + 1) m (ixNextShimName V k) [instV, encR mb] =
      .ok (m, some (encR (ixNext_run V k st mb))) := by
  unfold ixNext_pre at hpre
  cases mb with
  | none => simp at hpre
  | some b =>
    simp only [inIxB, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨o, hmemO, hb⟩ := hpre
    have hown : V.Owner st.db k o := (mem_ownersOf_ix_iff V st.db k o).mp hmemO
    have hownRow : ownerOfRow V st.db k b = some o := ownerOfRow_eq_some V hA.1 hb
    simp only [ixNext_run, hownRow]
    exact ixRowReadShim_callAt V hE hlkS (hn.next_callAt m st.db o b d hA.1 hown hb)

end IxFirstNext

/-! ## 6. Operations 18–22: `Rbtree` Ordered Reads (`rbLast`, `rbPrev`, `rbFind`, `rbFirstGe`, `rbLastLt`) -/

section RbtreeReads

variable {p : Program} (V : VSch p)

/-! ### `rbLast` -/

def rbLastShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "Last"}"

def rbLastShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  ixOwnReadShim V instTy k (rbLastShimName V k) "Last"

theorem rbLastShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (rbLastShim V instTy k) = true :=
  ixOwnReadShim_c17Ok V instTy k _ _

def rbLast_pre (k : Fin V.ni) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o
  | none   => false

def rbLast_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).getLast?
  | none   => none

def rbLast_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (oa : OwnArg) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧ res = (db.ix k o).getLast?

def rbLast_fp : Slot V → Prop := fun _ => False

theorem rbLast_spec_holds (k : Fin V.ni) (st : GState V) {oa : OwnArg}
    (hpre : rbLast_pre V k st.db oa = true) :
    rbLast_spec V k st.db st.db oa (rbLast_run V k st oa) := by
  unfold rbLast_pre at hpre; unfold rbLast_run rbLast_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem rbLast_frame (st : GState V) : SameOutside V (rbLast_fp V) st st := SameOutside.refl _ _

theorem rbLast_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (rb : IsRbtree V k) {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (rbLastShimName V k) = .ok (rbLastShim V instTy k))
    (hpre : rbLast_pre V k st.db oa = true) (d : Nat) :
    callAt q (d + 1) m (rbLastShimName V k) (instV :: ownArgVals V (V.own k) oa) =
      .ok (m, some (encR (rbLast_run V k st oa))) := by
  unfold rbLast_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hpre
    have hcP : callAt p d m ((V.ixc k).fn "Last") (argsV (V.ixc k) o.path) =
        .ok (m, some (encR (st.db.ix k o).getLast?)) := by
      rw [rb.hc]; exact rbtree_last_callAt hN hown d rb.hc rb.hR rb.hlkLast hA.1
    simp only [rbLast_run, ho]
    exact ixOwnReadShim_callAt V hE hA.1 rb.hcnt hgl ho hown hlkS hcP

/-! ### `rbPrev` -/

def rbPrevShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "Prev"}"

def rbPrevShim (instTy : Ty) (k : Fin V.ni) : FunDef :=
  ixRowReadShim V instTy k (rbPrevShimName V k) "Prev"

theorem rbPrevShim_c17Ok (instTy : Ty) (k : Fin V.ni) :
    shimC17Ok (rbPrevShim V instTy k) = true :=
  ixRowReadShim_c17Ok V instTy k _ _

def rbPrev_pre (k : Fin V.ni) (db : View.State V.np V.ni) (mb : Option Nat) : Bool :=
  match mb with
  | some b => inIxB V db k b
  | none   => false

def rbPrev_run (k : Fin V.ni) (st : GState V) (mb : Option Nat) : Option Nat :=
  match mb with
  | some b =>
    match ownerOfRow V st.db k b with
    | some o => prevB none (st.db.ix k o) b
    | none   => none
  | none => none

def rbPrev_spec (k : Fin V.ni) (db db' : View.State V.np V.ni) (mb res : Option Nat) : Prop :=
  db' = db ∧ ∃ b o, mb = some b ∧ V.Owner db k o ∧ b ∈ db.ix k o ∧ res = prevB none (db.ix k o) b

def rbPrev_fp : Slot V → Prop := fun _ => False

theorem rbPrev_spec_holds (k : Fin V.ni) {st : GState V} {mb : Option Nat}
    (hwf : GWf V st) (hpre : rbPrev_pre V k st.db mb = true) :
    rbPrev_spec V k st.db st.db mb (rbPrev_run V k st mb) := by
  unfold rbPrev_pre at hpre
  cases mb with
  | none => simp at hpre
  | some b =>
    simp only [inIxB, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨o, hmemO, hb⟩ := hpre
    have hown : V.Owner st.db k o := (mem_ownersOf_ix_iff V st.db k o).mp hmemO
    have hownRow : ownerOfRow V st.db k b = some o := ownerOfRow_eq_some_of_dbInv V hwf.dbInv hb
    exact ⟨rfl, b, o, rfl, hown, hb, by simp [rbPrev_run, hownRow]⟩

theorem rbPrev_frame (st : GState V) : SameOutside V (rbPrev_fp V) st st := SameOutside.refl _ _

theorem rbPrev_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (rb : IsRbtree V k) {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hlkS : lookupFun q (rbPrevShimName V k) = .ok (rbPrevShim V instTy k))
    (hpre : rbPrev_pre V k st.db mb = true) (d : Nat) :
    callAt q (d + 1) m (rbPrevShimName V k) [instV, encR mb] =
      .ok (m, some (encR (rbPrev_run V k st mb))) := by
  unfold rbPrev_pre at hpre
  cases mb with
  | none => simp at hpre
  | some b =>
    simp only [inIxB, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨o, hmemO, hb⟩ := hpre
    have hown : V.Owner st.db k o := (mem_ownersOf_ix_iff V st.db k o).mp hmemO
    have hownRow : ownerOfRow V st.db k b = some o := ownerOfRow_eq_some V hA.1 hb
    have hcP : callAt p d m ((V.ixc k).fn "Prev") [.ptr (rowP b)] =
        .ok (m, some (encR (prevB none (st.db.ix k o) b))) := by
      rw [rb.hc]; exact rbtree_prev_callAt hN hown d rb.hc rb.hR rb.hlkPrev hb hA.1
    simp only [rbPrev_run, hownRow]
    exact ixRowReadShim_callAt V hE hlkS hcP

/-! ### Shared key-search shim for `rbFind`, `rbFirstGe`, `rbLastLt` -/

/-- Narrow `key : u64` to the tree's declared key width `kt` (`u8`, `u32`, `u64`). -/
def rbKeyArgExpr (kt : ScalarTy) : Expr :=
  match kt with
  | .u8  => .cast .u8 (rv "key")
  | .u32 => .cast .u32 (rv "key")
  | _    => rv "key"

private theorem eval_rbKeyArgExpr {m : Mem} {loc : Env} {kt : ScalarTy} {key : Nat}
    (hkt : kt ≠ .bool) (hfit : fitsScalarB kt key = true)
    (hkey : loc.get? "key" = some (.u64 (UInt64.ofNat key))) :
    ∃ kv, evalExpr (m.toStore loc) (rbKeyArgExpr kt) = .ok kv ∧
      RbtreeC.decKey kt (some kv) = some key := by
  have hv := ev_var (m := m) hkey
  cases kt with
  | u8 =>
    simp only [fitsScalarB, decide_eq_true_eq] at hfit
    refine ⟨.u8 (UInt8.ofNat key), ?_, ?_⟩
    · change (evalExpr _ (.rd (.var "key")) >>= evalCast .u8) = _
      rw [hv]; simp [bind, Except.bind, evalCast]
    · simp only [RbtreeC.decKey, Option.some.injEq]
      change key % 2 ^ 8 = key
      exact Nat.mod_eq_of_lt hfit
  | u32 =>
    simp only [fitsScalarB, decide_eq_true_eq] at hfit
    refine ⟨.u32 (UInt32.ofNat key), ?_, ?_⟩
    · change (evalExpr _ (.rd (.var "key")) >>= evalCast .u32) = _
      rw [hv]; simp [bind, Except.bind, evalCast]
    · simp only [RbtreeC.decKey, Option.some.injEq]
      change key % 2 ^ 32 = key
      exact Nat.mod_eq_of_lt hfit
  | u64 =>
    simp only [fitsScalarB, decide_eq_true_eq] at hfit
    refine ⟨.u64 (UInt64.ofNat key), hv, ?_⟩
    simp only [RbtreeC.decKey, Option.some.injEq]
    change key % 2 ^ 64 = key
    exact Nat.mod_eq_of_lt hfit
  | bool => exact absurd rfl hkt

def rbKeySearchShim (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) (shimNm op : Ident) : FunDef :=
  let c := V.ixc k
  let w := V.own k
  { name   := shimNm
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("key", .scalar .u64)]
    ret    := some (.ptr (.strct c.elem))
    locals := ownLocals V w ++ [ptrL "_r" c.elem]
    body   := Stmt.block [
      .call (some "_r") (c.fn op) (ownCallExprs V w ++ [rbKeyArgExpr kt]),
      .ret (some (rv "_r"))
    ] }

theorem rbKeySearchShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) (shimNm op : Ident) :
    shimC17Ok (rbKeySearchShim V instTy k kt shimNm op) = true := by
  cases kt <;>
    (simp only [shimC17Ok, rbKeySearchShim, rbKeyArgExpr, funHasSpan, List.any_cons, List.any_append,
      ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
      ptrL, nul, Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]; rfl)

private theorem rbKeySearchShim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} {kt : ScalarTy} {shimNm op cntF : Ident} {m : Mem} {st : GState V}
    {oa : OwnArg} {o : Obj} {key : Nat} {instV : Value} {res : Option Nat} {d : Nat}
    (hE : ExtOf p q) (hA : V.Abs m st.db) (hcnt : (V.ix k).cntF = some cntF)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hkt : kt ≠ .bool) (hfit : fitsScalarB kt key = true)
    (ho : ownObj V (V.own k) oa = some o) (hown : V.Owner st.db k o)
    (hlkS : lookupFun q shimNm = .ok (rbKeySearchShim V instTy k kt shimNm op))
    (hcP : ∀ kv, RbtreeC.decKey kt (some kv) = some key →
      callAt p (d + 1) m ((V.ixc k).fn op) (argsV (V.ixc k) o.path ++ [kv]) = .ok (m, some (encR res))) :
    callAt q (d + 2) m shimNm (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) =
      .ok (m, some (encR res)) := by
  let extraE : Env := [("key", .u64 (UInt64.ofNat key))]
  let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE ++ ownLocEnv V (V.own k) oa
  let loc0 : Env := baseLoc ++ [("_r", .null)]
  have hfr : buildFrame m (rbKeySearchShim V instTy k kt shimNm op)
      (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) = .ok loc0 :=
    buildFrame_own_shim V ho instV
      (extraP := [("key", .scalar .u64)]) (extraV := [.u64 (UInt64.ofNat key)])
      (extraE := extraE) (by rfl)
      (extraL := [ptrL "_r" (V.ixc k).elem]) (extraInit := [("_r", .null)])
      (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
  have hkeyGet : loc0.get? "key" = some (.u64 (UInt64.ofNat key)) := by
    have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "key" = none := by
      simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
    have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "key" =
        some (.u64 (UInt64.ofNat key)) := by
      rw [env_get?_append_right h1]; simp [extraE, Env.get?]
    exact env_get?_append_left (env_get?_append_left h2)
  obtain ⟨kv, hkvEv, hkvDec⟩ := eval_rbKeyArgExpr (m := m) hkt hfit hkeyGet
  have hcQ := callAt_extOf hE (hcP kv hkvDec)
  have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE)
    (extraInit := [("_r", .null)]) hgl ho (by rfl) (ix_inl_readable V hA hcnt ho hown)
  have hargs : (ownCallExprs V (V.own k) ++ [rbKeyArgExpr kt]).mapM (evalExpr (m.toStore loc0)) =
      .ok (argsV (V.ixc k) o.path ++ [kv]) := by
    rw [List.mapM_append, hownArgs]
    simp [hkvEv, bind, Except.bind, pure, Except.pure]
  have hrNone : baseLoc.get? "_r" = none := by
    have h1 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa) "_r" = none := by
      simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
    have h2 : Env.get? (("_inst", instV) :: ownEnv V (V.own k) oa ++ extraE) "_r" = none := by
      rw [env_get?_append_right h1]; simp [extraE, Env.get?]
    rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
  have hrGet : loc0.get? "_r" = some .null := by
    rw [env_get?_append_right hrNone]; simp [Env.get?]
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (rbKeySearchShim V instTy k kt shimNm op).body =
      .seq (.call (some "_r") ((V.ixc k).fn op) (ownCallExprs V (V.own k) ++ [rbKeyArgExpr kt]))
           (.ret (some (rv "_r"))) := rfl
  rw [hbody, execStmt, execAt_seq', x_call_some hrGet hargs hcQ, ownEnv_set_last hrNone]
  have hrGet' : Env.get? (baseLoc ++ [("_r", encR res)]) "_r" = some (encR res) := by
    rw [env_get?_append_right hrNone]; simp [Env.get?]
  simp only [bind, Except.bind, execAt, rv, ev_var hrGet']
  rfl

/-! ### `rbFind` -/

def rbFindShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "Find"}"

def rbFindShim (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) : FunDef :=
  rbKeySearchShim V instTy k kt (rbFindShimName V k) "Find"

theorem rbFindShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) :
    shimC17Ok (rbFindShim V instTy k kt) = true :=
  rbKeySearchShim_c17Ok V instTy k kt _ _

def rbFind_pre (k : Fin V.ni) (kt : ScalarTy) (db : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && fitsScalarB kt key
  | none   => false

def rbFind_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (key : Nat) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).find? (fun b => V.key st.db k (rowP b) == key)
  | none   => none

def rbFind_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧
    res = (db.ix k o).find? (fun b => V.key db k (rowP b) == key)

def rbFind_fp : Slot V → Prop := fun _ => False

theorem rbFind_spec_holds (k : Fin V.ni) (kt : ScalarTy) (st : GState V) {oa : OwnArg} {key : Nat}
    (hpre : rbFind_pre V k kt st.db oa key = true) :
    rbFind_spec V k st.db st.db oa key (rbFind_run V k st oa key) := by
  unfold rbFind_pre at hpre; unfold rbFind_run rbFind_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem rbFind_frame (st : GState V) : SameOutside V (rbFind_fp V) st st := SameOutside.refl _ _

theorem rbFind_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (rb : IsRbtree V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {key : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (rbFindShimName V k) = .ok (rbFindShim V instTy k rb.t.kt))
    (hpre : rbFind_pre V k rb.t.kt st.db oa key = true) (d : Nat) :
    callAt q (d + 2) m (rbFindShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) =
      .ok (m, some (encR (rbFind_run V k st oa key))) := by
  unfold rbFind_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff] at hpre
    obtain ⟨hok, hfit⟩ := hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    simp only [rbFind_run, ho]
    exact rbKeySearchShim_callAt V hE hA.1 rb.hcnt hgl rb.hkt hfit ho hown hlkS fun kv hdec => by
      rw [rb.hc]
      simpa [findByKey] using
        rbtree_find_callAt hN hown d rb.hc rb.hR rb.hv rb.hok rb.hlkFind hdec hA.1

/-! ### `rbFirstGe` -/

def rbFirstGeShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "FirstGe"}"

def rbFirstGeShim (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) : FunDef :=
  rbKeySearchShim V instTy k kt (rbFirstGeShimName V k) "FirstGe"

theorem rbFirstGeShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) :
    shimC17Ok (rbFirstGeShim V instTy k kt) = true :=
  rbKeySearchShim_c17Ok V instTy k kt _ _

def rbFirstGe_pre (k : Fin V.ni) (kt : ScalarTy) (db : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && fitsScalarB kt key
  | none   => false

def rbFirstGe_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (key : Nat) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).find? (fun b => decide (key ≤ V.key st.db k (rowP b)))
  | none   => none

def rbFirstGe_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧
    res = (db.ix k o).find? (fun b => decide (key ≤ V.key db k (rowP b)))

def rbFirstGe_fp : Slot V → Prop := fun _ => False

theorem rbFirstGe_spec_holds (k : Fin V.ni) (kt : ScalarTy) (st : GState V) {oa : OwnArg} {key : Nat}
    (hpre : rbFirstGe_pre V k kt st.db oa key = true) :
    rbFirstGe_spec V k st.db st.db oa key (rbFirstGe_run V k st oa key) := by
  unfold rbFirstGe_pre at hpre; unfold rbFirstGe_run rbFirstGe_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem rbFirstGe_frame (st : GState V) : SameOutside V (rbFirstGe_fp V) st st := SameOutside.refl _ _

theorem rbFirstGe_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (rb : IsRbtree V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {key : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (rbFirstGeShimName V k) = .ok (rbFirstGeShim V instTy k rb.t.kt))
    (hpre : rbFirstGe_pre V k rb.t.kt st.db oa key = true) (d : Nat) :
    callAt q (d + 2) m (rbFirstGeShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) =
      .ok (m, some (encR (rbFirstGe_run V k st oa key))) := by
  unfold rbFirstGe_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff] at hpre
    obtain ⟨hok, hfit⟩ := hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    simp only [rbFirstGe_run, ho]
    exact rbKeySearchShim_callAt V hE hA.1 rb.hcnt hgl rb.hkt hfit ho hown hlkS fun kv hdec => by
      rw [rb.hc]
      exact rbtree_firstGe_callAt hN hown d rb.hc rb.hR rb.hv rb.hok rb.hlkFirstGe hdec hA.1

/-! ### `rbLastLt` -/

def rbLastLtShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "LastLt"}"

def rbLastLtShim (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) : FunDef :=
  rbKeySearchShim V instTy k kt (rbLastLtShimName V k) "LastLt"

theorem rbLastLtShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) :
    shimC17Ok (rbLastLtShim V instTy k kt) = true :=
  rbKeySearchShim_c17Ok V instTy k kt _ _

def rbLastLt_pre (k : Fin V.ni) (kt : ScalarTy) (db : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && fitsScalarB kt key
  | none   => false

def rbLastLt_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (key : Nat) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => ((st.db.ix k o).filter (fun b => decide (V.key st.db k (rowP b) < key))).getLast?
  | none   => none

def rbLastLt_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧
    res = ((db.ix k o).filter (fun b => decide (V.key db k (rowP b) < key))).getLast?

def rbLastLt_fp : Slot V → Prop := fun _ => False

theorem rbLastLt_spec_holds (k : Fin V.ni) (kt : ScalarTy) (st : GState V) {oa : OwnArg} {key : Nat}
    (hpre : rbLastLt_pre V k kt st.db oa key = true) :
    rbLastLt_spec V k st.db st.db oa key (rbLastLt_run V k st oa key) := by
  unfold rbLastLt_pre at hpre; unfold rbLastLt_run rbLastLt_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem rbLastLt_frame (st : GState V) : SameOutside V (rbLastLt_fp V) st st := SameOutside.refl _ _

theorem rbLastLt_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (rb : IsRbtree V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {key : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (rbLastLtShimName V k) = .ok (rbLastLtShim V instTy k rb.t.kt))
    (hpre : rbLastLt_pre V k rb.t.kt st.db oa key = true) (d : Nat) :
    callAt q (d + 2) m (rbLastLtShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) =
      .ok (m, some (encR (rbLastLt_run V k st oa key))) := by
  unfold rbLastLt_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff] at hpre
    obtain ⟨hok, hfit⟩ := hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    simp only [rbLastLt_run, ho]
    exact rbKeySearchShim_callAt V hE hA.1 rb.hcnt hgl rb.hkt hfit ho hown hlkS fun kv hdec => by
      rw [rb.hc]
      exact rbtree_lastLt_callAt hN hown d rb.hc rb.hR rb.hv rb.hok rb.hlkLastLt hdec hA.1

end RbtreeReads

end Amcc.View.GStore
