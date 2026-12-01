import Amcc.View.GStoreAry

/-!
# Generic Store — Index (`VIx`), Hash (`Ohash`/`Thash`), and Red-Black Tree (`Rbtree`) Operations

Index operations of the schema-generic verified store (`docs/GENERIC-STORE.md`):
- **Generic `VIx` index ops** (indexed by `k : Fin V.ni`, supporting all 6 `VIx` kinds —
  `Llist`, `Rbtree`, `Ohash`, `Thash`, `ThashNu`, `Bheap`):
  - `ixInsert`: insert a live unindexed row into index `k` at owner `o`
    (works for both `noGrow = true` and capacity-checked growing indexes);
  - `ixRemove`: remove a row from index `k` at owner `o`;
  - `ixN`: pure read of `(db.ix k o).length` via `(V.ix k).cntF`;
  - `ixCap`: pure read of `db.cap k o` via constant, direct `u32` field, or halved `u32` field (`slots_n >> 1`);
  - `ixFirst`: pure read of `(db.ix k o).head?` (for any `HasFirst V k`);
  - `ixNext`: pure read of `nextAfter (db.ix k o) b` at the unique owner of `b`
    (for any `HasNext V k`; uniqueness by `DbInv.ixUniq` / `AbsF.uniq`).
- **`Rbtree`-specific ordered reads** (for any `IsRbtree V k`):
  - `rbLast`, `rbPrev`, `rbFind`, `rbFirstGe`, `rbLastLt` (for any integer key
    width `u8` / `u32` / `u64`).
- **Hash key lookup** (for any `HasHashFind V k`: `Ohash` and unique `Thash`):
  - `hashFind`: pure key lookup returning `(db.ix k o).find? (fun b => V.key db k (rowP b) == key)`.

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
  | .root         => .fld (.glob V.g) f
  | .rootInl a _  => .fld (.idx (.fld (.glob V.g) a) (.var "_oi")) f
  | .rootSub a fs => .fld (foldFld (.glob V.g) (a :: fs)) f
  | .rows _       => .fld (.deref "own") f
  | .inl _ a _    => .fld (.idx (.fld (.deref "own") a) (.var "_oi")) f
  | .sub _ a fs   => .fld (foldFld (.deref "own") (a :: fs)) f

theorem ownFieldLVal_idxOk (w : Own V.np) (f : Ident) :
    lvalIdxOk (ownFieldLVal V w f) = true := by
  cases w with
  | root | rootInl _ _ | rows _ | inl _ _ _ => rfl
  | rootSub a fs => exact lvalIdxOk_foldFld (.glob V.g) (a :: fs) rfl
  | sub _ a fs => exact lvalIdxOk_foldFld (.deref "own") (a :: fs) rfl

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
  | rootInl a n =>
    cases oa with
    | rootInl j =>
      simp only [ownObj] at ho
      split at ho
      · rename_i hjn
        simp only [Option.some.injEq] at ho
        subst ho
        let loc : Env := ("_inst", instV) :: ownEnv V (.rootInl a n) (.rootInl j) ++ extraE ++
            ownLocEnv V (.rootInl a n) (.rootInl j) ++ extraInit
        have hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)) := by
          have hpre : Env.get? (("_inst", instV) :: ownEnv V (.rootInl a n) (.rootInl j) ++ extraE) "_oi" = none := by
            simp only [ownEnv, List.cons_append, Env.get?]
            simpa using hnoOi
          show Env.get? ((("_inst", instV) :: ownEnv V (.rootInl a n) (.rootInl j) ++ extraE) ++
              ownLocEnv V (.rootInl a n) (.rootInl j) ++ extraInit) "_oi" = _
          rw [List.append_assoc, env_get?_append_right hpre]
          simp [ownLocEnv, Env.get?]
        have hrdSome : (rdP m (Obj.inl (.glob V.g) a j).path f).isSome = true := by rw [hrd]; rfl
        have haddr := eval_rootInl_addr hoi hjn.2 hrdSome
        simp only [evalExpr] at haddr
        cases hri : resolve (m.toStore loc) (.idx (.fld (.glob V.g) a) (.var "_oi")) with
        | error e => simp [hri, bind, Except.bind] at haddr
        | ok lc =>
          simp only [hri, bind, Except.bind] at haddr
          cases lc with
          | lcl _ => cases haddr
          | glb pt =>
            simp only [Except.ok.injEq, Value.ptr.injEq] at haddr
            subst haddr
            have hrm : (m.toStore loc).readPath ⟨.glob V.g, [.fld a, .idx j, .fld f]⟩ = some v := hrd
            change (resolve (m.toStore loc) (.fld (.idx (.fld (.glob V.g) a) (.var "_oi")) f) >>=
                fun lc => readLoc (m.toStore loc) lc) = .ok v
            have hresF : resolve (m.toStore loc) (.fld (.idx (.fld (.glob V.g) a) (.var "_oi")) f) =
                .ok (.glb ⟨.glob V.g, [.fld a, .idx j, .fld f]⟩) := by
              unfold resolve
              rw [hri]
              simp [Obj.path, bind, Except.bind, hrm]
            rw [hresF]
            simp [bind, Except.bind, readLoc, hrm]
      · cases ho
    | root | row _ | inl _ _ => simp [ownObj] at ho
  | rootSub a fs =>
    cases oa <;> simp [ownObj] at ho
    subst ho
    let loc : Env := ("_inst", instV) :: ownEnv V (.rootSub a fs) .root ++ extraE ++
        ownLocEnv V (.rootSub a fs) .root ++ extraInit
    have hrm : (m.toStore loc).readPath ⟨.glob V.g, (a :: fs).map PathStep.fld ++ [.fld f]⟩ = some v := hrd
    have hmem : ((m.toStore loc).readPath ⟨.glob V.g, (a :: fs).map PathStep.fld ++ [.fld f]⟩).isSome = true := by
      rw [hrm]; rfl
    have hglb : (m.glb.get? V.g).isSome = true := by
      have h0 := hmem
      simp only [Store.readPath, Store.rootVal, Mem.toStore] at h0
      cases h : m.glb.get? V.g <;> simp [h] at h0 ⊢
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp hglb
    have hbase : resolve (m.toStore loc) (.glob V.g) = .ok (.glb ⟨.glob V.g, []⟩) := by
      simp [resolve, Mem.toStore, hrv]
    have hresSub := resolve_foldFld (m.toStore loc) (a :: fs) (.glob V.g) ⟨.glob V.g, []⟩ [.fld f] hbase hmem
    have hresF : resolve (m.toStore loc) (.fld (foldFld (.glob V.g) (a :: fs)) f) =
        .ok (.glb ⟨.glob V.g, (a :: fs).map PathStep.fld ++ [.fld f]⟩) := by
      unfold resolve
      rw [hresSub]
      simp only [List.nil_append, bind, Except.bind]
      rw [hrm]
    change (resolve (m.toStore loc) (.fld (foldFld (.glob V.g) (a :: fs)) f) >>=
        fun lc => readLoc (m.toStore loc) lc) = .ok v
    rw [hresF]
    simp only [bind, Except.bind, readLoc]
    rw [hrm]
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
    | root | rootInl _ | inl _ _ => simp [ownObj] at ho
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
    | root | rootInl _ | row _ => simp [ownObj] at ho
  | sub t a fs =>
    cases oa with
    | row mb =>
      cases mb with
      | none => simp [ownObj] at ho
      | some b =>
        simp only [ownObj, Option.some.injEq] at ho
        subst ho
        let loc : Env := ("_inst", instV) :: ownEnv V (.sub t a fs) (.row (some b)) ++ extraE ++
            ownLocEnv V (.sub t a fs) (.row (some b)) ++ extraInit
        have hown : loc.get? "own" = some (.ptr (rowP b)) := by
          simp [loc, ownEnv, Env.get?, encR]
        have hrm : (m.toStore loc).readPath ⟨.blk b, (a :: fs).map PathStep.fld ++ [.fld f]⟩ = some v := hrd
        have hmem : ((m.toStore loc).readPath ⟨.blk b, (a :: fs).map PathStep.fld ++ [.fld f]⟩).isSome = true := by
          rw [hrm]; rfl
        have hhp : (m.hp.get? b).isSome = true := by
          have h0 := hmem
          simp only [Store.readPath, Store.rootVal, Mem.toStore] at h0
          cases h : m.hp.get? b <;> simp [h] at h0 ⊢
        obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp hhp
        have hbase : resolve (m.toStore loc) (.deref "own") = .ok (.glb (rowP b)) := by
          simp [resolve, Store.getLocal, Mem.toStore, hown, rowP, Store.rootVal, hrv]
        have hresSub := resolve_foldFld (m.toStore loc) (a :: fs) (.deref "own") (rowP b) [.fld f] hbase hmem
        have hresF : resolve (m.toStore loc) (.fld (foldFld (.deref "own") (a :: fs)) f) =
            .ok (.glb ⟨.blk b, (a :: fs).map PathStep.fld ++ [.fld f]⟩) := by
          unfold resolve
          rw [hresSub]
          simp only [rowP, List.nil_append, bind, Except.bind]
          rw [hrm]
        change (resolve (m.toStore loc) (.fld (foldFld (.deref "own") (a :: fs)) f) >>=
            fun lc => readLoc (m.toStore loc) lc) = .ok v
        rw [hresF]
        simp only [bind, Except.bind, readLoc]
        rw [hrm]
    | root | rootInl _ | inl _ _ => simp [ownObj] at ho

/-- For any index `k` with a count field `cntF = some f`, a live owner
has readable field `f` in any memory satisfying `V.Abs m db`. -/
theorem ix_inl_readable {m : Mem} {db : View.State V.np V.ni} {k : Fin V.ni}
    {f : Ident} {o : Obj}
    (hA : V.Abs m db) (hcnt : (V.ix k).cntF = some f)
    (hok : V.Owner db k o) :
    ∃ g, (rdP m o.path g).isSome = true := by
  obtain ⟨F, hAF⟩ := hA
  have hrd := (V.ix k).cntRead (V.key db k) m o.path _ f hcnt (hAF.rep k o hok)
  exact ⟨f, by rw [hrd]; rfl⟩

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
  | pool _ _ | val _ _ | ary _ _ | alloc | oracle => rfl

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

/-- Every `Ohash` `Remove` call preserves `(al, ah, next)`. -/
theorem ohash_remove_noAF {c : FieldCtx}
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Ohash.removeDef c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (c.fn "Remove") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (okCall := fun nm => nm == c.fn "Remove")
    (fun f fd hf hlk => by
      have heq : f = c.fn "Remove" := eq_of_beq hf
      subst heq; rw [hlkR] at hlk; cases hlk
      simp [Ohash.removeDef, Ohash.stepSS, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when,
        loopW, Amcc.Gen.set, stmtNoAF])
    (beq_self_eq_true _) hc

/-- Every `Thash` / `ThashNu` `Remove` call preserves `(al, ah, next)`. -/
theorem thash_remove_noAF {c : FieldCtx}
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (c.fn "Remove") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (okCall := fun nm => nm == c.fn "Remove")
    (fun f fd hf hlk => by
      have heq : f = c.fn "Remove" := eq_of_beq hf
      subst heq; rw [hlkR] at hlk; cases hlk
      simp [Thash.removeDef, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, ifte,
        loopW, Amcc.Gen.set, stmtNoAF])
    (beq_self_eq_true _) hc

/-- Closed set of alloc-free `Bheap` functions (`Remove`, `Upheap`, `Downheap`). -/
def bheapRemNoAFSet (c : FieldCtx) (nm : Ident) : Bool :=
  nm == c.fn "Remove" || nm == c.fn "Upheap" || nm == c.fn "Downheap"

/-- Every `Bheap` `Remove` call preserves `(al, ah, next)`. -/
theorem bheap_remove_noAF {c : FieldCtx} {key : Ident}
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Bheap.removeDef c))
    (hlkU : lookupFun p (c.fn "Upheap") = .ok (Bheap.upheapDef c key))
    (hlkD : lookupFun p (c.fn "Downheap") = .ok (Bheap.downheapDef c key))
    {d : Nat} {m m' : Mem} {vs : List Value} {r : Option Value}
    (hc : callAt p d m (c.fn "Remove") vs = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next :=
  callAt_noAF_closed (okCall := bheapRemNoAFSet c)
    (fun f fd hf hlk => by
      simp only [bheapRemNoAFSet, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with (rfl | rfl) | rfl
      · rw [hlkR] at hlk; cases hlk
        simp [Bheap.removeDef, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, callTo,
          Amcc.Gen.set, stmtNoAF, bheapRemNoAFSet]
      · rw [hlkU] at hlk; cases hlk
        simp [Bheap.upheapDef, FieldCtx.fnP, blk, Stmt.block, ifte, loopW, Amcc.Gen.set, ret, stmtNoAF]
      · rw [hlkD] at hlk; cases hlk
        simp [Bheap.downheapDef, FieldCtx.fnP, blk, Stmt.block, when, Stmt.when, ifte, loopW,
          Amcc.Gen.set, ret, stmtNoAF])
    (by simp [bheapRemNoAFSet]) hc

/-- Helper: `wrP` preserves `m.next`. -/
private theorem wrP_next_eq (m : Mem) (q : Path) (f : Ident) (w : Value) :
    (wrP m q f w).next = m.next := by
  unfold wrP
  split
  · rename_i σ h
    simp only [Store.writePath] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        cases (fldPath q f).root <;> simp [Store.setRoot, Store.toMem, Mem.toStore]
  · rfl

/-- When `Ohash` already has `2 * (len + 1) ≤ slots_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem ohash_insert_noAF {t : OhashC.Oh}
    (hv : t.Valid) (hz : t.SlotZero p)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {S : UInt32} (hsN : rdP m o t.sN = some (.u32 S)) (hroom : 2 * (rs.length + 1) ≤ S.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have hd := hv.distinct
  have hsn := t.hv_not_slot
  have hg := t.rep_glob hr hown
  obtain ⟨hinl, hhvS, kvq, hkvq, hdq⟩ := hrdy
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  have hnotpar : ∀ f, f ∈ t.rowFields → f ∉ t.parFields := fun f hf h' => hd.row_par f hf f h' rfl
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := t.insLs) (body := t.insertSS)
    (by unfold OhashC.Oh.insertSS OhashC.Oh.insSS FieldCtx.args; cases t.c.glob <;> rfl)
    (by
      intro ld hld
      simp only [OhashC.Oh.insLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Ohash.insertMaybeDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.insLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hret0 : loc0.get? "_ret" = some (.bool false) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  have hh0 : loc0.get? "_h" = some (.u32 0) := by rw [← hloc]; simp only [OhashC.Oh.insLs]; oh_get hown
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Ohash.insertMaybeDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    -- Unfold `Ohash.insertMaybeDef` body
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Ohash.inF t.c)))
          (callTo "_h" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h") ::
           call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]) ::
           [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
           , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
           , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
           , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
           , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
           , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
           , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
           , when (rv "_ret")
             [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
             , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
             , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1h : loc1.get? "_h" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hh0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Ohash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_h" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h"))
          (.seq (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]))
            (blk [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
                 , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
                 , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
                 , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
                 , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
                 , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
                 , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
                 , when (rv "_ret")
                   [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
                   , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
                   , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
                   , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_h" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_h" (.u32 (ThashC.hashV kvq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_h") h1h
        (args1 (ev_pq h1row hkvq)) (ThashC.hash_call hlkH hdq m (d + 1))
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_h" (.u32 (ThashC.hashV kvq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_h" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2h : loc2.get? "_h" = some (.u32 (ThashC.hashV kvq)) := by rw [← hl2, Env.get?_set_self, h1h]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Ohash.hashF t.c)) (rv "_h")) (m.toStore loc2) =
        .ok ((wrP m q t.hv (.u32 (ThashC.hashV kvq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2h)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q t.hv (.u32 (ThashC.hashV kvq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb =>
      t.out_slots hr hsn hb (by rw [hhv0]; rfl)
    have hr1 : t.Rep m1 o rs := t.rep_frame hr (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, s, rfl⟩
      · exact ThashC.fld_nov hSoq.symm (fun _ e => hnotpar t.hv (by simp [OhashC.Oh.rowFields]) (e ▸ hf))
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · simp [Path.overlaps, fldPath, hqbk b hb])
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hsN1 : rdP m1 o t.sN = some (.u32 S) := by
      rw [← hm1, OhashC.Ins.rdP_wrP_other hSoq.symm
        (fun _ e => hnotpar t.hv (by simp [OhashC.Oh.rowFields]) (by rw [e]; simp [OhashC.Oh.parFields]))]
      exact hsN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (OhashC.Ins.wrP_al_ah m q t.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (OhashC.Ins.wrP_al_ah m q t.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q t.hv _
    have hres := t.reserve_spec hv hlkR hlkA hz hown hr1 hfresh1 1 (by simp; omega) d
    rcases hres with ⟨_, _, _, _, hbad⟩ | ⟨m2, hcR, -, -, -, -, -, hsame⟩
    · exact absurd (hbad S hsN1) (by simp; omega)
    have hm2 : m2 = m1 := hsame S hsN1 (by simp; omega)
    rw [hm2] at hcR
    have hargsR : (t.c.args ++ [u32l 1]).mapM (evalExpr (m1.toStore loc2)) = .ok (argsV t.c o ++ [.u32 1]) := by
      unfold FieldCtx.args argsV
      cases t.c.glob with
      | none => exact mapM_evalExpr_cons (ev_var h2par) (mapM_evalExpr_cons rfl rfl)
      | some _ => exact mapM_evalExpr_cons rfl rfl
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1)) (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])) (m1.toStore loc2) =
        .ok (m1.toStore loc2, .normal) := x_call_none hargsR hcR
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_m") (sub (t.c.rpf "slots_n") (u32l 1))
             , Amcc.Gen.set (lv "_s") (t.c.rpf "slots")
             , Amcc.Gen.set (lv "_i") (.bin .band (rv "_h") (rv "_m"))
             , Amcc.Gen.set (lv "_e") (.rd (Ohash.rowAt "_s" "_i"))
             , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
             , loopW "_it" (.var "_bd") (Ohash.probeG t.c t.key "_h" (rf "row" t.key)) Ohash.stepSS
             , when (notNull "_e" t.c.elem) [Amcc.Gen.set (lv "_ret") (bl false)]
             , when (rv "_ret")
               [ Amcc.Gen.set (Ohash.rowAt "_s" "_i") (rv "row")
               , Amcc.Gen.set (Ohash.hcAt "_s" "_i") (rv "_h")
               , Amcc.Gen.set (fx "row" (Ohash.inF t.c)) (bl true)
               , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]) = true := by
      simp [Ohash.stepSS, blk, Stmt.block, when, Stmt.when, loopW, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When unique `Thash` already has `len + 1 ≤ buckets_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem thash_insert_noAF {t : ThashC.Th}
    (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  have hrG : t.toG.Rep m o rs := t.rep_iff.mp hr
  have hd := (show t.toG.Valid from hv).distinct
  have hg := t.toG.rep_glob hrG hown
  obtain ⟨hinl, hnxS, hhvS, kvq, hkvq, hdq⟩ := hrdy
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef :=
    [boolL "_ret", u32L "_idx", u32L "_it", u32L "_bd", Thash.bucketsL t.c "_b", ptrL "_e" t.c.elem]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := t.toG.insertSS (rf "row" t.key) (Thash.dupLoop t.c t.key))
    (by unfold ThashC.G.insertSS ThashC.G.insSS Thash.dupLoop FieldCtx.args
        cases t.c.glob <;>
          simp [blk, when, Stmt.when, Stmt.block, ifte, loopW, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, land, eq, notNull, Thash.slot,
            stmtMentions, exprMentions, lvalMentions, FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF t.c)))
          (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx") ::
           call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]) ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
           , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
           , Thash.dupLoop t.c t.key
           , when (rv "_ret")
             [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1idx : loc1.get? "_idx" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hidx0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx"))
          (.seq (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]))
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
                 , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
                 , Thash.dupLoop t.c t.key
                 , when (rv "_ret")
                   [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
                   , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                   , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
                   , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (ThashC.hashV kvq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx
        (args1 (ev_pq h1row hkvq)) (ThashC.hash_call hlkH hdq m (d + 1))
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (ThashC.hashV kvq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (ThashC.hashV kvq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q t.hv (.u32 (ThashC.hashV kvq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q t.hv (.u32 (ThashC.hashV kvq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o t.toG.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
      obtain ⟨vs, hvs, hpv⟩ := t.toG.rep_blk hrG hb
      exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q t.hv)).isSome by
        rw [show readMem m (fldPath q t.hv) = rdP m q t.hv from rfl, hhv0]; rfl)
    have hr1 : t.toG.Rep m1 o rs := t.toG.rep_frame hrG (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ThashC.fld_nov hSoq.symm (fun _ e => ?_)
        subst e; simp [ThashC.G.parFields] at hf
        rcases hf with h | h | h
        · exact hd.bE_hv h.symm
        · exact hd.bN_hv h.symm
        · exact hd.cnt_hv h.symm
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · rw [overlaps_symm]; exact ThashC.root_nov (hqbk b hb))
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hbN1 : rdP m1 o t.toG.bN = some (.u32 nb) := by
      rw [← hm1]
      exact (ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ => hd.bN_hv)).trans hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q t.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q t.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q t.hv _
    have hres := t.toG.reserve_spec hv hlkR hlkA hown hr1 hfresh1 1 (by simp; omega) d
    rcases hres with ⟨_, _, _, _, hbad⟩ | ⟨m2, hcR, -, -, -, -, hsame⟩
    · exact absurd (hbad nb hbN1) (by simp; omega)
    have hm2 : m2 = m1 := hsame nb hbN1 (by simp; omega)
    rw [hm2] at hcR
    have hargsR : (t.c.args ++ [u32l 1]).mapM (evalExpr (m1.toStore loc2)) = .ok (argsV t.c o ++ [.u32 1]) := by
      unfold FieldCtx.args argsV
      cases t.c.glob with
      | none => exact mapM_evalExpr_cons (ev_var h2par) (mapM_evalExpr_cons rfl rfl)
      | some _ => exact mapM_evalExpr_cons rfl rfl
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1)) (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])) (m1.toStore loc2) =
        .ok (m1.toStore loc2, .normal) := x_call_none hargsR hcR
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
             , Amcc.Gen.set (lv "_e") (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (lv "_bd") (add (t.c.rpf "n") (u32l 1))
             , Thash.dupLoop t.c t.key
             , when (rv "_ret")
               [ Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
               , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
               , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
               , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ] ]) = true := by
      simp [Thash.dupLoop, blk, Stmt.block, when, Stmt.when, ifte, loopW, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When non-unique `ThashNu` already has `len + 1 ≤ buckets_n`, `InsertMaybe` preserves `(al, ah, next)`. -/
theorem thashNu_insert_noAF {t : ThashC.Th}
    (hv : (t.toGU false).Valid)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : (t.toGU false).Rep m o rs) (hfresh : m.Fresh)
    (hq : q ∉ rs) (hrdy : (t.toGU false).Ready m q) (hsep : Rbtree.SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {nb : UInt32} (hbN : rdP m o t.bN = some (.u32 nb)) (hroom : rs.length + 1 ≤ nb.toNat)
    (hc : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  let g := t.toGU false
  have hd := hv.distinct
  have hg := g.rep_glob hr hown
  obtain ⟨hinl, hnxS, hhvS, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsep q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsep o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  let ls : List LocalDef := [boolL "_ret", u32L "_idx", Thash.bucketsL t.c "_b"]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := ls)
    (body := g.insertNuSS (rf "row" t.key))
    (by unfold ThashC.G.insertNuSS ThashC.G.insNuSS FieldCtx.args
        cases t.c.glob <;>
          simp [g, ThashC.Th.toGU, blk, when, Stmt.when, Stmt.block, call, callTo, rv, fx, rf,
            Amcc.Gen.set, lv, sub, add, Thash.slot, stmtMentions, exprMentions, lvalMentions,
            FieldCtx.rpf, FieldCtx.pf])
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Thash.insertMaybeNuDef t.c t.key) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hret0 : loc0.get? "_ret" = some (.bool false) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  have hidx0 : loc0.get? "_idx" = some (.u32 0) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, boolL, LocalDef.zeroed, Thash.bucketsL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 2) (Thash.insertMaybeNuDef t.c t.key).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    change execAt p (execStmt p (d + 1))
      (.seq (Amcc.Gen.set (lv "_ret") (bl true))
        (.seq (when (lnot (rf "row" (Thash.inF t.c)))
          (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key] ::
           Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx") ::
           call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]) ::
           [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
           , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
           , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
           , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
           , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
           , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]))
          (ret (rv "_ret")))) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hx1 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (lv "_ret") (bl true)) (m.toStore loc0) =
        .ok (m.toStore (loc0.set "_ret" (.bool true)), .normal) :=
      x_set_var (p := p) (c := execStmt p (d + 1)) hret0 rfl
    rw [hx1] at hex; simp only [bind, Except.bind] at hex
    generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hex
    have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
    have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
    have h1idx : loc1.get? "_idx" = some (.u32 0) := by rw [h1 _ (by decide)]; exact hidx0
    rw [execAt_seq'] at hex
    obtain ⟨⟨σw, outw⟩, hxw, hexRet⟩ := bindOk hex
    have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Thash.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq h1row hinl)
    simp only [when, Stmt.when, execAt, hflag, bind, Except.bind] at hxw
    change execAt p (execStmt p (d + 1))
      (.seq (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key])
        (.seq (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx"))
          (.seq (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]))
            (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
                 , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
                 , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
                 , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
                 , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
                 , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]))))
      (m.toStore loc1) = .ok (σw, outw) at hxw
    rw [execAt_seq'] at hxw
    obtain ⟨hkv, hhev, hhcall⟩ := (t.hashCodeU false hlkH).hash (m := m) (d + 1) h1row hkq
    have hx2 : execAt p (execStmt p (d + 1)) (callTo "_idx" (t.c.fn "Hash") [rf "row" t.key]) (m.toStore loc1) =
        .ok (m.toStore (loc1.set "_idx" (.u32 (g.kr.hash kq))), .normal) :=
      x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_idx") h1idx
        (args1 hhev) hhcall
    rw [hx2] at hxw; simp only [bind, Except.bind] at hxw
    generalize hl2 : loc1.set "_idx" (.u32 (g.kr.hash kq)) = loc2 at hxw
    have h2 : ∀ y, y ≠ "_idx" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2idx : loc2.get? "_idx" = some (.u32 (g.kr.hash kq)) := by rw [← hl2, Env.get?_set_self, h1idx]; rfl
    have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
    have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
    rw [execAt_seq'] at hxw
    obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
    have hx3 : execAt p (execStmt p (d + 1)) (Amcc.Gen.set (fx "row" (Thash.hashF t.c)) (rv "_idx")) (m.toStore loc2) =
        .ok ((wrP m q g.hv (.u32 (g.kr.hash kq))).toStore loc2, .normal) :=
      x_set_pq (p := p) (c := execStmt p (d + 1)) h2row hhv0 (ev_var h2idx)
    rw [hx3] at hxw; simp only [bind, Except.bind] at hxw
    generalize hm1 : wrP m q g.hv (.u32 (g.kr.hash kq)) = m1 at hxw
    have hqbk : ∀ b, rdP m o g.bE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb => by
      obtain ⟨vs, hvs, hpv⟩ := g.rep_blk hr hb
      exact fld_not_ptrarr hvs hpv (show (readMem m (fldPath q g.hv)).isSome by
        rw [show readMem m (fldPath q g.hv) = rdP m q g.hv from rfl, hhv0]; rfl)
    have hr1 : g.Rep m1 o rs := g.rep_frame hr (fun r hfp => by
      rw [← hm1]
      refine readMem_wrP_of ?_
      rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ThashC.fld_nov hSoq.symm (fun _ e => ?_)
        subst e; simp [ThashC.G.parFields] at hf
        rcases hf with h | h | h
        · exact hd.bE_hv h.symm
        · exact hd.bN_hv h.symm
        · exact hd.cnt_hv h.symm
      · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
      · rw [overlaps_symm]; exact ThashC.root_nov (hqbk b hb))
    have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
    have hbN1 : rdP m1 o g.bN = some (.u32 nb) := by
      rw [← hm1, ThashC.G.rdP_wrP_sep' hSoq.symm (fun _ e => hd.bN_hv e)]
      exact hbN
    have h1al : m1.al = m.al := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).1
    have h1ah : m1.ah = m.ah := by rw [← hm1]; exact (ThashC.G.wrP_al_ah m q g.hv _).2
    have h1nx : m1.next = m.next := by rw [← hm1]; exact wrP_next_eq m q g.hv _
    have hres := g.reserve_spec hv hlkR hlkA hown hr1 hfresh1 1 (by simp; omega) d
    rcases hres with ⟨_, _, _, _, hbad⟩ | ⟨m2, hcR, -, -, -, -, hsame⟩
    · exact absurd (hbad nb hbN1) (by simp; omega)
    have hm2 : m2 = m1 := hsame nb hbN1 (by simp; omega)
    rw [hm2] at hcR
    have hargsR : (t.c.args ++ [u32l 1]).mapM (evalExpr (m1.toStore loc2)) = .ok (argsV t.c o ++ [.u32 1]) := by
      unfold FieldCtx.args argsV
      cases t.c.glob with
      | none => exact mapM_evalExpr_cons (ev_var h2par) (mapM_evalExpr_cons rfl rfl)
      | some _ => exact mapM_evalExpr_cons rfl rfl
    rw [execAt_seq'] at hxw
    have hx4 : execAt p (execStmt p (d + 1)) (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])) (m1.toStore loc2) =
        .ok (m1.toStore loc2, .normal) := x_call_none hargsR hcR
    rw [hx4] at hxw; simp only [bind, Except.bind] at hxw
    have hnoTail : stmtNoAF (fun _ => false)
        (blk [ Amcc.Gen.set (lv "_idx") (.bin .band (rf "row" (Thash.hashF t.c)) (sub (t.c.rpf "buckets_n") (u32l 1)))
             , Amcc.Gen.set (lv "_b") (t.c.rpf "buckets_elems")
             , Amcc.Gen.set (fx "row" (Thash.nextF t.c)) (.rd (Thash.slot "_b" "_idx"))
             , Amcc.Gen.set (Thash.slot "_b" "_idx") (rv "row")
             , Amcc.Gen.set (fx "row" (Thash.inF t.c)) (bl true)
             , Amcc.Gen.set (t.c.pf "n") (add (t.c.rpf "n") (u32l 1)) ]) = true := by
      simp [blk, Stmt.block, Amcc.Gen.set, stmtNoAF]
    have hwa := execAt_noAF (fun _ _ h => by cases h) hnoTail hxw
    have hwa' : σw.al = m.al ∧ σw.ah = m.ah ∧ σw.next = m.next :=
      ⟨hwa.1.trans h1al, hwa.2.1.trans h1ah, hwa.2.2.trans h1nx⟩
    cases outw with
    | normal =>
      have hretNo : stmtNoAF (fun _ => false) (ret (rv "_ret")) = true := rfl
      have hra := execAt_noAF (fun _ _ h => by cases h) hretNo hexRet
      exact ⟨hra.1.trans hwa'.1, hra.2.1.trans hwa'.2.1, hra.2.2.trans hwa'.2.2⟩
    | ret _ => cases hexRet; exact hwa'

/-- When `Bheap` already has `len + 1 ≤ max`, `Insert` preserves `(al, ah, next)`. -/
theorem bheap_insert_noAF {t : BheapC.Bh}
    (hv : t.Valid)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m m' : Mem} {o q : Path} {rs : List Path} {r : Option Value} {d : Nat}
    (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    (hrdy : t.Ready m q) (hcap : rs.length + 3 < 2 ^ 29)
    {mx : UInt32} (hmX : rdP m o t.mX = some (.u32 mx)) (hroom : rs.length + 1 ≤ mx.toNat)
    (hc : callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', r)) :
    m'.al = m.al ∧ m'.ah = m.ah ∧ m'.next = m.next := by
  obtain ⟨hin, -, -⟩ := hrdy
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    obtain ⟨_, _, hnN, -⟩ := hr
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  let ls : List LocalDef := [u32L "_n", u32L "_ni", Bheap.arrL t.c "_a"]
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := ls)
    (body := [when (lnot (rf "row" (Bheap.inF t.c))) t.insSS])
    (by unfold BheapC.Bh.insSS FieldCtx.args; cases t.c.glob <;> rfl)
    (by
      intro ld hld
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  change buildFrame m (Bheap.insertDef t.c) (argsV t.c o ++ [.ptr q]) = _ at hfr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] ls = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, LocalDef.zeroed, Bheap.arrL]
  have hrow : loc0.get? "row" = some (.ptr q) := by
    rw [← hloc]; simp only [ls]; revert hown; unfold OwnerAt frameOfV
    cases t.c.glob <;> intro hh <;> (try subst hh) <;>
      simp [Env.get?, bp, nlv, initV, u32L, LocalDef.zeroed, Bheap.arrL]
  simp only [callAt, hlkI, hfr, bind, Except.bind] at hc
  cases hex : execStmt p (d + 1) (Bheap.insertDef t.c).body (m.toStore loc0) with
  | error _ => rw [hex] at hc; cases hc
  | ok res =>
    rw [hex] at hc
    obtain ⟨σf, outf⟩ := res
    have hmf : σf.toMem = m' := by
      cases outf <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hc; exact hc.1)
    rw [← hmf]
    have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Bheap.inF t.c))) = .ok (.bool true) :=
      ev_lnot (ev_pq hrow hin)
    change execAt p (execStmt p d) (when (lnot (rf "row" (Bheap.inF t.c))) t.insSS) (m.toStore loc0) =
      .ok (σf, outf) at hex
    simp only [when, Stmt.when, execAt, hguard, bind, Except.bind] at hex
    change execAt p (execStmt p d)
      (.seq (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1]))
        (blk [ Amcc.Gen.set (lv "_n") (t.c.rpf "n")
             , Amcc.Gen.set (t.c.pf "n") (add (rv "_n") (u32l 1))
             , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "row", rv "_n"])
             , Amcc.Gen.set (fx "row" (Bheap.idxF t.c)) (rv "_ni")
             , Amcc.Gen.set (fx "row" (Bheap.inF t.c)) (bl true)
             , Amcc.Gen.set (lv "_a") (t.c.rpf "elems")
             , Amcc.Gen.set (Bheap.at_ "_a" "_ni") (rv "row") ])) (m.toStore loc0) = .ok (σf, outf) at hex
    rw [execAt_seq'] at hex
    have hres := t.reserve_spec hv hlkR hown hr hfresh 1 (by omega) d
    rcases hres with ⟨_, _, _, _, hbad⟩ | ⟨m1, hcR, -, -, -, -, -, hsame⟩
    · exact absurd (hbad mx hmX) (by omega)
    have hm1 : m1 = m := hsame mx hmX (by omega)
    rw [hm1] at hcR
    have hargsR : (t.c.args ++ [u32l 1]).mapM (evalExpr (m.toStore loc0)) =
        .ok (argsV t.c o ++ [.u32 (UInt32.ofNat 1)]) := by
      unfold FieldCtx.args argsV
      cases t.c.glob with
      | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons rfl rfl)
      | some _ => exact mapM_evalExpr_cons rfl rfl
    have hxR : execAt p (execStmt p d) (call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])) (m.toStore loc0) =
        .ok (m.toStore loc0, .normal) := x_call_none hargsR hcR
    rw [hxR] at hex; simp only [bind, Except.bind] at hex
    have hnoTail : stmtNoAF (fun nm => nm == t.c.fn "Upheap")
        (blk [ Amcc.Gen.set (lv "_n") (t.c.rpf "n")
             , Amcc.Gen.set (t.c.pf "n") (add (rv "_n") (u32l 1))
             , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "row", rv "_n"])
             , Amcc.Gen.set (fx "row" (Bheap.idxF t.c)) (rv "_ni")
             , Amcc.Gen.set (fx "row" (Bheap.inF t.c)) (bl true)
             , Amcc.Gen.set (lv "_a") (t.c.rpf "elems")
             , Amcc.Gen.set (Bheap.at_ "_a" "_ni") (rv "row") ]) = true := by
      simp [blk, Stmt.block, callTo, Amcc.Gen.set, stmtNoAF]
    have hupNo : stmtNoAF (fun _ => false) (Bheap.upheapDef t.c t.key).body = true := by
      simp [Bheap.upheapDef, FieldCtx.fnP, blk, Stmt.block, ifte, loopW, Amcc.Gen.set, ret, stmtNoAF]
    exact execAt_noAF (okCall := fun nm => nm == t.c.fn "Upheap")
      (fun f fd hf hlk σ σ' out hx => by
        have heq : f = t.c.fn "Upheap" := eq_of_beq hf
        subst heq; rw [hlkU] at hlk; cases hlk
        cases d with
        | zero => exact execAt_noAF (fun _ _ h => by cases h) hupNo hx
        | succ _ => exact execAt_noAF (fun _ _ h => by cases h) hupNo hx)
      hnoTail hex

/-! ### Capability bundles for generic `VIx` and `Rbtree` operations -/

/-- Per-index proof bundle for generic `ixInsert`, `ixRemove`, and `ixN`. -/
structure IxOps (V : VSch p) (k : Fin V.ni) where
  insOp : Ident
  insHasRet : Bool
  insOp_eq : ∀ key, ((V.ix k).S key).insOp = insOp
  insRet_eq : ∀ key, ((V.ix k).S key).insRet = if insHasRet then some (.bool true) else none
  insNoAF : ∀ m db o b m' r d,
    V.Abs m db → V.Owner db k o → b ∈ V.allLive db (V.elem k) →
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

/-- Source of capacity for `ixCap`:
- `const c`: constant room (`Llist`, `Rbtree`);
- `field f`: direct `u32` owner field matching `(V.ix k).room m o` (`Bheap`, `Thash`, `ThashNu`);
- `halfField f`: `u32` owner field whose half (`f >> 1`) equals `(V.ix k).room m o` (`Ohash`). -/
inductive IxCapSource (V : VSch p) (k : Fin V.ni) where
  | const (c : Nat) (h : (V.ix k).roomC = some c)
  | field (f : Ident)
      (h : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
        rdP m o f = some (.u32 (UInt32.ofNat ((V.ix k).room m o))))
  | halfField (f : Ident)
      (h : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
        ∃ S : UInt32, rdP m o f = some (.u32 S) ∧ (V.ix k).room m o = S.toNat / 2)

/-- Build `IxCapSource.field` directly from `(V.ix k).roomF = some f` (e.g. `Bheap`). -/
def IxCapSource.ofRoomF {V : VSch p} {k : Fin V.ni} (f : Ident) (h : (V.ix k).roomF = some f) :
    IxCapSource V k :=
  .field f (fun key m o v hr => (V.ix k).roomRead key m o v f h hr)

/-- Capability bundle for hash key lookup `hashFind` (instantiated for `Ohash` and unique `Thash`). -/
structure HasHashFind (V : VSch p) (k : Fin V.ni) where
  kt : ScalarTy
  hkt : kt ≠ .bool
  cntField : Ident
  hcnt : (V.ix k).cntF = some cntField
  find_callAt : ∀ m db o key kv d,
    V.Abs m db → V.Owner db k o → RbtreeC.decKey kt (some kv) = some key →
    callAt p (d + 1) m ((V.ixc k).fn "Find") (argsV (V.ixc k) o.path ++ [kv]) =
      .ok (m, some (encR ((db.ix k o).find? (fun b => V.key db k (rowP b) == key))))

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

/-- Helper: `Rbtree.SepOn o.path (rowP b :: (db.ix k o).map rowP)` from `V.AbsF` + `V.NamesOk`. -/
private theorem sepOn_of_absF {m : Mem} {db : View.State V.np V.ni} {F : Fin V.np → Obj → List Nat}
    {k : Fin V.ni} {o : Obj} {b : Nat}
    (hN : V.NamesOk) (hAF : V.AbsF m db F) (hown : V.Owner db k o) (hb : b ∈ V.allLive db (V.elem k)) :
    Rbtree.SepOn o.path (rowP b :: (db.ix k o).map rowP) := by
  have hS : ∀ x, (x = o.path ∨ x ∈ rowP b :: (db.ix k o).map rowP) →
      x = o.path ∨ ∃ a ∈ V.allLive db (V.elem k), x = rowP a := by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨b, hb, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact Or.inr ⟨a, hAF.live k o a ha, rfl⟩
  intro x y hx hy
  rcases hS x hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hS y hy with rfl | ⟨c, hc, rfl⟩
  · exact Sep.refl _
  · exact V.owner_sep hN hAF hown hc
  · exact (V.owner_sep hN hAF hown ha).symm
  · exact sep_rowP a c

private theorem list_find?_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.find? f = l.find? g
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.find?_cons, h a (List.mem_cons_self ..)]
    cases g a with
    | false => exact list_find?_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))
    | true => rfl

/-- Any scalar type with `decKey kt (some (zval kt)) = some 0` is not `.bool`. -/
theorem kt_ne_bool_of_hkz {kt : ScalarTy} (hkz : RbtreeC.decKey kt (some (zval kt)) = some 0) :
    kt ≠ .bool := by
  intro h; subst h; simp [RbtreeC.decKey] at hkz

private theorem vix_eq_ohash_props {c0 : FieldCtx} {ix0 : VIx p c0} {t : OhashC.Oh}
    (hc : c0 = t.c) (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c))
    (hix : ix0 = hc ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    (∀ key, (ix0.S key).insOp = "InsertMaybe") ∧
    (∀ key, (ix0.S key).insRet = some (.bool true)) ∧
    (∀ key, (ix0.S key).uniqKey = some t.key) ∧
    (∀ key m o v, (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v) ∧
    (∀ key m q, ix0.RReady key m q → t.Ready m q) ∧
    (∀ key m o v q, (ix0.S key).Fit m o (ix0.tv key v) q ↔
      ∀ r ∈ v, RbtreeC.decKey t.kt (rdP m r t.key) ≠ RbtreeC.decKey t.kt (rdP m q t.key)) ∧
    ix0.cntF = some t.cnt ∧
    ix0.noGrow = false ∧
    ix0.kIns = 2 ∧
    (∀ m o, ix0.room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0) := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ _ _ => Iff.rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Build `IxOps` for any `Ohash` index whose `V.ix k` is `ohashV`. -/
def ixOps_ohash {k : Fin V.ni} {t : OhashC.Oh} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c))
    (hix : V.ix k = hc ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    IxOps V k :=
  let hpr := vix_eq_ohash_props hc hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD hix
  { insOp := "InsertMaybe"
    insHasRet := true
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun m db o b m' r d hA hown hlive hout hbound hcall => by
      obtain ⟨F, hAF⟩ := hA
      obtain ⟨hlen, _, hcapOf⟩ := okBoundB_sound V hbound
      have hcap : (db.ix k o).length + 1 ≤ db.cap k o := hcapOf hpr.2.2.2.2.2.2.2.1
      have hrep : t.Rep m o.path ((db.ix k o).map rowP) := hpr.2.2.2.1 _ _ _ _ (hAF.rep k o hown)
      have hrdy : t.Ready m (rowP b) := hpr.2.2.2.2.1 _ _ _ (hAF.ready k b hlive hout)
      have hsep := sepOn_of_absF V hN hAF hown hlive
      have hroomEq : (V.ix k).room m o.path = db.cap k o := hAF.room k o hown
      rw [hpr.2.2.2.2.2.2.2.2.2] at hroomEq
      have ⟨S, hsN⟩ : ∃ S, rdP m o.path t.sN = some (.u32 (UInt32.ofNat S)) := by
        obtain ⟨S, _, hsN, -⟩ := hrep; exact ⟨S, hsN⟩
      rw [hsN] at hroomEq; dsimp only at hroomEq
      have hq : rowP b ∉ (db.ix k o).map rowP := by
        intro hm; obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
        have hba : a = b := by injection heq with h1; injection h1
        exact hout o (hba ▸ ha)
      have hownAt : OwnerAt t.c o.path := hc ▸ V.ownerAt hN hown
      have hcall' : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o.path ++ [.ptr (rowP b)]) = .ok (m', r) := by
        rw [hpr.2.2.2.2.2.2.2.2.1] at hcall
        simpa only [hc] using hcall
      exact ohash_insert_noAF hv hz hlkI hlkH hlkR hlkA hownAt hrep hAF.fresh hq hrdy hsep
        (by simpa using hlen) hsN
        (by
          have hdiv : (db.ix k o).length + 1 ≤ (UInt32.ofNat S).toNat / 2 := hroomEq.symm ▸ hcap
          have hmul := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hdiv
          simp only [List.length_map]; omega)
        hcall'
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = t.c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact ohash_remove_noAF hlkD hcall
    fitSound := fitSound_of_uniqKey V hkf hkn hkv (fun db => hpr.2.2.1 (V.key db k))
      (fun m db o b => hpr.2.2.2.2.2.1 (V.key db k) m o.path ((db.ix k o).map rowP) (rowP b))
      (fun m db b hrdy => by
        obtain ⟨-, -, kv, hkv', hdq⟩ := hpr.2.2.2.2.1 _ _ _ hrdy
        rw [hkv']; exact hdq)
    cntField := t.cnt
    hcnt := hpr.2.2.2.2.2.2.1 }

/-- Build `HasHashFind` for any `Ohash` index. -/
def hasHashFind_ohash {k : Fin V.ni} {t : OhashC.Oh} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hkt : t.kt ≠ .bool)
    (hcnt : (V.ix k).cntF = some t.cnt)
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    HasHashFind V k where
  kt := t.kt
  hkt := hkt
  cntField := t.cnt
  hcnt := hcnt
  find_callAt m db o key kv d hA ho hdec := by
    rw [hc]
    have h1 := ohash_find_callAt hN ho d hc hR hkv hlkF hlkH hdec hA
    rw [h1]
    congr 4
    refine list_find?_congr fun b hb => ?_
    obtain ⟨F, hAF⟩ := hA
    have hrep := hR _ _ _ _ (hAF.rep k o ho)
    obtain ⟨-, -, -, -, -, hrows, -⟩ := hrep
    obtain ⟨-, kv', hkv', hd', -⟩ := hrows (rowP b) (List.mem_map_of_mem hb)
    have hrd : rdP m (rowP b) t.key = some (db.val (.row b) t.key) :=
      hAF.val (.row b) t.key ⟨V.elem k, hAF.live k o b hb, hkv⟩
    rw [hrd] at hkv'
    cases hkv'
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hd'
    have hnat : kb = natOfV (db.val (.row b) t.key) := decKey_eq_natOfV hkb
    have hkey : V.key db k (rowP b) = natOfV (db.val (.row b) t.key) := by
      simp [VSch.key, hkf, hkn]
    rw [hkb, hnat, ← hkey]
    simp

private theorem vix_eq_thash_props {c0 : FieldCtx} {ix0 : VIx p c0} {t : ThashC.Th}
    (hc : c0 = t.c) (hv : t.Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : ix0 = hc ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    (∀ key, (ix0.S key).insOp = "InsertMaybe") ∧
    (∀ key, (ix0.S key).insRet = some (.bool true)) ∧
    (∀ key, (ix0.S key).uniqKey = some t.key) ∧
    (∀ key m o v, (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v) ∧
    (∀ key m q, ix0.RReady key m q → t.Ready m q) ∧
    (∀ key m o v q, (ix0.S key).Fit m o (ix0.tv key v) q ↔
      ∀ r ∈ v, RbtreeC.decKey t.kt (rdP m r t.key) ≠ RbtreeC.decKey t.kt (rdP m q t.key)) ∧
    ix0.cntF = some t.cnt ∧
    ix0.noGrow = false ∧
    ix0.kIns = 2 ∧
    (∀ m o, ix0.room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0) := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ _ _ _ => Iff.rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Build `IxOps` for any unique chained `Thash` index whose `V.ix k` is `thashV`. -/
def ixOps_thash {k : Fin V.ni} {t : ThashC.Th} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hv : t.Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : V.ix k = hc ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    IxOps V k :=
  let hpr := vix_eq_thash_props hc hv hkz hlkI hlkH hlkR hlkA hlkF hlkD hix
  { insOp := "InsertMaybe"
    insHasRet := true
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun m db o b m' r d hA hown hlive hout hbound hcall => by
      obtain ⟨F, hAF⟩ := hA
      obtain ⟨hlen, _, hcapOf⟩ := okBoundB_sound V hbound
      have hcap : (db.ix k o).length + 1 ≤ db.cap k o := hcapOf hpr.2.2.2.2.2.2.2.1
      have hrep : t.Rep m o.path ((db.ix k o).map rowP) := hpr.2.2.2.1 _ _ _ _ (hAF.rep k o hown)
      have hrdy : t.Ready m (rowP b) := hpr.2.2.2.2.1 _ _ _ (hAF.ready k b hlive hout)
      have hsep := sepOn_of_absF V hN hAF hown hlive
      have hroomEq : (V.ix k).room m o.path = db.cap k o := hAF.room k o hown
      rw [hpr.2.2.2.2.2.2.2.2.2] at hroomEq
      have ⟨nb, hbN⟩ : ∃ nb, rdP m o.path t.bN = some (.u32 (UInt32.ofNat nb)) := by
        obtain ⟨nb, _, hbN, -⟩ := hrep; exact ⟨nb, hbN⟩
      rw [hbN] at hroomEq; dsimp only at hroomEq
      have hq : rowP b ∉ (db.ix k o).map rowP := by
        intro hm; obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
        have hba : a = b := by injection heq with h1; injection h1
        exact hout o (hba ▸ ha)
      have hownAt : OwnerAt t.c o.path := hc ▸ V.ownerAt hN hown
      have hcall' : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o.path ++ [.ptr (rowP b)]) = .ok (m', r) := by
        rw [hpr.2.2.2.2.2.2.2.2.1] at hcall
        simpa only [hc] using hcall
      exact thash_insert_noAF hv hlkI hlkH hlkR hlkA hownAt hrep hAF.fresh hq hrdy hsep
        (by simpa using hlen) hbN (by simp only [List.length_map]; omega) hcall'
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = t.c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact thash_remove_noAF hlkD hcall
    fitSound := fitSound_of_uniqKey V hkf hkn hkv (fun db => hpr.2.2.1 (V.key db k))
      (fun m db o b => hpr.2.2.2.2.2.1 (V.key db k) m o.path ((db.ix k o).map rowP) (rowP b))
      (fun m db b hrdy => by
        obtain ⟨-, -, -, kv, hkv', hdq⟩ := hpr.2.2.2.2.1 _ _ _ hrdy
        rw [hkv']; exact hdq)
    cntField := t.cnt
    hcnt := hpr.2.2.2.2.2.2.1 }

/-- Build `HasHashFind` for any unique chained `Thash` index. -/
def hasHashFind_thash {k : Fin V.ni} {t : ThashC.Th} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hkt : t.kt ≠ .bool)
    (hcnt : (V.ix k).cntF = some t.cnt)
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt)) :
    HasHashFind V k where
  kt := t.kt
  hkt := hkt
  cntField := t.cnt
  hcnt := hcnt
  find_callAt m db o key kv d hA ho hdec := by
    rw [hc]
    have h1 := thash_find_callAt hN ho d hc hR hkv hlkF hlkH hdec hA
    rw [h1]
    congr 4
    refine list_find?_congr fun b hb => ?_
    obtain ⟨F, hAF⟩ := hA
    have hrepG := t.rep_iff.mp (hR _ _ _ _ (hAF.rep k o ho))
    have hkeySome := t.toG.rep_key hrepG (rowP b) (List.mem_map_of_mem hb)
    have hrd : rdP m (rowP b) t.key = some (db.val (.row b) t.key) :=
      hAF.val (.row b) t.key ⟨V.elem k, hAF.live k o b hb, hkv⟩
    change (RbtreeC.decKey t.kt (rdP m (rowP b) t.key)).isSome = true at hkeySome
    rw [hrd] at hkeySome
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hkeySome
    have hnat : kb = natOfV (db.val (.row b) t.key) := decKey_eq_natOfV hkb
    have hkey : V.key db k (rowP b) = natOfV (db.val (.row b) t.key) := by
      simp [VSch.key, hkf, hkn]
    rw [hkb, hnat, ← hkey]
    simp

private theorem vix_eq_thashNu_props {c0 : FieldCtx} {ix0 : VIx p c0} {t : ThashC.Th}
    (hc : c0 = t.c) (hv : (t.toGU false).Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : ix0 = hc ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD) :
    (∀ key, (ix0.S key).insOp = "InsertMaybe") ∧
    (∀ key, (ix0.S key).insRet = some (.bool true)) ∧
    (∀ key, (ix0.S key).uniqKey = none) ∧
    (∀ key, (ix0.S key).getChk = false) ∧
    (∀ key m o v, (ix0.S key).Rep m o (ix0.tv key v) → (t.toGU false).Rep m o v) ∧
    (∀ key m q, ix0.RReady key m q → (t.toGU false).Ready m q) ∧
    ix0.cntF = some t.cnt ∧
    ix0.noGrow = false ∧
    ix0.kIns = 2 ∧
    (∀ m o, ix0.room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0) := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ h => h,
    rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Build `IxOps` for any non-unique chained `ThashNu` index whose `V.ix k` is `thashNuV`. -/
def ixOps_thashNu {k : Fin V.ni} {t : ThashC.Th} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hv : (t.toGU false).Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : V.ix k = hc ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD) :
    IxOps V k :=
  let hpr := vix_eq_thashNu_props hc hv hkz hlkI hlkH hlkR hlkA hlkD hix
  { insOp := "InsertMaybe"
    insHasRet := true
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun m db o b m' r d hA hown hlive hout hbound hcall => by
      obtain ⟨F, hAF⟩ := hA
      obtain ⟨hlen, _, hcapOf⟩ := okBoundB_sound V hbound
      have hcap : (db.ix k o).length + 1 ≤ db.cap k o := hcapOf hpr.2.2.2.2.2.2.2.1
      have hrep : (t.toGU false).Rep m o.path ((db.ix k o).map rowP) :=
        hpr.2.2.2.2.1 _ _ _ _ (hAF.rep k o hown)
      have hrdy : (t.toGU false).Ready m (rowP b) := hpr.2.2.2.2.2.1 _ _ _ (hAF.ready k b hlive hout)
      have hsep := sepOn_of_absF V hN hAF hown hlive
      have hroomEq : (V.ix k).room m o.path = db.cap k o := hAF.room k o hown
      rw [hpr.2.2.2.2.2.2.2.2.2] at hroomEq
      have ⟨nb, hbN⟩ : ∃ nb, rdP m o.path t.bN = some (.u32 (UInt32.ofNat nb)) := by
        obtain ⟨nb, _, hbN, -⟩ := hrep; exact ⟨nb, hbN⟩
      rw [hbN] at hroomEq; dsimp only at hroomEq
      have hq : rowP b ∉ (db.ix k o).map rowP := by
        intro hm; obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
        have hba : a = b := by injection heq with h1; injection h1
        exact hout o (hba ▸ ha)
      have hownAt : OwnerAt t.c o.path := hc ▸ V.ownerAt hN hown
      have hcall' : callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o.path ++ [.ptr (rowP b)]) = .ok (m', r) := by
        rw [hpr.2.2.2.2.2.2.2.2.1] at hcall
        simpa only [hc] using hcall
      exact thashNu_insert_noAF hv hlkI hlkH hlkR hlkA hownAt hrep hAF.fresh hq hrdy hsep
        (by simpa using hlen) hbN (by simp only [List.length_map]; omega) hcall'
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = t.c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact thash_remove_noAF hlkD hcall
    fitSound := fitSound_of_triv V (fun db => hpr.2.2.1 (V.key db k)) (fun db => hpr.2.2.2.1 (V.key db k))
    cntField := t.cnt
    hcnt := hpr.2.2.2.2.2.2.1 }

private theorem vix_eq_bheap_props {c0 : FieldCtx} {ix0 : VIx p c0} {t : BheapC.Bh}
    (hc : c0 = t.c) (hv : t.Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    (hix : ix0 = hc ▸ bheapV t p hv hkz hlkI hlkR hlkU hlkD hlkM) :
    (∀ key, (ix0.S key).insOp = "Insert") ∧
    (∀ key, (ix0.S key).insRet = none) ∧
    (∀ key, (ix0.S key).uniqKey = none) ∧
    (∀ key, (ix0.S key).getChk = false) ∧
    (∀ key m o v, (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v) ∧
    (∀ key m q, ix0.RReady key m q → t.Ready m q) ∧
    ix0.cntF = some t.nN ∧
    ix0.noGrow = false ∧
    ix0.kIns = 1 ∧
    (∀ m o, ix0.room m o = match rdP m o t.mX with | some (.u32 x) => x.toNat | _ => 0) := by
  subst hc; subst hix
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ h => h,
    rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Build `IxOps` for any `Bheap` index whose `V.ix k` is `bheapV`. -/
def ixOps_bheap {k : Fin V.ni} {t : BheapC.Bh} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hv : t.Valid) (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    (hix : V.ix k = hc ▸ bheapV t p hv hkz hlkI hlkR hlkU hlkD hlkM) :
    IxOps V k :=
  let hpr := vix_eq_bheap_props hc hv hkz hlkI hlkR hlkU hlkD hlkM hix
  { insOp := "Insert"
    insHasRet := false
    insOp_eq := hpr.1
    insRet_eq := hpr.2.1
    insNoAF := fun m db o b m' r d hA hown hlive hout hbound hcall => by
      obtain ⟨F, hAF⟩ := hA
      obtain ⟨hlen, _, hcapOf⟩ := okBoundB_sound V hbound
      have hcap : (db.ix k o).length + 1 ≤ db.cap k o := hcapOf hpr.2.2.2.2.2.2.2.1
      have hrep : t.Rep m o.path ((db.ix k o).map rowP) := hpr.2.2.2.2.1 _ _ _ _ (hAF.rep k o hown)
      have hrdy : t.Ready m (rowP b) := hpr.2.2.2.2.2.1 _ _ _ (hAF.ready k b hlive hout)
      have hroomEq : (V.ix k).room m o.path = db.cap k o := hAF.room k o hown
      rw [hpr.2.2.2.2.2.2.2.2.2] at hroomEq
      have ⟨mx, hmX⟩ : ∃ mx, rdP m o.path t.mX = some (.u32 (UInt32.ofNat mx)) := by
        obtain ⟨_, mx, _, hmX, -⟩ := hrep; exact ⟨mx, hmX⟩
      rw [hmX] at hroomEq; dsimp only at hroomEq
      have hownAt : OwnerAt t.c o.path := hc ▸ V.ownerAt hN hown
      have hcall' : callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o.path ++ [.ptr (rowP b)]) = .ok (m', r) := by
        rw [hpr.2.2.2.2.2.2.2.2.1] at hcall
        simpa only [hc] using hcall
      exact bheap_insert_noAF hv hlkI hlkR hlkU hownAt hrep hAF.fresh hrdy
        (by simpa using hlen) hmX (by simp only [List.length_map]; omega) hcall'
    remNoAF := fun _ _ _ _ _ _ _ _ _ hcall => by
      have hfn : (V.ixc k).fn "Remove" = t.c.fn "Remove" := congrArg (·.fn "Remove") hc
      rw [hfn] at hcall
      exact bheap_remove_noAF hlkM hlkU hlkD hcall
    fitSound := fitSound_of_triv V (fun db => hpr.2.2.1 (V.key db k)) (fun db => hpr.2.2.2.1 (V.key db k))
    cntField := t.nN
    hcnt := hpr.2.2.2.2.2.2.1 }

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
    (V.allLive db (V.elem k)).contains b &&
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
          hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt hown)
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
          hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt hown)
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
        hgl ho (by rfl) (ix_inl_readable V hAbs ops.hcnt hown)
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
      | .const c _     => .ret (some (.lit (.u64 (UInt64.ofNat c))))
      | .field f _     => .ret (some (.cast .u64 (.rd (ownFieldLVal V w f))))
      | .halfField f _ => .ret (some (.cast .u64 (.bin .shr (.rd (ownFieldLVal V w f)) (.lit (.u32 1))))) }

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
  | halfField f _ =>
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
      have hrd := hrf (V.key st.db k) m o.path _ (hAF.rep k o hown)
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
    | halfField f hhf =>
      obtain ⟨S, hrd, hrm⟩ := hhf (V.key st.db k) m o.path _ (hAF.rep k o hown)
      have hcapEq : st.db.cap k o = S.toNat / 2 := hroom.symm.trans hrm
      have hevRd := eval_ownFieldLVal V (instV := instV) (extraE := []) (extraInit := []) ho rfl hrd
      rw [List.append_nil] at hevRd
      have hshrToNat : (S >>> (1 : UInt32)).toNat = S.toNat / 2 := by
        rw [UInt32.toNat_shiftRight]
        change S.toNat >>> (1 % 32) = S.toNat / 2
        rw [Nat.mod_eq_of_lt (by decide), Nat.shiftRight_eq_div_pow]
      have hev : evalExpr (m.toStore baseLoc)
          (.cast .u64 (.bin .shr (.rd (ownFieldLVal V (V.own k) f)) (.lit (.u32 1)))) =
          .ok (.u64 (UInt64.ofNat (st.db.cap k o))) := by
        change (evalExpr _ (.bin .shr (.rd (ownFieldLVal V (V.own k) f)) (.lit (.u32 1))) >>= evalCast .u64) = _
        have hbin : evalExpr (m.toStore baseLoc)
            (.bin .shr (.rd (ownFieldLVal V (V.own k) f)) (.lit (.u32 1))) =
            .ok (.u32 (S >>> 1)) := by
          change (evalExpr _ (.rd (ownFieldLVal V (V.own k) f)) >>= fun v1 =>
            evalExpr _ (.lit (.u32 1)) >>= fun v2 => evalBin .shr v1 v2) = _
          rw [hevRd]
          simp only [evalExpr, evalBin, evalShr, bind, Except.bind]
          rfl
        rw [hbin]
        simp only [bind, Except.bind, evalCast]
        rw [u32_toUInt64_ofNat, hshrToNat, hcapEq]
      simp only [ixCap_run, ho, callAt, hlkS, hfr, List.append_nil, bind, Except.bind]
      have hbody : (ixCapShim V instTy k (.halfField f hhf)).body =
          .ret (some (.cast .u64 (.bin .shr (.rd (ownFieldLVal V (V.own k) f)) (.lit (.u32 1))))) := rfl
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
    hgl ho rfl (ix_inl_readable V hA hcnt hown)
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
    (extraInit := [("_r", .null)]) hgl ho (by rfl) (ix_inl_readable V hA hcnt hown)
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

/-! ## 7. Operation 25: `hashFind` (`Ohash` / unique `Thash` key lookup) -/

section HashFind

variable {p : Program} (V : VSch p)

def hashFindShimName (k : Fin V.ni) : Ident := s!"gs_{(V.ixc k).fn "Find"}"

def hashFindShim (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) : FunDef :=
  rbKeySearchShim V instTy k kt (hashFindShimName V k) "Find"

theorem hashFindShim_c17Ok (instTy : Ty) (k : Fin V.ni) (kt : ScalarTy) :
    shimC17Ok (hashFindShim V instTy k kt) = true :=
  rbKeySearchShim_c17Ok V instTy k kt _ _

def hashFind_pre (k : Fin V.ni) (kt : ScalarTy) (db : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) : Bool :=
  match ownObj V (V.own k) oa with
  | some o => isOwnerB V db (V.own k) o && fitsScalarB kt key
  | none   => false

def hashFind_run (k : Fin V.ni) (st : GState V) (oa : OwnArg) (key : Nat) : Option Nat :=
  match ownObj V (V.own k) oa with
  | some o => (st.db.ix k o).find? (fun b => V.key st.db k (rowP b) == key)
  | none   => none

def hashFind_spec (k : Fin V.ni) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (key : Nat) (res : Option Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (V.own k) oa = some o ∧
    res = (db.ix k o).find? (fun b => V.key db k (rowP b) == key)

def hashFind_fp : Slot V → Prop := fun _ => False

theorem hashFind_spec_holds (k : Fin V.ni) (kt : ScalarTy) (st : GState V) {oa : OwnArg} {key : Nat}
    (hpre : hashFind_pre V k kt st.db oa key = true) :
    hashFind_spec V k st.db st.db oa key (hashFind_run V k st oa key) := by
  unfold hashFind_pre at hpre; unfold hashFind_run hashFind_spec
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem hashFind_frame (st : GState V) : SameOutside V (hashFind_fp V) st st := SameOutside.refl _ _

theorem hashFind_shim_callAt {q : Program} {instTy : Ty}
    {k : Fin V.ni} (hh : HasHashFind V k) {m : Mem} {st : GState V}
    {oa : OwnArg} {key : Nat} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m st)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hlkS : lookupFun q (hashFindShimName V k) = .ok (hashFindShim V instTy k hh.kt))
    (hpre : hashFind_pre V k hh.kt st.db oa key = true) (d : Nat) :
    callAt q (d + 2) m (hashFindShimName V k)
        (instV :: ownArgVals V (V.own k) oa ++ [.u64 (UInt64.ofNat key)]) =
      .ok (m, some (encR (hashFind_run V k st oa key))) := by
  unfold hashFind_pre at hpre
  cases ho : ownObj V (V.own k) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff] at hpre
    obtain ⟨hok, hfit⟩ := hpre
    have hown : V.Owner st.db k o := (owner_eq_ownerK V st.db k o).mpr hok
    simp only [hashFind_run, ho]
    exact rbKeySearchShim_callAt V hE hA.1 hh.hcnt hgl hh.hkt hfit ho hown hlkS fun kv hdec =>
      hh.find_callAt m st.db o key kv d hA.1 hown hdec

end HashFind

end Amcc.View.GStore
