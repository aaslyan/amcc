import VLang.AmccStore
import Generated.ExchangeStore
import Amcc.Gen.C17Safety
import Amcc.Alloc

/-!
# Second End-to-End Generic-Store VLang Client on `exchange.ssim`

Exercises a row-owned `Tpool` (`Partition.order`, owned by a `Partition` row) end to end
using the auto-generated `Generated.ExchangeStore` (`storeCfg`, `storeProofs`, `storeProg_wf`,
`storeProg_c17Ok`, and named pool, field, and index aliases — zero hand-written store boilerplate):

1. **`orderLifecycleFn` (`order_lifecycle`)** — given a live `Partition`, `Book`, `Level`, and
   fresh order id `oid`:
   - allocates a fresh `Order` from `part`'s row-owned pool `Partition.order` (`poolAllocMaybe p_Order`),
     returning `false` if allocation is refused;
   - writes `Order.id := oid` (`fieldSet f_Order_id`);
   - inserts the `Order` into `Book.ind_order` (`Thash`, `ixInsert i_Book_ind_order`) and into
     `Level.zd_order` (`Llist`, `ixInsert i_Level_zd_order`);
   - removes the `Order` from `Level.zd_order` (`ixRemove i_Level_zd_order`) and from
     `Book.ind_order` (`ixRemove i_Book_ind_order`);
   - deletes the `Order` back to `part`'s row-owned pool (`poolDelete p_Order`) and returns `true`.
2. **`order_lifecycle_spec`** — pure VLang-level functional contract on `Amcc.View.State`,
   proved solely from `VLang.Store.law` and `amccStore_dbInv`:
   - on refusal (`false`), the abstract state is unchanged (`db' = db`);
   - on grant (`true`), a fresh row `b` (`∀ t', b ∉ view.allLive db t'`) was allocated from
     `part`'s `Partition.order`, indexed in `Book.ind_order` and `Level.zd_order`, removed from
     both, and returned to `part`'s free list, restoring `db'.live = db.live` and `db'.ix = db.ix`,
     placing `b` at the head of `part`'s `Partition.order` free list, and framing every other
     partition's pools, every other row's fields, all index capacities, and all `Tary`s.
3. **`order_lifecycle_c17`** — compiles `clientProg` to CSubset, links it onto
   `storeProg view storeCfg`, proves `wf`, `C17Ok`, and `PrintableOkFast (normPrint linkedProg)`
   in the Lean kernel, and transfers `order_lifecycle_spec` to the printed ISO C17 program
   (`CSem.CCallFun`) via `compile_correct_c17_normPrint`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace VLang.ExchangeStoreClient

open Amcc.Logic Amcc.View Amcc.View.GStore VLang VLang.Compile VLang.AmccStore
  Generated.exchange Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof
  Codegen.CStart Codegen.FastCheck

/-! ## 1. Generated Store Aliases (`Generated.ExchangeStore`) -/

abbrev ESig := amccSig view storeCfg

def op_allocOrder    : ESig.Op := .poolAllocMaybe p_Order
def op_delOrder      : ESig.Op := .poolDelete p_Order
def op_setOrderId    : ESig.Op := .fieldSet f_Order_id
def op_insBookOrder  : ESig.Op := .ixInsert i_Book_ind_order
def op_remBookOrder  : ESig.Op := .ixRemove i_Book_ind_order
def op_insLvlOrder   : ESig.Op := .ixInsert i_Level_zd_order
def op_remLvlOrder   : ESig.Op := .ixRemove i_Level_zd_order
def op_setCallCursor : ESig.Op := .fieldSet f_Partition_call_cursor
def op_getCallCursor : ESig.Op := .fieldGet f_Partition_call_cursor
def op_setSideMask   : ESig.Op := .fieldSet f_Book_side_mask
def op_getSideMask   : ESig.Op := .fieldGet f_Book_side_mask

/-! ## 2. VLang Clients (`order_lifecycle` & `subobj_roundtrip`) -/

/-- VLang function `order_lifecycle`:
1. Allocates a fresh `Order` from `part`'s row-owned pool `Partition.order` (returns `false` if refused).
2. Sets `Order.id := oid`.
3. Inserts `ord` into `Book.ind_order` and `Level.zd_order`.
4. Removes `ord` from `Level.zd_order` and `Book.ind_order`.
5. Deletes `ord` back to `part`'s `Partition.order` pool and returns `true`. -/
def orderLifecycleFn : VLang.FunDef ESig where
  name   := "order_lifecycle"
  params := [("part", .h p_Partition), ("book", .h p_Book), ("lvl", .h p_Level), ("oid", .int)]
  locals := [("ord", .h p_Order)]
  ret    := .bool
  body   := VLang.Stmt.block [
    .op (some "ord") op_allocOrder [.var "part"],
    .ite (.isNull (.var "ord")) (.ret (.blit false)) .skip,
    .op none op_setOrderId [.var "ord", .var "oid"],
    .op none op_insBookOrder [.var "book", .var "ord"],
    .op none op_insLvlOrder [.var "lvl", .var "ord"],
    .op none op_remLvlOrder [.var "lvl", .var "ord"],
    .op none op_remBookOrder [.var "book", .var "ord"],
    .op none op_delOrder [.var "part", .var "ord"],
    .ret (.blit true)
  ]

/-- VLang function `subobj_roundtrip`:
writes and reads back two sub-object fields on live rows of `exchange.ssim`:
- `Partition.call.cursor` (embedded struct chain `.sub p_Partition "call" []`), and
- `Book.side[1].mask` (inline array element `.inl p_Book "side" 2` at index `1`). -/
def subobjRoundtripFn : VLang.FunDef ESig where
  name   := "subobj_roundtrip"
  params := [("part", .h p_Partition), ("book", .h p_Book), ("cur", .int), ("msk", .int)]
  locals := [("c", .int), ("m", .int)]
  ret    := .bool
  body   := VLang.Stmt.block [
    .op none op_setCallCursor [.var "part", .var "cur"],
    .op none op_setSideMask [.var "book", .lit 1, .var "msk"],
    .op (some "c") op_getCallCursor [.var "part"],
    .op (some "m") op_getSideMask [.var "book", .lit 1],
    .ret (.bin .and (.bin .eq (.var "c") (.var "cur")) (.bin .eq (.var "m") (.var "msk")))
  ]

def clientProg : VLang.Program ESig := ⟨[orderLifecycleFn, subobjRoundtripFn]⟩

/-! ## 3. Pure VLang-Level Abstract-State Specification -/

/-- Postcondition of `order_lifecycle` purely on `Amcc.View.State`. -/
def OrderLifecyclePost (db : Amcc.View.State view.np view.ni) (part : Nat)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  -- Refusal: Partition.order allocation refused; abstract state completely unchanged.
  (v = .bool false ∧ db' = db) ∨
  -- Grant: fresh Order allocated from part's pool, indexed in Book.ind_order & Level.zd_order,
  -- removed from both, and deleted back to part's pool.
  (v = .bool true ∧
    ∃ b, (∀ t', b ∉ view.allLive db t') ∧
      db'.live = db.live ∧
      b ∉ db'.live p_Order (.row part) ∧
      db'.free p_Order (.row part) = b :: (db.free p_Order (.row part)).tail ∧
      db'.ix = db.ix ∧
      (∀ t' o', (t' ≠ p_Order ∨ o' ≠ .row part) → db'.free t' o' = db.free t' o') ∧
      (∀ k o, ¬ OfRow b o → db'.cap k o = db.cap k o ∧ db'.iblk k o = db.iblk k o) ∧
      (∀ c o, ¬ OfRow b o →
        db'.ary c o = db.ary c o ∧ db'.ablk c o = db.ablk c o ∧ db'.amax c o = db.amax c o) ∧
      (∀ o f, ¬ OfRow b o → db'.val o f = db.val o f ∧ db'.sval o f = db.sval o f))

private theorem poolOwn_Partition : view.poolOwn p_Partition = .root := rfl
private theorem poolOwn_Order : view.poolOwn p_Order = .rows p_Partition := rfl
private theorem poolOwn_Book : view.poolOwn p_Book = .rows p_Partition := rfl
private theorem poolOwn_Level : view.poolOwn p_Level = .rows p_Partition := rfl
private theorem poolDelOk_Order : storeCfg.poolDelOk p_Order = true := rfl
private theorem getField_Order_id :
    storeCfg.getField f_Order_id = (.rows p_Order, "id", .scalar .u64) := rfl
private theorem getField_Partition_call_cursor :
    storeCfg.getField f_Partition_call_cursor = (.sub p_Partition "call" [], "cursor", .scalar .u64) := rfl
private theorem getField_Book_side_mask :
    storeCfg.getField f_Book_side_mask = (.inl p_Book "side" 2, "mask", .scalar .u64) := rfl
private theorem ixMeta_Book_ind_order :
    storeCfg.ixMeta i_Book_ind_order = some (IxMeta.thash th_Book_ind_order) := rfl
private theorem ixMeta_Level_zd_order :
    storeCfg.ixMeta i_Level_zd_order = some (IxMeta.llist ctx_Level_zd_order) := rfl
private theorem own_Book_ind_order : view.own i_Book_ind_order = .rows p_Book := rfl
private theorem elem_Book_ind_order : view.elem i_Book_ind_order = p_Order := rfl
private theorem own_Level_zd_order : view.own i_Level_zd_order = .rows p_Level := rfl
private theorem elem_Level_zd_order : view.elem i_Level_zd_order = p_Order := rfl

private theorem notInIxB_of_forall {db : Amcc.View.State view.np view.ni} {k : Fin view.ni} {b : Nat}
    (h : ∀ o, b ∉ db.ix k o) :
    notInIxB view db k b = true := by
  simp only [notInIxB, List.all_eq_true, Bool.not_eq_true']
  intro o _
  cases hc : (db.ix k o).contains b with
  | false => rfl
  | true => exact False.elim (h o (List.contains_iff_mem.mp hc))

private theorem notInAnyIxB_of_forall {db : Amcc.View.State view.np view.ni} {b : Nat}
    (h : ∀ k o, b ∉ db.ix k o) :
    notInAnyIxB view db b = true := by
  simp only [notInAnyIxB, List.all_eq_true]
  intro k _
  exact notInIxB_of_forall (h k)

private theorem writeKeyOkB_of_not_in_any {db : Amcc.View.State view.np view.ni} {f : CSubset.Ident}
    {b : Nat} (h : ∀ k o, b ∉ db.ix k o) :
    writeKeyOkB view db f b = true := by
  simp only [writeKeyOkB, List.all_eq_true, Bool.or_eq_true]
  intro k _
  exact Or.inr (notInIxB_of_forall (h k))

private theorem ownedObjsOfRow_nil_of_parent_ne {t : Fin view.np} {b : Nat} {w : Own view.np}
    (h : w.parentPool ≠ some t) :
    ownedObjsOfRow view t b w = [] := by
  cases w with
  | root | rootInl _ _ | rootSub _ _ => rfl
  | rows t' | inl t' _ _ | sub t' _ _ =>
    have hne : t' ≠ t := fun he => h (by simp [Own.parentPool, he])
    simp [ownedObjsOfRow, hne]

private theorem ownedPoolsEmptyB_Order (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedPoolsEmptyB view db p_Order b = true := by
  have hall : (List.finRange view.np).all
      (fun t' => (view.poolOwn t').parentPool != some p_Order) = true := by decide
  simp only [ownedPoolsEmptyB, List.all_eq_true]
  intro t' ht'
  have hne : (view.poolOwn t').parentPool ≠ some p_Order := by
    have := List.all_eq_true.mp hall t' ht'
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem ownedIxsEmptyB_Order (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsEmptyB view db p_Order b = true := by
  have hall : (List.finRange view.ni).all
      (fun k => (view.own k).parentPool != some p_Order) = true := by decide
  simp only [ownedIxsEmptyB, List.all_eq_true]
  intro k hk
  have hne : (view.own k).parentPool ≠ some p_Order := by
    have := List.all_eq_true.mp hall k hk
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem ownedIxsUnallocB_Order (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsUnallocB view db p_Order b = true := by
  have hall : (List.finRange view.ni).all
      (fun k => (view.own k).parentPool != some p_Order) = true := by decide
  simp only [ownedIxsUnallocB, List.all_eq_true]
  intro k hk
  have hne : (view.own k).parentPool ≠ some p_Order := by
    have := List.all_eq_true.mp hall k hk
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem ownedTarysUnallocB_Order (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedTarysUnallocB view db p_Order b = true := by
  have hall : view.tarys.all (fun cw => cw.2.parentPool != some p_Order) = true := by decide
  simp only [ownedTarysUnallocB, List.all_eq_true]
  intro cw hcw
  have hne : cw.2.parentPool ≠ some p_Order := by
    have := List.all_eq_true.mp hall cw hcw
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem list_erase_append_self : ∀ {xs : List Nat} {b : Nat}, b ∉ xs → (xs ++ [b]).erase b = xs
  | [], _, _ => by simp
  | x :: xs, b, h => by
    have hne : x ≠ b := fun he => h (by simp [he])
    have hmem : b ∉ xs := fun hm => h (by simp [hm])
    simp [hne, list_erase_append_self hmem]

private theorem setIx_cap_eq (db : Amcc.View.State view.np view.ni) (k : Fin view.ni) (o : Obj)
    (l : List Nat) (k' : Fin view.ni) (o' : Obj) :
    (db.setIx k o l).cap k' o' = db.cap k' o' := by
  simp only [State.setIx, State.setIxC]
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; rfl
  · rfl

private theorem allLive_allocAt_Order_other {db : Amcc.View.State view.np view.ni}
    {part b : Nat} {t : Fin view.np}
    (ht : t = p_Book ∨ t = p_Level) :
    view.allLive (view.allocAt db p_Order (.row part) b) t = view.allLive db t := by
  rcases ht with rfl | rfl <;>
    simp [VSch.allLive, VSch.allLiveFuel, VSch.allocAt, view, p_Book, p_Level, p_Order]

private theorem runOp_ok {s s' : WfState view} {op : ESig.Op}
    {vs : List (VLang.Val (Fin view.np))} {res : Option (VLang.Val (Fin view.np))}
    (htm : VLang.typesMatch (ESig.args op) vs = .ok ())
    (hpre : Store.pre (G := ESig) (S := WfState view) s.view op vs = true)
    (hrun : Store.run (G := ESig) s op vs = (s', res))
    (hrty : match ESig.res op, res with
      | none, none => True | some t, some v => v.ty = t | _, _ => False) :
    VLang.runOp (G := ESig) s op vs = .ok (s', res) := by
  have hpre' : Store.pre (Store.view (G := ESig) s) op vs = true := hpre
  have h1 : (run view storeCfg s op (vs.map toGVal)).1 = s' := congrArg Prod.fst hrun
  have h2 : (run view storeCfg s op (vs.map toGVal)).2.map ofGVal = res := congrArg Prod.snd hrun
  simp only [VLang.runOp, htm, bind, Except.bind, hpre', ↓reduceIte, h1, h2]
  cases hrt : ESig.res op <;> cases res <;> simp_all

/-- **Pure VLang-level functional correctness of `order_lifecycle`** on `amccStore view storeCfg`.
Proved strictly through `VLang.Store.law` and `amccStore_dbInv` — no C memory or allocator reasoning. -/
theorem order_lifecycle_spec (s : WfState view) (part bk lv oid : Nat)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ view.allLive s.view p_Book)
    (hlv : lv ∈ view.allLive s.view p_Level)
    (hbk_room : (s.view.ix i_Book_ind_order (.row bk)).length + 3 < 2 ^ 29)
    (hbk_cap : (s.view.ix i_Book_ind_order (.row bk)).length + 1 ≤ s.view.cap i_Book_ind_order (.row bk))
    (hlv_room : (s.view.ix i_Level_zd_order (.row lv)).length + 3 < 2 ^ 29)
    (hoid : oid < 2 ^ 64)
    (huniq : ∀ r ∈ s.view.ix i_Book_ind_order (.row bk),
      view.key s.view i_Book_ind_order (Amcc.Gen.Tpool.rowP r) ≠ oid) :
    ∃ v s',
      VLang.runEntry clientProg 20 "order_lifecycle"
        [.h p_Partition (some part), .h p_Book (some bk), .h p_Level (some lv), .int oid] s =
        .ok (v, s') ∧
      OrderLifecyclePost s.view part v s'.view := by
  have hInv0 : DbInv view s.view := amccStore_dbInv view storeCfg s
  -- Step 1: poolAllocMaybe p_Order [part]
  have hpre1 : Store.pre (G := ESig) (S := WfState view) s.view op_allocOrder
      [.h p_Partition (some part)] = true := by
    simp [Store.pre, GStore.pre, op_allocOrder, storeCfg, poolOwn_Order, toGVal,
      parseOwnArg, poolAllocMaybe_pre, ownObj, isOwnerB,
      show view.allLive s.view p_Partition = s.view.live p_Partition (.glob view.g) from rfl, hpart]
  have hlaw1 := Store.law (G := ESig) s op_allocOrder [.h p_Partition (some part)] hpre1
  cases hr1 : Store.run (G := ESig) s op_allocOrder [.h p_Partition (some part)] with
  | mk s1 res1 =>
    rw [hr1] at hlaw1; dsimp only [Store.view, amccStore] at hlaw1
    obtain ⟨oa1, mb, hoa1, hres1_eq, hspec1⟩ := hlaw1
    simp only [List.map_cons, List.map_nil, toGVal, poolOwn_Order, parseOwnArg,
      beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hoa1
    subst hoa1
    obtain ⟨po1, hpo1, hspec1⟩ := hspec1
    simp only [poolOwn_Order, ownObj, Option.some.injEq] at hpo1
    subst hpo1
    cases hres1 : res1 with
    | none => rw [hres1] at hres1_eq; cases hres1_eq
    | some v1 =>
      rw [hres1] at hres1_eq
      have hv1 : v1 = .h p_Order mb := by
        cases v1 with
        | int _ | bool _ => simp [toGVal] at hres1_eq
        | h t' mb' =>
          simp only [Option.map_some, toGVal, Option.some.injEq, GVal.h.injEq] at hres1_eq
          obtain ⟨rfl, rfl⟩ := hres1_eq; rfl
      subst hv1
      have hrunOp1 : VLang.runOp (G := ESig) s op_allocOrder [.h p_Partition (some part)] =
          .ok (s1, some (.h p_Order mb)) :=
        runOp_ok rfl hpre1 (hres1 ▸ hr1) rfl
      cases mb with
      | none =>
        obtain ⟨hs1_eq, _⟩ := hspec1
        refine ⟨.bool false, s1, ?_, Or.inl ⟨rfl, hs1_eq⟩⟩
        simp [VLang.runEntry, clientProg, VLang.lookupFun, orderLifecycleFn, VLang.bindParams,
          Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt, VLang.evalExpr, VLang.lookupVar,
          hrunOp1, VLang.bindResult, VLang.setVar, VLang.asBool, bind, Except.bind,
          Functor.map, Except.map]
      | some b =>
        obtain ⟨hfresh, hs1_eq⟩ := hspec1
        have hInv1 : DbInv view s1.view := amccStore_dbInv view storeCfg s1
        have hb_live1 : b ∈ s1.view.live p_Order (.row part) := by
          rw [hs1_eq]; simp [VSch.allocAt]
        have hb_all1 : b ∈ view.allLive s1.view p_Order :=
          hInv1.mem_allLive_of_live view hb_live1
        have hpart_live1 : part ∈ s1.view.live p_Partition (.glob view.g) := by
          rw [hs1_eq]; simp [VSch.allocAt, show p_Partition ≠ p_Order by decide, hpart]
        have hbk_all1 : bk ∈ view.allLive s1.view p_Book := by
          rw [hs1_eq, allLive_allocAt_Order_other (Or.inl rfl)]; exact hbk
        have hlv_all1 : lv ∈ view.allLive s1.view p_Level := by
          rw [hs1_eq, allLive_allocAt_Order_other (Or.inr rfl)]; exact hlv
        have hs1_ix : s1.view.ix = s.view.ix := by rw [hs1_eq]; rfl
        have hb_not_ix1 : ∀ k o, b ∉ s1.view.ix k o := by
          intro k o hmem; rw [hs1_ix] at hmem
          exact hfresh (view.elem k) (hInv0.ixLive k o b hmem)
        -- Step 2: fieldSet f_Order_id [ord, oid]
        have hpre2 : Store.pre (G := ESig) (S := WfState view) s1.view op_setOrderId
            [.h p_Order (some b), .int oid] = true := by
          have hhf : tgtHasFieldB view (.rows p_Order) "id" = true := by decide
          have hkw : keyWriteScalarAtB view p_Order .u64 "id" = true := by decide
          have hwk : writeKeyOkB view s1.view "id" b = true :=
            writeKeyOkB_of_not_in_any hb_not_ix1
          simp [Store.pre, GStore.pre, op_setOrderId, getField_Order_id, toGVal,
            parseOwnArg, GVal.toFVal, fieldSet_pre, hhf, ownObj, isOwnerB, hb_all1, fitsFTB, hoid,
            hkw, hwk]
        have hlaw2 := Store.law (G := ESig) s1 op_setOrderId [.h p_Order (some b), .int oid] hpre2
        cases hr2 : Store.run (G := ESig) s1 op_setOrderId [.h p_Order (some b), .int oid] with
        | mk s2 res2 =>
          rw [hr2] at hlaw2
          dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setOrderId] at hlaw2
          rw [getField_Order_id] at hlaw2; dsimp only at hlaw2
          obtain ⟨hres2_none, arg2, gv2, fv2, harg2, hgv2, hspec2⟩ := hlaw2
          have hres2 : res2 = none := by cases res2 <;> simp at hres2_none ⊢
          simp only [List.map_cons, List.map_nil, toGVal, parseOwnArg, beq_self_eq_true,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at harg2
          obtain ⟨rfl, rfl⟩ := harg2
          simp only [GVal.toFVal, Option.some.injEq] at hgv2; subst hgv2
          obtain ⟨o2, v2, ho2, hv2, hs2_eq⟩ := hspec2
          simp only [ownObj, Option.some.injEq] at ho2; subst ho2
          simp only [encFieldVal, Option.some.injEq] at hv2; subst hv2
          have hrunOp2 : VLang.runOp (G := ESig) s1 op_setOrderId [.h p_Order (some b), .int oid] =
              .ok (s2, none) :=
            runOp_ok rfl hpre2 (hres2 ▸ hr2) trivial
          have hs2_live : s2.view.live = s1.view.live := by rw [hs2_eq]; rfl
          have hs2_ix : s2.view.ix = s.view.ix := by rw [hs2_eq]; exact hs1_ix
          have hs2_cap : s2.view.cap i_Book_ind_order (.row bk) = s.view.cap i_Book_ind_order (.row bk) := by
            have hbk_ne : bk ≠ b := fun h => hfresh p_Book (h ▸ hbk)
            rw [hs2_eq]; simp [State.setVal, hs1_eq, VSch.allocAt, hbk_ne]
          have hbk_all2 : bk ∈ view.allLive s2.view p_Book := by
            simpa [VSch.allLive, hs2_live] using hbk_all1
          have hb_all2 : b ∈ view.allLive s2.view p_Order := by
            simpa [VSch.allLive, hs2_live] using hb_all1
          -- Step 3: ixInsert i_Book_ind_order [book, ord]
          have hpre3 : Store.pre (G := ESig) (S := WfState view) s2.view op_insBookOrder
              [.h p_Book (some bk), .h p_Order (some b)] = true := by
            have hni : notInIxB view s2.view i_Book_ind_order b = true :=
              notInIxB_of_forall fun o => by
                rw [hs2_ix]; exact fun hm => hfresh p_Order (hInv0.ixLive i_Book_ind_order o b hm)
            have hfit : fitB view s2.view i_Book_ind_order (.row bk) b = true := by
              have huniqK : (view.spec s2.view i_Book_ind_order).uniqKey = some "id" := rfl
              have hstrK : (view.ix i_Book_ind_order).strKey = none := rfl
              simp only [fitB, huniqK, hstrK, Option.isNone_some, Option.isSome_some,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne]
              intro r hr
              rw [hs2_ix] at hr
              have hrb : r ≠ b := fun h => hfresh p_Order (h ▸ hInv0.ixLive i_Book_ind_order (.row bk) r hr)
              have hkb : view.key s2.view i_Book_ind_order (Amcc.Gen.Tpool.rowP b) = oid := by
                simp [VSch.key, i_Book_ind_order, view, hs2_eq, State.setVal, Amcc.View.natOfV]
                exact hoid
              have hkr : view.key s2.view i_Book_ind_order (Amcc.Gen.Tpool.rowP r) =
                  view.key s.view i_Book_ind_order (Amcc.Gen.Tpool.rowP r) := by
                have hne : Obj.row r ≠ .row b := fun h => hrb (Obj.row.inj h)
                have hno : ¬ OfRow b (.row r) := fun h => hrb h
                have hval : s2.view.val (.row r) "id" = s.view.val (.row r) "id" := by
                  rw [hs2_eq]; simp only [State.setVal, hne, false_and, ↓reduceIte, hs1_eq]
                  exact val_alloc_other hno "id"
                simp [VSch.key, i_Book_ind_order, view, hval]
              rw [hkb, hkr]
              exact huniq r hr
            simp [Store.pre, GStore.pre, op_insBookOrder, ixMeta_Book_ind_order,
              own_Book_ind_order, elem_Book_ind_order, toGVal, parseOwnArg, parseHandleVal,
              ixInsert_pre, ownObj, isOwnerB, hbk_all2, hb_all2, hni, okBoundB, hs2_ix, hs2_cap,
              hbk_room, hbk_cap, hfit]
          have hlaw3 := Store.law (G := ESig) s2 op_insBookOrder
            [.h p_Book (some bk), .h p_Order (some b)] hpre3
          cases hr3 : Store.run (G := ESig) s2 op_insBookOrder
              [.h p_Book (some bk), .h p_Order (some b)] with
          | mk s3 res3 =>
            rw [hr3] at hlaw3; dsimp only [Store.view, amccStore] at hlaw3
            obtain ⟨hres3_none, oa3, vb3, mb3, hoa3, hvb3, hspec3⟩ := hlaw3
            have hres3 : res3 = none := by cases res3 <;> simp at hres3_none ⊢
            simp only [List.map_cons, List.map_nil, toGVal, own_Book_ind_order, parseOwnArg,
              beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
              and_true] at hoa3
            obtain ⟨rfl, rfl⟩ := hoa3
            simp only [elem_Book_ind_order, parseHandleVal, beq_self_eq_true, ↓reduceIte,
              Option.some.injEq] at hvb3
            subst hvb3
            obtain ⟨o3, b3, ho3, hb3, hs3_eq⟩ := hspec3
            simp only [own_Book_ind_order, ownObj, Option.some.injEq] at ho3; subst ho3
            cases hb3
            have hrunOp3 : VLang.runOp (G := ESig) s2 op_insBookOrder
                [.h p_Book (some bk), .h p_Order (some b)] = .ok (s3, none) :=
              runOp_ok rfl hpre3 (hres3 ▸ hr3) trivial
            have hs3_live : s3.view.live = s1.view.live := by rw [hs3_eq]; exact hs2_live
            have hlv_all3 : lv ∈ view.allLive s3.view p_Level := by
              simpa [VSch.allLive, hs3_live] using hlv_all1
            have hb_all3 : b ∈ view.allLive s3.view p_Order := by
              simpa [VSch.allLive, hs3_live] using hb_all1
            have hs3_ix_lvl : ∀ o, s3.view.ix i_Level_zd_order o = s.view.ix i_Level_zd_order o := by
              intro o
              rw [hs3_eq]
              simp [State.setIx, State.setIxC, show i_Level_zd_order ≠ i_Book_ind_order by decide,
                hs2_ix]
            have hs3_ix_bk : s3.view.ix i_Book_ind_order (.row bk) =
                b :: s.view.ix i_Book_ind_order (.row bk) := by
              rw [hs3_eq]; simp [State.setIx, State.setIxC, hs2_ix]; rfl
            -- Step 4: ixInsert i_Level_zd_order [lvl, ord]
            have hpre4 : Store.pre (G := ESig) (S := WfState view) s3.view op_insLvlOrder
                [.h p_Level (some lv), .h p_Order (some b)] = true := by
              have hni : notInIxB view s3.view i_Level_zd_order b = true :=
                notInIxB_of_forall fun o => by
                  rw [hs3_ix_lvl o]
                  exact fun hm => hfresh p_Order (hInv0.ixLive i_Level_zd_order o b hm)
              have hfit : fitB view s3.view i_Level_zd_order (.row lv) b = true :=
                fitB_triv_eq_true view s3.view i_Level_zd_order (.row lv) b rfl rfl
              have hng : (view.ix i_Level_zd_order).noGrow = true := rfl
              simp [Store.pre, GStore.pre, op_insLvlOrder, ixMeta_Level_zd_order,
                own_Level_zd_order, elem_Level_zd_order, toGVal, parseOwnArg, parseHandleVal,
                ixInsert_pre, ownObj, isOwnerB, hlv_all3, hb_all3, hni, okBoundB, hng,
                hs3_ix_lvl, hlv_room, hfit]
            have hlaw4 := Store.law (G := ESig) s3 op_insLvlOrder
              [.h p_Level (some lv), .h p_Order (some b)] hpre4
            cases hr4 : Store.run (G := ESig) s3 op_insLvlOrder
                [.h p_Level (some lv), .h p_Order (some b)] with
            | mk s4 res4 =>
              rw [hr4] at hlaw4; dsimp only [Store.view, amccStore] at hlaw4
              obtain ⟨hres4_none, oa4, vb4, mb4, hoa4, hvb4, hspec4⟩ := hlaw4
              have hres4 : res4 = none := by cases res4 <;> simp at hres4_none ⊢
              simp only [List.map_cons, List.map_nil, toGVal, own_Level_zd_order, parseOwnArg,
                beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
                and_true] at hoa4
              obtain ⟨rfl, rfl⟩ := hoa4
              simp only [elem_Level_zd_order, parseHandleVal, beq_self_eq_true, ↓reduceIte,
                Option.some.injEq] at hvb4
              subst hvb4
              obtain ⟨o4, b4, ho4, hb4, hs4_eq⟩ := hspec4
              simp only [own_Level_zd_order, ownObj, Option.some.injEq] at ho4; subst ho4
              cases hb4
              have hrunOp4 : VLang.runOp (G := ESig) s3 op_insLvlOrder
                  [.h p_Level (some lv), .h p_Order (some b)] = .ok (s4, none) :=
                runOp_ok rfl hpre4 (hres4 ▸ hr4) trivial
              have hs4_live : s4.view.live = s1.view.live := by rw [hs4_eq]; exact hs3_live
              have hlv_all4 : lv ∈ view.allLive s4.view p_Level := by
                simpa [VSch.allLive, hs4_live] using hlv_all1
              have hs4_ix_lvl : s4.view.ix i_Level_zd_order (.row lv) =
                  s.view.ix i_Level_zd_order (.row lv) ++ [b] := by
                rw [hs4_eq]; simp [State.setIx, State.setIxC, hs3_ix_lvl]; rfl
              -- Step 5: ixRemove i_Level_zd_order [lvl, ord]
              have hpre5 : Store.pre (G := ESig) (S := WfState view) s4.view op_remLvlOrder
                  [.h p_Level (some lv), .h p_Order (some b)] = true := by
                simp [Store.pre, GStore.pre, op_remLvlOrder, ixMeta_Level_zd_order,
                  own_Level_zd_order, elem_Level_zd_order, toGVal, parseOwnArg, parseHandleVal,
                  ixRemove_pre, ownObj, isOwnerB, hlv_all4, hs4_ix_lvl]
              have hlaw5 := Store.law (G := ESig) s4 op_remLvlOrder
                [.h p_Level (some lv), .h p_Order (some b)] hpre5
              cases hr5 : Store.run (G := ESig) s4 op_remLvlOrder
                  [.h p_Level (some lv), .h p_Order (some b)] with
              | mk s5 res5 =>
                rw [hr5] at hlaw5; dsimp only [Store.view, amccStore] at hlaw5
                obtain ⟨hres5_none, oa5, vb5, mb5, hoa5, hvb5, hspec5⟩ := hlaw5
                have hres5 : res5 = none := by cases res5 <;> simp at hres5_none ⊢
                simp only [List.map_cons, List.map_nil, toGVal, own_Level_zd_order, parseOwnArg,
                  beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
                  and_true] at hoa5
                obtain ⟨rfl, rfl⟩ := hoa5
                simp only [elem_Level_zd_order, parseHandleVal, beq_self_eq_true, ↓reduceIte,
                  Option.some.injEq] at hvb5
                subst hvb5
                obtain ⟨o5, b5, ho5, hb5, hs5_eq⟩ := hspec5
                simp only [own_Level_zd_order, ownObj, Option.some.injEq] at ho5; subst ho5
                cases hb5
                have hrunOp5 : VLang.runOp (G := ESig) s4 op_remLvlOrder
                    [.h p_Level (some lv), .h p_Order (some b)] = .ok (s5, none) :=
                  runOp_ok rfl hpre5 (hres5 ▸ hr5) trivial
                have hs5_live : s5.view.live = s1.view.live := by rw [hs5_eq]; exact hs4_live
                have hbk_all5 : bk ∈ view.allLive s5.view p_Book := by
                  simpa [VSch.allLive, hs5_live] using hbk_all1
                have hs5_ix_eq_s3 : s5.view.ix = s3.view.ix := by
                  funext k o
                  rw [hs5_eq]
                  by_cases hko : k = i_Level_zd_order ∧ o = .row lv
                  · obtain ⟨rfl, rfl⟩ := hko
                    have hb_not_lv : b ∉ s.view.ix i_Level_zd_order (.row lv) := fun hm =>
                      hfresh p_Order (hInv0.ixLive i_Level_zd_order (.row lv) b hm)
                    simp only [State.setIx, State.setIxC, and_self, ↓reduceIte, hs4_ix_lvl,
                      hs3_ix_lvl]
                    exact list_erase_append_self hb_not_lv
                  · rw [State.setIx, State.setIxC]
                    simp [hko, hs4_eq, State.setIx, State.setIxC]
                have hs5_ix_bk : s5.view.ix i_Book_ind_order (.row bk) =
                    b :: s.view.ix i_Book_ind_order (.row bk) := by
                  rw [hs5_ix_eq_s3]; exact hs3_ix_bk
                -- Step 6: ixRemove i_Book_ind_order [book, ord]
                have hpre6 : Store.pre (G := ESig) (S := WfState view) s5.view op_remBookOrder
                    [.h p_Book (some bk), .h p_Order (some b)] = true := by
                  simp [Store.pre, GStore.pre, op_remBookOrder, ixMeta_Book_ind_order,
                    own_Book_ind_order, elem_Book_ind_order, toGVal, parseOwnArg, parseHandleVal,
                    ixRemove_pre, ownObj, isOwnerB, hbk_all5, hs5_ix_bk]
                have hlaw6 := Store.law (G := ESig) s5 op_remBookOrder
                  [.h p_Book (some bk), .h p_Order (some b)] hpre6
                cases hr6 : Store.run (G := ESig) s5 op_remBookOrder
                    [.h p_Book (some bk), .h p_Order (some b)] with
                | mk s6 res6 =>
                  rw [hr6] at hlaw6; dsimp only [Store.view, amccStore] at hlaw6
                  obtain ⟨hres6_none, oa6, vb6, mb6, hoa6, hvb6, hspec6⟩ := hlaw6
                  have hres6 : res6 = none := by cases res6 <;> simp at hres6_none ⊢
                  simp only [List.map_cons, List.map_nil, toGVal, own_Book_ind_order, parseOwnArg,
                    beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
                    and_true] at hoa6
                  obtain ⟨rfl, rfl⟩ := hoa6
                  simp only [elem_Book_ind_order, parseHandleVal, beq_self_eq_true, ↓reduceIte,
                    Option.some.injEq] at hvb6
                  subst hvb6
                  obtain ⟨o6, b6, ho6, hb6, hs6_eq⟩ := hspec6
                  simp only [own_Book_ind_order, ownObj, Option.some.injEq] at ho6; subst ho6
                  cases hb6
                  have hrunOp6 : VLang.runOp (G := ESig) s5 op_remBookOrder
                      [.h p_Book (some bk), .h p_Order (some b)] = .ok (s6, none) :=
                    runOp_ok rfl hpre6 (hres6 ▸ hr6) trivial
                  have hs6_live : s6.view.live = s1.view.live := by rw [hs6_eq]; exact hs5_live
                  have hs6_ix : s6.view.ix = s.view.ix := by
                    funext k o
                    rw [hs6_eq]
                    by_cases hko : k = i_Book_ind_order ∧ o = .row bk
                    · obtain ⟨rfl, rfl⟩ := hko
                      simp [State.setIx, State.setIxC, hs5_ix_bk]
                    · simp [State.setIx, State.setIxC, hko, hs5_ix_eq_s3, hs3_eq, hs2_ix]
                  have hpart_live6 : part ∈ s6.view.live p_Partition (.glob view.g) := by
                    rw [hs6_live]; exact hpart_live1
                  have hb_live6 : b ∈ s6.view.live p_Order (.row part) := by
                    rw [hs6_live]; exact hb_live1
                  have hb_not_ix6 : ∀ k o, b ∉ s6.view.ix k o := by
                    intro k o hm; rw [hs6_ix] at hm
                    exact hfresh (view.elem k) (hInv0.ixLive k o b hm)
                  -- Step 7: poolDelete p_Order [part, ord]
                  have hpre7 : Store.pre (G := ESig) (S := WfState view) s6.view op_delOrder
                      [.h p_Partition (some part), .h p_Order (some b)] = true := by
                    have hni := notInAnyIxB_of_forall hb_not_ix6
                    have hoi := ownedIxsEmptyB_Order s6.view b
                    have hou := ownedIxsUnallocB_Order s6.view b
                    have hot := ownedTarysUnallocB_Order s6.view b
                    have hop := ownedPoolsEmptyB_Order s6.view b
                    simp [Store.pre, GStore.pre, op_delOrder, poolDelOk_Order, poolOwn_Order,
                      toGVal, parseOwnArg, parseHandleVal, poolDelete_pre, ownObj, isOwnerB,
                      show view.allLive s6.view p_Partition = s6.view.live p_Partition (.glob view.g) from rfl,
                      hpart_live6, hb_live6, hni, hoi, hou, hot, hop]
                  have hlaw7 := Store.law (G := ESig) s6 op_delOrder
                    [.h p_Partition (some part), .h p_Order (some b)] hpre7
                  cases hr7 : Store.run (G := ESig) s6 op_delOrder
                      [.h p_Partition (some part), .h p_Order (some b)] with
                  | mk s7 res7 =>
                    rw [hr7] at hlaw7; dsimp only [Store.view, amccStore] at hlaw7
                    obtain ⟨hres7_none, oa7, vb7, mb7, hoa7, hmb7, hspec7⟩ := hlaw7
                    have hres7 : res7 = none := by cases res7 <;> simp at hres7_none ⊢
                    simp only [List.map_cons, List.map_nil, toGVal, poolOwn_Order, parseOwnArg,
                      beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
                      List.cons.injEq, and_true] at hoa7
                    obtain ⟨rfl, rfl⟩ := hoa7
                    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte,
                      Option.some.injEq] at hmb7
                    subst hmb7
                    obtain ⟨po7, hpo7, hs7_eq⟩ := hspec7
                    simp only [poolOwn_Order, ownObj, Option.some.injEq] at hpo7; subst hpo7
                    dsimp only at hs7_eq
                    have hrunOp7 : VLang.runOp (G := ESig) s6 op_delOrder
                        [.h p_Partition (some part), .h p_Order (some b)] = .ok (s7, none) :=
                      runOp_ok rfl hpre7 (hres7 ▸ hr7) trivial
                    have hlive7 : s7.view.live = s.view.live := by
                      funext t' o'
                      rw [hs7_eq]
                      by_cases hto : t' = p_Order ∧ o' = .row part
                      · obtain ⟨rfl, rfl⟩ := hto
                        simp [VSch.deallocAt, hs6_live, hs1_eq, VSch.allocAt]
                      · simp [VSch.deallocAt, hto, hs6_live, hs1_eq, VSch.allocAt]
                    have hb_not_live0 : b ∉ s.view.live p_Order (.row part) := fun hm =>
                      hfresh p_Order (hInv0.mem_allLive_of_live view hm)
                    refine ⟨.bool true, s7, ?_, Or.inr ⟨rfl, b, hfresh, hlive7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                    · -- runEntry evaluation
                      simp [VLang.runEntry, clientProg, VLang.lookupFun, orderLifecycleFn,
                        VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt,
                        VLang.evalExpr, VLang.lookupVar, hrunOp1, hrunOp2, hrunOp3, hrunOp4,
                        hrunOp5, hrunOp6, hrunOp7, VLang.bindResult, VLang.setVar, VLang.asBool,
                        bind, Except.bind, Functor.map, Except.map]
                    · -- b ∉ s7.view.live p_Order (.row part)
                      rw [hlive7]; exact hb_not_live0
                    · -- s7.view.free p_Order (.row part) = b :: (s.view.free p_Order (.row part)).tail
                      rw [hs7_eq]
                      simp [VSch.deallocAt, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq,
                        State.setIx, State.setIxC, State.setVal, VSch.allocAt]
                    · -- s7.view.ix = s.view.ix
                      rw [hs7_eq]; exact hs6_ix
                    · -- Frame: other pools/owners' free lists
                      intro t' o' hto
                      have hne : ¬ (t' = p_Order ∧ o' = .row part) := by
                        rintro ⟨rfl, rfl⟩; rcases hto with h | h <;> exact h rfl
                      rw [hs7_eq, VSch.deallocAt, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
                      simp [State.setIx, State.setIxC, State.setVal, VSch.allocAt, hne]
                    · -- Frame: index capacities and backing blocks on non-b owners
                      intro k o ho
                      rw [hs7_eq, VSch.deallocAt, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
                      refine ⟨?_, ?_⟩
                      · simp only [setIx_cap_eq, State.setVal]
                        exact cap_alloc_other ho k
                      · simp only [State.setIx, State.setIxC_iblk, State.setVal]
                        exact iblk_alloc_other ho k
                    · -- Frame: Tary arrays on non-b owners
                      intro c o ho
                      rw [hs7_eq, VSch.deallocAt, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
                      simp only [State.setIx, State.setIxC, State.setVal]
                      exact ary_alloc_other ho c
                    · -- Frame: fields and string fields on non-b rows
                      intro o f ho
                      have hne : o ≠ .row b := fun h => ho (by rw [h]; rfl)
                      rw [hs7_eq, VSch.deallocAt, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
                      constructor
                      · simp only [State.setIx, State.setIxC, State.setVal, hne, false_and, ↓reduceIte]
                        exact val_alloc_other ho f
                      · simp only [State.setIx, State.setIxC, State.setVal, VSch.allocAt]
                        cases o with
                        | row b' => simp only [OfRow] at ho; simp [ho]
                        | glob _ | inl _ _ _ | sub _ _ _ | elem _ _ => rfl

/-! ## 3B. Pure VLang-Level Specification of `subobj_roundtrip` -/

/-- Postcondition of `subobj_roundtrip` purely on `Amcc.View.State`:
writes `Partition.call.cursor := cur` and `Book.side[1].mask := msk`, reads both back,
returns `true`, and frames every other object/field, pool, index, and array. -/
def SubobjRoundtripPost (db : Amcc.View.State view.np view.ni) (part bk cur msk : Nat)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  v = .bool true ∧
  db' = (db.setVal (.sub (.blk part) "call" []) "cursor" (.u64 (UInt64.ofNat cur))).setVal
          (.inl (.blk bk) "side" 1) "mask" (.u64 (UInt64.ofNat msk)) ∧
  db'.val (.sub (.blk part) "call" []) "cursor" = .u64 (UInt64.ofNat cur) ∧
  db'.val (.inl (.blk bk) "side" 1) "mask" = .u64 (UInt64.ofNat msk) ∧
  db'.live = db.live ∧
  db'.free = db.free ∧
  db'.ix = db.ix ∧
  db'.cap = db.cap ∧
  db'.iblk = db.iblk ∧
  db'.ary = db.ary ∧
  db'.ablk = db.ablk ∧
  db'.amax = db.amax ∧
  db'.sval = db.sval ∧
  (∀ o f, (o ≠ .sub (.blk part) "call" [] ∨ f ≠ "cursor") →
    (o ≠ .inl (.blk bk) "side" 1 ∨ f ≠ "mask") →
    db'.val o f = db.val o f)

/-- **Pure VLang-level functional correctness of `subobj_roundtrip`** on `amccStore view storeCfg`:
exercises `fieldSet`/`fieldGet` on an embedded struct (`.sub p_Partition "call" []`) and an inline
array element (`.inl p_Book "side" 2` at index `1`). -/
theorem subobj_roundtrip_spec (s : WfState view) (part bk cur msk : Nat)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ view.allLive s.view p_Book)
    (hcur : cur < 2 ^ 64) (hmsk : msk < 2 ^ 64) :
    ∃ v s',
      VLang.runEntry clientProg 20 "subobj_roundtrip"
        [.h p_Partition (some part), .h p_Book (some bk), .int cur, .int msk] s = .ok (v, s') ∧
      SubobjRoundtripPost s.view part bk cur msk v s'.view := by
  have hhfCur : tgtHasFieldB view (.sub p_Partition "call" []) "cursor" = true := by decide
  have hhfMsk : tgtHasFieldB view (.inl p_Book "side" 2) "mask" = true := by decide
  have hpartAll : part ∈ view.allLive s.view p_Partition := hpart
  -- Step 1: fieldSet f_Partition_call_cursor [part, cur]
  have hpre1 : Store.pre (G := ESig) (S := WfState view) s.view op_setCallCursor
      [.h p_Partition (some part), .int cur] = true := by
    simp [Store.pre, GStore.pre, op_setCallCursor, getField_Partition_call_cursor, toGVal,
      parseOwnArg, GVal.toFVal, fieldSet_pre, hhfCur, ownObj, isOwnerB, hpartAll, fitsFTB, hcur]
  have hlaw1 := Store.law (G := ESig) s op_setCallCursor
    [.h p_Partition (some part), .int cur] hpre1
  cases hr1 : Store.run (G := ESig) s op_setCallCursor [.h p_Partition (some part), .int cur] with
  | mk s1 res1 =>
    rw [hr1] at hlaw1
    dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setCallCursor] at hlaw1
    rw [getField_Partition_call_cursor] at hlaw1; dsimp only at hlaw1
    obtain ⟨hres1_none, oa1, gv1, fv1, hoa1, hgv1, hspec1⟩ := hlaw1
    have hres1 : res1 = none := by cases res1 <;> simp at hres1_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, parseOwnArg, beq_self_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa1
    obtain ⟨rfl, rfl⟩ := hoa1
    simp only [GVal.toFVal, Option.some.injEq] at hgv1; subst hgv1
    obtain ⟨o1, v1, ho1, hv1, hs1_eq⟩ := hspec1
    simp only [ownObj, Option.some.injEq] at ho1; subst ho1
    simp only [encFieldVal, Option.some.injEq] at hv1; subst hv1
    have hrunOp1 : VLang.runOp (G := ESig) s op_setCallCursor
        [.h p_Partition (some part), .int cur] = .ok (s1, none) :=
      runOp_ok rfl hpre1 (hres1 ▸ hr1) trivial
    have hs1_live : s1.view.live = s.view.live := by rw [hs1_eq]; rfl
    have hbk1 : bk ∈ view.allLive s1.view p_Book := by simpa [VSch.allLive, hs1_live] using hbk
    -- Step 2: fieldSet f_Book_side_mask [book, 1, msk]
    have hpre2 : Store.pre (G := ESig) (S := WfState view) s1.view op_setSideMask
        [.h p_Book (some bk), .int 1, .int msk] = true := by
      simp [Store.pre, GStore.pre, op_setSideMask, getField_Book_side_mask, toGVal,
        parseOwnArg, GVal.toFVal, fieldSet_pre, hhfMsk, ownObj, isOwnerB, hbk1,
        fitsFTB, hmsk]
    have hlaw2 := Store.law (G := ESig) s1 op_setSideMask
      [.h p_Book (some bk), .int 1, .int msk] hpre2
    cases hr2 : Store.run (G := ESig) s1 op_setSideMask
        [.h p_Book (some bk), .int 1, .int msk] with
    | mk s2 res2 =>
      rw [hr2] at hlaw2
      dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setSideMask] at hlaw2
      rw [getField_Book_side_mask] at hlaw2; dsimp only at hlaw2
      obtain ⟨hres2_none, oa2, gv2, fv2, hoa2, hgv2, hspec2⟩ := hlaw2
      have hres2 : res2 = none := by cases res2 <;> simp at hres2_none ⊢
      simp only [List.map_cons, List.map_nil, toGVal, parseOwnArg, beq_self_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa2
      obtain ⟨rfl, rfl⟩ := hoa2
      simp only [GVal.toFVal, Option.some.injEq] at hgv2; subst hgv2
      obtain ⟨o2, v2, ho2, hv2, hs2_eq⟩ := hspec2
      simp only [ownObj, show (1 : Nat) < 2 ∧ (1 : Nat) < 2 ^ 32 by decide, and_self,
        ↓reduceIte, Option.some.injEq] at ho2; subst ho2
      simp only [encFieldVal, Option.some.injEq] at hv2; subst hv2
      have hrunOp2 : VLang.runOp (G := ESig) s1 op_setSideMask
          [.h p_Book (some bk), .int 1, .int msk] = .ok (s2, none) :=
        runOp_ok rfl hpre2 (hres2 ▸ hr2) trivial
      have hs2_live : s2.view.live = s.view.live := by rw [hs2_eq]; exact hs1_live
      have hpart2 : part ∈ view.allLive s2.view p_Partition := by
        simpa [VSch.allLive, hs2_live] using hpartAll
      have hbk2 : bk ∈ view.allLive s2.view p_Book := by
        simpa [VSch.allLive, hs2_live] using hbk
      have hvalCur2 : s2.view.val (.sub (.blk part) "call" []) "cursor" = .u64 (UInt64.ofNat cur) := by
        rw [hs2_eq, hs1_eq]
        simp [State.setVal]
      have hvalMsk2 : s2.view.val (.inl (.blk bk) "side" 1) "mask" = .u64 (UInt64.ofNat msk) := by
        rw [hs2_eq]; simp [State.setVal]
      -- Step 3: fieldGet f_Partition_call_cursor [part]
      have hpre3 : Store.pre (G := ESig) (S := WfState view) s2.view op_getCallCursor
          [.h p_Partition (some part)] = true := by
        simp [Store.pre, GStore.pre, op_getCallCursor, getField_Partition_call_cursor, toGVal,
          parseOwnArg, fieldGet_pre, hhfCur, ownObj, isOwnerB, hpart2, hvalCur2, decFieldVal]
      have hlaw3 := Store.law (G := ESig) s2 op_getCallCursor [.h p_Partition (some part)] hpre3
      cases hr3 : Store.run (G := ESig) s2 op_getCallCursor [.h p_Partition (some part)] with
      | mk s3 res3 =>
        rw [hr3] at hlaw3
        dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_getCallCursor] at hlaw3
        rw [getField_Partition_call_cursor] at hlaw3; dsimp only at hlaw3
        obtain ⟨oa3, fv3, hoa3, hres3_eq, hs3_eq, o3, ho3, hdec3⟩ := hlaw3
        simp only [List.map_cons, List.map_nil, toGVal, parseOwnArg, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq, and_true] at hoa3
        subst hoa3
        simp only [ownObj, Option.some.injEq] at ho3; subst ho3
        rw [hvalCur2] at hdec3
        simp only [decFieldVal, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcur, Option.some.injEq] at hdec3
        subst hdec3
        have hres3 : res3 = some (.int cur) := by
          cases res3 with
          | none => simp at hres3_eq
          | some v3 =>
            cases v3 with
            | int x => simp [toGVal, FVal.toGVal] at hres3_eq; subst hres3_eq; rfl
            | bool _ | h _ _ => simp [toGVal, FVal.toGVal] at hres3_eq
        have hrunOp3 : VLang.runOp (G := ESig) s2 op_getCallCursor
            [.h p_Partition (some part)] = .ok (s3, some (.int cur)) :=
          runOp_ok rfl hpre3 (hres3 ▸ hr3) rfl
        have hbk3 : bk ∈ view.allLive s3.view p_Book := by rw [hs3_eq]; exact hbk2
        have hvalMsk3 : s3.view.val (.inl (.blk bk) "side" 1) "mask" = .u64 (UInt64.ofNat msk) := by
          rw [hs3_eq]; exact hvalMsk2
        -- Step 4: fieldGet f_Book_side_mask [book, 1]
        have hpre4 : Store.pre (G := ESig) (S := WfState view) s3.view op_getSideMask
            [.h p_Book (some bk), .int 1] = true := by
          simp [Store.pre, GStore.pre, op_getSideMask, getField_Book_side_mask, toGVal,
            parseOwnArg, fieldGet_pre, hhfMsk, ownObj, isOwnerB, hbk3, hvalMsk3,
            decFieldVal]
        have hlaw4 := Store.law (G := ESig) s3 op_getSideMask [.h p_Book (some bk), .int 1] hpre4
        cases hr4 : Store.run (G := ESig) s3 op_getSideMask [.h p_Book (some bk), .int 1] with
        | mk s4 res4 =>
          rw [hr4] at hlaw4
          dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_getSideMask] at hlaw4
          rw [getField_Book_side_mask] at hlaw4; dsimp only at hlaw4
          obtain ⟨oa4, fv4, hoa4, hres4_eq, hs4_eq, o4, ho4, hdec4⟩ := hlaw4
          simp only [List.map_cons, List.map_nil, toGVal, parseOwnArg,
            beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hoa4
          subst hoa4
          simp only [ownObj, show (1 : Nat) < 2 ∧ (1 : Nat) < 2 ^ 32 by decide, and_self,
            ↓reduceIte, Option.some.injEq] at ho4; subst ho4
          rw [hvalMsk3] at hdec4
          simp only [decFieldVal, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmsk, Option.some.injEq] at hdec4
          subst hdec4
          have hres4 : res4 = some (.int msk) := by
            cases res4 with
            | none => simp at hres4_eq
            | some v4 =>
              cases v4 with
              | int x => simp [toGVal, FVal.toGVal] at hres4_eq; subst hres4_eq; rfl
              | bool _ | h _ _ => simp [toGVal, FVal.toGVal] at hres4_eq
          have hrunOp4 : VLang.runOp (G := ESig) s3 op_getSideMask
              [.h p_Book (some bk), .int 1] = .ok (s4, some (.int msk)) :=
            runOp_ok rfl hpre4 (hres4 ▸ hr4) rfl
          have hrLit1 : VLang.ranged (G := ESig) 1 = .ok (.int 1) := by
            simp [VLang.ranged, VLang.leI, ESig, amccSig]
          have hs4_db : s4.view =
              (s.view.setVal (.sub (.blk part) "call" []) "cursor" (.u64 (UInt64.ofNat cur))).setVal
                (.inl (.blk bk) "side" 1) "mask" (.u64 (UInt64.ofNat msk)) := by
            rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
          refine ⟨.bool true, s4, ?_, ?_⟩
          · simp [VLang.runEntry, clientProg, VLang.lookupFun, orderLifecycleFn, subobjRoundtripFn,
              VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt,
              VLang.evalExpr, VLang.evalBin, hrLit1, VLang.lookupVar,
              hrunOp1, hrunOp2, hrunOp3, hrunOp4, VLang.bindResult, VLang.setVar,
              bind, Except.bind, Functor.map, Except.map]
          · refine ⟨rfl, hs4_db, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hs4_eq, hs3_eq]; exact hvalCur2
            · rw [hs4_eq, hs3_eq]; exact hvalMsk2
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · rw [hs4_db]; rfl
            · intro o f h1 h2
              rw [hs4_db]
              have hn1 : ¬ (o = .sub (.blk part) "call" [] ∧ f = "cursor") := by
                rintro ⟨rfl, rfl⟩; rcases h1 with h | h <;> exact h rfl
              have hn2 : ¬ (o = .inl (.blk bk) "side" 1 ∧ f = "mask") := by
                rintro ⟨rfl, rfl⟩; rcases h2 with h | h <;> exact h rfl
              simp [State.setVal, hn1, hn2]

/-! ## 4. Compilation, `Iface.liftExt`, `C17Ok`, `FastCheck` (`normPrint`), and ISO C17 Transfer -/

/-- Compiled CSubset function for `order_lifecycle`. -/
def compiledOrderLifecycleFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs clientProg) orderLifecycleFn).get
    (by decide)

theorem cFun_orderLifecycle :
    cFun (amccTarget view storeCfg) (progSigs clientProg) orderLifecycleFn =
      some compiledOrderLifecycleFun := by
  decide

/-- Compiled CSubset function for `subobj_roundtrip`. -/
def compiledSubobjRoundtripFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs clientProg) subobjRoundtripFn).get
    (by decide)

theorem cFun_subobjRoundtrip :
    cFun (amccTarget view storeCfg) (progSigs clientProg) subobjRoundtripFn =
      some compiledSubobjRoundtripFun := by
  decide

/-- Full linked CSubset program: `exchange.ssim` + generated generic-store shims +
`vl_order_lifecycle` + `vl_subobj_roundtrip`. -/
def linkedProg : CSubset.Program :=
  linkProg (storeProg view storeCfg) [compiledOrderLifecycleFun, compiledSubobjRoundtripFun]

theorem linkedProg_ext : ExtOf (storeProg view storeCfg) linkedProg :=
  extOf_linkProg (storeProg view storeCfg) [compiledOrderLifecycleFun, compiledSubobjRoundtripFun]

/-- Store interface lifted into `linkedProg` via generic `VLang.AmccStore.liftExt`. -/
def linkedIface (instV : CSubset.Value) :
    VLang.Compile.Iface (amccEnc view storeCfg) (amccTarget view storeCfg) linkedProg
      (WfState view) :=
  liftExt linkedProg_ext
    (amccIface view storeCfg storeProofs ⟨rfl, fun _ _ h => h⟩ instV)

theorem linkedProg_wf : linkedProg.wf = true :=
  wf_of_wfFast (by decide)

theorem linkedProg_lk_orderLifecycle :
    CSubset.lookupFun linkedProg "vl_order_lifecycle" = .ok compiledOrderLifecycleFun := by
  have hpw := (wf_unpack linkedProg_wf).2.2.1
  have hnm : compiledOrderLifecycleFun.name = "vl_order_lifecycle" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledOrderLifecycleFun, compiledSubobjRoundtripFun]) hpw (by simp)

theorem linkedProg_lk_subobjRoundtrip :
    CSubset.lookupFun linkedProg "vl_subobj_roundtrip" = .ok compiledSubobjRoundtripFun := by
  have hpw := (wf_unpack linkedProg_wf).2.2.1
  have hnm : compiledSubobjRoundtripFun.name = "vl_subobj_roundtrip" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledOrderLifecycleFun, compiledSubobjRoundtripFun]) hpw (by simp)

theorem linkedProg_progLinked :
    ProgLinked (amccTarget view storeCfg) clientProg linkedProg := by
  intro fd hmem
  simp only [clientProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨compiledOrderLifecycleFun, cFun_orderLifecycle, linkedProg_lk_orderLifecycle⟩
  · exact ⟨compiledSubobjRoundtripFun, cFun_subobjRoundtrip, linkedProg_lk_subobjRoundtrip⟩

theorem compiledOrderLifecycleFun_c17Ok : shimC17Ok compiledOrderLifecycleFun = true := by
  decide

theorem compiledSubobjRoundtripFun_c17Ok : shimC17Ok compiledSubobjRoundtripFun = true := by
  decide

theorem linkedProg_c17Ok : C17Ok linkedProg = true :=
  c17Ok_withShims storeProg_c17Ok linkedProg_wf (by
    intro fd hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact compiledOrderLifecycleFun_c17Ok
    · exact compiledSubobjRoundtripFun_c17Ok)

theorem linkedProg_printable_normPrint :
    PrintableOkFast (Codegen.PrintParseProof.normPrint linkedProg) = true := by
  decide

/-- **End-to-end ISO C17 theorem for `vl_order_lifecycle` on `exchange.ssim`**:
from any initial ISO C17 memory `cm` coupled to a well-formed `exchange.ssim` store state `s`,
parsing the printed C header & implementation of `linkedProg` succeeds and executing
`vl_order_lifecycle` under ISO C17 semantics (`CSem.CCallFun`) has **zero C17 UB** and ends
in a state satisfying `OrderLifecyclePost` — or a non-compiler `Soft` trap. -/
theorem order_lifecycle_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem)
    (part bk lv oid : Nat)
    (hA : GAbs view m s.1)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ view.allLive s.view p_Book)
    (hlv : lv ∈ view.allLive s.view p_Level)
    (hbk_room : (s.view.ix i_Book_ind_order (.row bk)).length + 3 < 2 ^ 29)
    (hbk_cap : (s.view.ix i_Book_ind_order (.row bk)).length + 1 ≤ s.view.cap i_Book_ind_order (.row bk))
    (hlv_room : (s.view.ix i_Level_zd_order (.row lv)).length + 3 < 2 ^ 29)
    (hoid : oid < 2 ^ 64)
    (huniq : ∀ r ∈ s.view.ix i_Book_ind_order (.row bk),
      view.key s.view i_Book_ind_order (Amcc.Gen.Tpool.rowP r) ≠ oid)
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped linkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped linkedProg ht m) (has : AllSizesOk linkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .h p_Level (some lv), .int oid] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy linkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .h p_Level (some lv), .int oid] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledOrderLifecycleFun.params.map Prod.snd)) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        OrderLifecyclePost s.view part v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_order_lifecycle" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := ESig) v) ∨
         (∃ k, CCallFun cp cm "vl_order_lifecycle" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ :=
    order_lifecycle_spec s part bk lv oid hpart hbk hlv hbk_room hbk_cap hlv_room hoid huniq
  have hargs : ∀ x ∈ ([.h p_Partition (some part), .h p_Book (some bk), .h p_Level (some lv), .int oid] :
      List (VLang.Val (Fin view.np))), VOk (G := ESig) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hoid⟩
  have hbp : VLang.bindParams orderLifecycleFn.params
      [.h p_Partition (some part), .h p_Book (some bk), .h p_Level (some lv), .int oid] =
      .ok [("part", .h p_Partition (some part)), ("book", .h p_Book (some bk)),
           ("lvl", .h p_Level (some lv)), ("oid", .int oid)] := rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs linkedProg_ext instV "vl_"
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "order_lifecycle") (fd := orderLifecycleFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun linkedProg_lk_orderLifecycle
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

/-- **End-to-end ISO C17 theorem for `vl_subobj_roundtrip` on `exchange.ssim`**:
transfers `subobj_roundtrip_spec` (reading and writing `Partition.call.cursor` and
`Book.side[1].mask`) to the printed ISO C17 program `linkedProg` with zero C17 UB. -/
theorem subobj_roundtrip_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem)
    (part bk cur msk : Nat)
    (hA : GAbs view m s.1)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ view.allLive s.view p_Book)
    (hcur : cur < 2 ^ 64) (hmsk : msk < 2 ^ 64)
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped linkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped linkedProg ht m) (has : AllSizesOk linkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .int cur, .int msk] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy linkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .int cur, .int msk] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledSubobjRoundtripFun.params.map Prod.snd)) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        SubobjRoundtripPost s.view part bk cur msk v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_subobj_roundtrip" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := ESig) v) ∨
         (∃ k, CCallFun cp cm "vl_subobj_roundtrip" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ := subobj_roundtrip_spec s part bk cur msk hpart hbk hcur hmsk
  have hargs : ∀ x ∈ ([.h p_Partition (some part), .h p_Book (some bk), .int cur, .int msk] :
      List (VLang.Val (Fin view.np))), VOk (G := ESig) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hcur⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hmsk⟩
  have hbp : VLang.bindParams subobjRoundtripFn.params
      [.h p_Partition (some part), .h p_Book (some bk), .int cur, .int msk] =
      .ok [("part", .h p_Partition (some part)), ("book", .h p_Book (some bk)),
           ("cur", .int cur), ("msk", .int msk)] := rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs linkedProg_ext instV "vl_"
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "subobj_roundtrip") (fd := subobjRoundtripFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun linkedProg_lk_subobjRoundtrip
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

/-! ## 5. From-Start Client (`partition_new`): Zero Memory Hypotheses End-to-End -/

def op_allocPart : ESig.Op := .poolAllocMaybe p_Partition

/-- VLang function `partition_new`: allocates a `Partition` from the root pool
`Db.partition` (`poolAllocMaybe p_Partition`) and returns whether it was granted. -/
def partitionNewFn : VLang.FunDef ESig where
  name   := "partition_new"
  params := []
  locals := [("p", .h p_Partition)]
  ret    := .bool
  body   := VLang.Stmt.block [
    .op (some "p") op_allocPart [],
    .ite (.isNull (.var "p")) (.ret (.blit false)) .skip,
    .ret (.blit true)
  ]

def partitionProg : VLang.Program ESig := ⟨[partitionNewFn]⟩

/-- Postcondition of `partition_new` starting from the empty database `(storeStart al).view`:
- On allocator refusal (`al.grant [] ⟨.strct "Partition", none⟩ = false`):
  returns `false` and the database is unchanged (`db' = (storeStart al).view`, everything empty).
- On allocator grant (`al.grant [] ⟨.strct "Partition", none⟩ = true`):
  returns `true`, there is **exactly one live `Partition`** (`db'.live p_Partition (.glob view.g) = [0]`),
  every other pool/owner live list is empty, every free list is empty, every index is empty,
  and every `Tary` is empty with capacity `0`. -/
def PartitionNewPost (al : CSubset.Alloc)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  (al.grant [] ⟨.strct "Partition", none⟩ = false ∧
    v = .bool false ∧
    db' = (storeStart al).view) ∨
  (al.grant [] ⟨.strct "Partition", none⟩ = true ∧
    v = .bool true ∧
    db'.live p_Partition (.glob view.g) = [0] ∧
    (∀ t o, (t ≠ p_Partition ∨ o ≠ .glob view.g) → db'.live t o = []) ∧
    (∀ t o, db'.free t o = []) ∧
    (∀ k o, db'.ix k o = []) ∧
    (∀ c o, db'.ary c o = [] ∧ db'.ablk c o = none ∧ db'.amax c o = 0))

/-- View-level specification of `partition_new` starting from `storeStart al`. -/
theorem partition_new_spec (al : CSubset.Alloc) :
    ∃ v s',
      VLang.runEntry partitionProg 10 "partition_new" [] (storeStart al) = .ok (v, s') ∧
      PartitionNewPost al v s'.view := by
  have hpre : Store.pre (G := ESig) (S := WfState view) (storeStart al).view op_allocPart [] = true := by
    simp [Store.pre, GStore.pre, op_allocPart, storeCfg, poolOwn_Partition,
      parseOwnArg, poolAllocMaybe_pre, ownObj, isOwnerB]
  have helem : (view.pool p_Partition).elem = "Partition" := rfl
  have hrun_eq :
      let s0 := storeStart al
      Store.run (G := ESig) s0 op_allocPart [] =
        let r := GStore.run view storeCfg s0 op_allocPart []
        (r.1, r.2.map ofGVal) := rfl
  cases hrun : Store.run (G := ESig) (storeStart al) op_allocPart [] with
  | mk s1 res1 =>
    have hraw : s1.1 = (GStore.runRaw view storeCfg (storeStart al).1 op_allocPart []).1 ∧
        res1 = (GStore.runRaw view storeCfg (storeStart al).1 op_allocPart []).2.map ofGVal := by
      have h1 := congrArg Prod.fst (hrun_eq.symm.trans hrun)
      have h2 := congrArg Prod.snd (hrun_eq.symm.trans hrun)
      exact ⟨congrArg Subtype.val h1.symm, h2.symm⟩
    have hraw_simp : GStore.runRaw view storeCfg (storeStart al).1 op_allocPart [] =
        let r := poolAllocMaybe_run view p_Partition (storeStart al).1 .root
        (r.1, some (.h p_Partition r.2)) := by
      simp [GStore.runRaw, op_allocPart, poolOwn_Partition, parseOwnArg]
    cases hg : al.grant [] ⟨.strct "Partition", none⟩ with
    | false =>
      have hpa : poolAllocMaybe_run view p_Partition (storeStart al).1 .root =
          ({ (storeStart al).1 with ah := [.refuse ⟨.strct "Partition", none⟩] }, none) := by
        simp [poolAllocMaybe_run, poolOwn_Partition, ownObj, storeStart, wfStartState,
          startState, VSch.emptyAt, helem, hg]
      have hs1_db : s1.view = (storeStart al).view := by
        show s1.1.db = (storeStart al).1.db
        rw [hraw.1, hraw_simp, hpa]
      have hres1 : res1 = some (.h p_Partition none) := by
        rw [hraw.2, hraw_simp, hpa]; rfl
      have hrunOp : VLang.runOp (G := ESig) (storeStart al) op_allocPart [] =
          .ok (s1, some (.h p_Partition none)) :=
        runOp_ok rfl hpre (hres1 ▸ hrun) rfl
      refine ⟨.bool false, s1, ?_, Or.inl ⟨hg, rfl, hs1_db⟩⟩
      simp [VLang.runEntry, partitionProg, VLang.lookupFun, partitionNewFn, VLang.bindParams,
        Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt, VLang.evalExpr, VLang.lookupVar,
        hrunOp, VLang.bindResult, VLang.setVar, VLang.asBool, bind, Except.bind]
    | true =>
      have hpa : poolAllocMaybe_run view p_Partition (storeStart al).1 .root =
          ({ db   := view.allocAt (storeStart al).view p_Partition (.glob view.g) 0
             al   := al
             ah   := [.alloc ⟨.strct "Partition", none⟩ 0]
             next := 1 },
           some 0) := by
        simp [poolAllocMaybe_run, poolOwn_Partition, ownObj, storeStart, wfStartState,
          startState, WfState.view, VSch.emptyAt, helem, hg]
      have hs1_db : s1.view = view.allocAt (storeStart al).view p_Partition (.glob view.g) 0 := by
        show s1.1.db = _
        rw [hraw.1, hraw_simp, hpa]
      have hres1 : res1 = some (.h p_Partition (some 0)) := by
        rw [hraw.2, hraw_simp, hpa]; rfl
      have hrunOp : VLang.runOp (G := ESig) (storeStart al) op_allocPart [] =
          .ok (s1, some (.h p_Partition (some 0))) :=
        runOp_ok rfl hpre (hres1 ▸ hrun) rfl
      refine ⟨.bool true, s1, ?_, Or.inr ⟨hg, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [VLang.runEntry, partitionProg, VLang.lookupFun, partitionNewFn, VLang.bindParams,
          Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt, VLang.evalExpr, VLang.lookupVar,
          hrunOp, VLang.bindResult, VLang.setVar, VLang.asBool, bind, Except.bind]
      · rw [hs1_db]; simp [VSch.allocAt, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]
      · intro t o hto
        have hne : ¬ (t = p_Partition ∧ o = .glob view.g) := by
          rintro ⟨rfl, rfl⟩; rcases hto with h | h <;> exact h rfl
        rw [hs1_db]; simp [VSch.allocAt, hne, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]
      · intro t o
        rw [hs1_db]; by_cases hto : t = p_Partition ∧ o = .glob view.g
        · obtain ⟨rfl, rfl⟩ := hto
          simp [VSch.allocAt, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]
        · simp [VSch.allocAt, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]
      · intro k o
        rw [hs1_db]; rfl
      · intro c o
        rw [hs1_db]
        cases o with
        | row _ | glob _ | elem _ _ =>
          simp [VSch.allocAt, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]
        | inl r _ _ | sub r _ _ =>
          cases r <;> simp [VSch.allocAt, storeStart, wfStartState, startState, WfState.view, VSch.emptyAt]

/-- Compiled CSubset function for `partition_new`. -/
def compiledPartitionNewFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs partitionProg) partitionNewFn).get
    (by decide)

theorem cFun_partitionNew :
    cFun (amccTarget view storeCfg) (progSigs partitionProg) partitionNewFn =
      some compiledPartitionNewFun := by
  decide

/-- Full linked CSubset program: `exchange.ssim` + generated generic-store shims +
`vl_partition_new`. -/
def partitionLinkedProg : CSubset.Program :=
  linkProg (storeProg view storeCfg) [compiledPartitionNewFun]

theorem partitionLinkedProg_ext : ExtOf (storeProg view storeCfg) partitionLinkedProg :=
  extOf_linkProg (storeProg view storeCfg) [compiledPartitionNewFun]

theorem partitionLinkedProg_wf : partitionLinkedProg.wf = true :=
  wf_of_wfFast (by decide)

theorem partitionLinkedProg_lk_partitionNew :
    CSubset.lookupFun partitionLinkedProg "vl_partition_new" = .ok compiledPartitionNewFun := by
  have hpw := (wf_unpack partitionLinkedProg_wf).2.2.1
  have hnm : compiledPartitionNewFun.name = "vl_partition_new" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledPartitionNewFun]) hpw (by simp)

theorem partitionLinkedProg_progLinked :
    ProgLinked (amccTarget view storeCfg) partitionProg partitionLinkedProg := by
  intro fd hmem
  simp only [partitionProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨compiledPartitionNewFun, cFun_partitionNew, partitionLinkedProg_lk_partitionNew⟩

theorem compiledPartitionNewFun_c17Ok : shimC17Ok compiledPartitionNewFun = true := by
  decide

theorem partitionLinkedProg_c17Ok : C17Ok partitionLinkedProg = true :=
  c17Ok_withShims storeProg_c17Ok partitionLinkedProg_wf (by
    intro fd hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact compiledPartitionNewFun_c17Ok)

theorem partitionLinkedProg_printable_normPrint :
    PrintableOkFast (Codegen.PrintParseProof.normPrint partitionLinkedProg) = true := by
  decide

/-- **End-to-end ISO C17 theorem for `vl_partition_new` from the real start memory**:
runs directly from `cStartMem cp al CHost.none []` with **zero memory hypotheses**
(no `GAbs`, `MemRep`, `MemTyped`, `AllSizesOk`, `HostTyped`, or `htyargs` hypotheses).
The only hypotheses are the allocator `al` and the C17 representation of the instance
argument `&g_Db` (`hrargs`). -/
theorem partition_new_c17_start
    (al : CSubset.Alloc)
    {cargs : List CSem.Val}
    (hrargs : Forall₂ ValRep cargs [.ptr ⟨.glob view.g, []⟩]) :
    ∃ cp, parseC partitionLinkedProg.hosts
        (Parse.headerBody (Codegen.header partitionLinkedProg))
        (Parse.implBody partitionLinkedProg.structs (Codegen.impl partitionLinkedProg)) = some cp ∧
      cStartMem? cp al CHost.none [] = some (cStartMem cp al CHost.none []) ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        PartitionNewPost al v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp (cStartMem cp al CHost.none []) "vl_partition_new" cargs (.ok cm' cr) ∧
            HtLe startHeapTypes ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped partitionLinkedProg ht' m' ∧
            AllSizesOk partitionLinkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := ESig) v) ∨
         (∃ k, CCallFun cp (cStartMem cp al CHost.none []) "vl_partition_new" cargs (.trap k) ∧
            Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ := partition_new_spec al
  have hinst : CRep.ValHasTy partitionLinkedProg startHeapTypes
      (.ptr ⟨.glob view.g, []⟩) (.ptr storeCfg.instTy) :=
    rootPtr_valHasTy_start view storeCfg rfl
  obtain ⟨cp, hpc, hcst, hres⟩ :=
    compile_correct_c17_normPrint_start view storeCfg storeProofs partitionLinkedProg_ext
      rfl rfl storeBase_wf view_startOk (.ptr ⟨.glob view.g, []⟩) "vl_" al
      partitionLinkedProg_wf partitionLinkedProg_c17Ok partitionLinkedProg_printable_normPrint
      partitionLinkedProg_progLinked
      (fname := "partition_new") (fd := partitionNewFn) (by rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (by rfl)
      (c := 0) (Or.inr (by decide)) hrun
      partitionLinkedProg_lk_partitionNew hinst hrargs
  exact ⟨cp, hpc, hcst, v, s', hpost, hres⟩

/-- Specialization of `partition_new_c17_start` when the allocator grants the initial
`Partition` request: `vl_partition_new(&g_Db)` returns `true` and leaves exactly one
live `Partition` (row `0`) with every other pool, free list, index, and array empty. -/
theorem partition_new_c17_start_granted
    (al : CSubset.Alloc)
    (hgrant : al.grant [] ⟨.strct "Partition", none⟩ = true)
    {cargs : List CSem.Val}
    (hrargs : Forall₂ ValRep cargs [.ptr ⟨.glob view.g, []⟩]) :
    ∃ cp, parseC partitionLinkedProg.hosts
        (Parse.headerBody (Codegen.header partitionLinkedProg))
        (Parse.implBody partitionLinkedProg.structs (Codegen.impl partitionLinkedProg)) = some cp ∧
      cStartMem? cp al CHost.none [] = some (cStartMem cp al CHost.none []) ∧
      ∃ s' : WfState view,
        s'.view.live p_Partition (.glob view.g) = [0] ∧
        (∀ t o, (t ≠ p_Partition ∨ o ≠ .glob view.g) → s'.view.live t o = []) ∧
        (∀ t o, s'.view.free t o = []) ∧
        (∀ k o, s'.view.ix k o = []) ∧
        (∀ c o, s'.view.ary c o = [] ∧ s'.view.ablk c o = none ∧ s'.view.amax c o = 0) ∧
        ((∃ m' cm' cr ht',
            CCallFun cp (cStartMem cp al CHost.none []) "vl_partition_new" cargs (.ok cm' cr) ∧
            HtLe startHeapTypes ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (.bool true)) ∧
            MemTyped partitionLinkedProg ht' m' ∧
            AllSizesOk partitionLinkedProg ht' ∧
            GAbs view m' s'.1) ∨
         (∃ k, CCallFun cp (cStartMem cp al CHost.none []) "vl_partition_new" cargs (.trap k) ∧
            Soft k)) := by
  obtain ⟨cp, hpc, hcst, v, s', hpost, hres⟩ := partition_new_c17_start al hrargs
  rcases hpost with ⟨href, _, _⟩ | ⟨_, hv, hlive, hother, hfree, hix, hary⟩
  · rw [hgrant] at href; cases href
  · subst hv
    refine ⟨cp, hpc, hcst, s', hlive, hother, hfree, hix, hary, ?_⟩
    rcases hres with ⟨m', cm', cr, ht', hcc, hle, hmr, hcr, hmt, has, hA, _⟩ | htrap
    · exact Or.inl ⟨m', cm', cr, ht', hcc, hle, hmr, hcr, hmt, has, hA⟩
    · exact Or.inr htrap

/-! ## 6. Index Buffer Release & Book Deletion Client (`book_reserve_release`) -/

def op_rsvBookOrder : ESig.Op := .ixReserveMaybe i_Book_ind_order
def op_relBookOrder : ESig.Op := .ixRelease i_Book_ind_order
def op_delBook      : ESig.Op := .poolDelete p_Book

/-- VLang function `book_reserve_release`:
1. Reserves 4 buckets in `Book.ind_order` (`ixReserveMaybe i_Book_ind_order`); returns `false` on refusal.
2. Inserts a live `Order` into `Book.ind_order` (`ixInsert`, allocator-free).
3. Removes the `Order` from `Book.ind_order` (`ixRemove`, leaving it empty).
4. Releases `Book.ind_order`'s bucket buffer (`ixRelease`, returning the block to the allocator).
5. Deletes the `Book` row back to `Partition.book` (`poolDelete p_Book`, permitted because
   `ixRelease` established `ownedIxsUnallocB`) and returns `true`. -/
def bookReserveReleaseFn : VLang.FunDef ESig where
  name   := "book_reserve_release"
  params := [("part", .h p_Partition), ("book", .h p_Book), ("ord", .h p_Order)]
  locals := [("ok", .bool)]
  ret    := .bool
  body   := VLang.Stmt.block [
    .op (some "ok") op_rsvBookOrder [.var "book", .lit 4],
    .ite (.not (.var "ok")) (.ret (.blit false)) .skip,
    .op none op_insBookOrder [.var "book", .var "ord"],
    .op none op_remBookOrder [.var "book", .var "ord"],
    .op none op_relBookOrder [.var "book"],
    .op none op_delBook [.var "part", .var "book"],
    .ret (.blit true)
  ]

def bookReleaseProg : VLang.Program ESig := ⟨[bookReserveReleaseFn]⟩

/-- The single allocator request made when reserving 4 buckets in `Book.ind_order`. -/
def bookOrderReq : CSubset.AllocReq := ⟨.ptr (.strct "Order"), some 4⟩

/-- Exact postcondition of `book_reserve_release` on `GState view`:
- On refusal (`false`): database unchanged, `ah' = .refuse bookOrderReq :: ah`, `next' = next`.
- On grant (`true`): `Book` row `bk` is deleted back to `part`'s free list, `Book.ind_order` is
  released (`cap = 0`, `iblk = none`), and the allocator history records the exact paired
  allocation and free `.free st.next :: .alloc bookOrderReq st.next :: st.ah` (zero blocks lost). -/
def BookReserveReleasePost (st : GState view) (part bk : Nat)
    (v : VLang.Val (Fin view.np)) (st' : GState view) : Prop :=
  (st.al.grant st.ah bookOrderReq = false ∧
    v = .bool false ∧
    st'.db = st.db ∧
    st'.al = st.al ∧
    st'.ah = .refuse bookOrderReq :: st.ah ∧
    st'.next = st.next) ∨
  (st.al.grant st.ah bookOrderReq = true ∧
    v = .bool true ∧
    st'.db = view.deallocAt st.db p_Book (.row part) bk ∧
    st'.al = st.al ∧
    st'.ah = .free st.next :: .alloc bookOrderReq st.next :: st.ah ∧
    st'.next = st.next + 1)

private theorem poolDelOk_Book : storeCfg.poolDelOk p_Book = true := rfl

private theorem ownedPoolsEmptyB_Book (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedPoolsEmptyB view db p_Book b = true := by
  have hall : (List.finRange view.np).all
      (fun t' => (view.poolOwn t').parentPool != some p_Book) = true := by decide
  simp only [ownedPoolsEmptyB, List.all_eq_true]
  intro t' ht'
  have hne : (view.poolOwn t').parentPool ≠ some p_Book := by
    have := List.all_eq_true.mp hall t' ht'
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem ownedTarysUnallocB_Book (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedTarysUnallocB view db p_Book b = true := by
  have hall : view.tarys.all (fun cw => cw.2.parentPool != some p_Book) = true := by decide
  simp only [ownedTarysUnallocB, List.all_eq_true]
  intro cw hcw
  have hne : cw.2.parentPool ≠ some p_Book := by
    have := List.all_eq_true.mp hall cw hcw
    simpa using this
  simp [ownedObjsOfRow_nil_of_parent_ne hne]

private theorem storeRun_eq_runRaw (s : WfState view) (op : ESig.Op)
    (vs : List (VLang.Val (Fin view.np)))
    (hpre : Store.pre (G := ESig) (S := WfState view) s.view op vs = true) :
    (Store.run (G := ESig) s op vs).1.1 = (GStore.runRaw view storeCfg s.1 op (vs.map toGVal)).1 ∧
    (Store.run (G := ESig) s op vs).2 = (GStore.runRaw view storeCfg s.1 op (vs.map toGVal)).2.map ofGVal := by
  have hpre' : GStore.pre view storeCfg s.1.db op (vs.map toGVal) = true := hpre
  simp [Store.run, GStore.run, hpre']

private theorem ixBookOrder_elem : (view.ixc i_Book_ind_order).elem = "Order" := rfl
private theorem ixBookOrder_noGrow : (view.ix i_Book_ind_order).noGrow = false := rfl
private theorem ixBookOrder_strKey : (view.ix i_Book_ind_order).strKey = none := rfl
private theorem rsvKind_Book_ind_order :
    (IxMeta.thash th_Book_ind_order).rsvKind = some .thash := rfl
private theorem ixBookOrder_insN (db : Amcc.View.State view.np view.ni) (ord : Nat) :
    (view.ix i_Book_ind_order).insN (view.key db i_Book_ind_order) [] ord = [ord] := rfl
private theorem nextPow2Ge4_4 : Amcc.Gen.ThashC.nextPow2Ge4 4 = 4 := by decide

/-- **VLang-level specification of `book_reserve_release`**:
reserves `Book.ind_order`, inserts and removes `ord`, releases `Book.ind_order`, and
deletes the `Book` row, proving that on grant the database is `view.deallocAt s.view p_Book (.row part) bk`
and the allocator history is `.free s.1.next :: .alloc bookOrderReq s.1.next :: s.1.ah` (zero blocks lost). -/
theorem book_reserve_release_spec (s : WfState view) (part bk ord : Nat)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ s.view.live p_Book (.row part))
    (hord : ord ∈ view.allLive s.view p_Order)
    (hord_out : ∀ o, ord ∉ s.view.ix i_Book_ind_order o)
    (hbk_out : ∀ k o, bk ∉ s.view.ix k o)
    (hbk_ix0 : ownedIxsEmptyB view s.view p_Book bk = true)
    (hbk_ixU : ownedIxsUnallocB view s.view p_Book bk = true)
    (hbk_cap0 : s.view.cap i_Book_ind_order (.row bk) = 0) :
    ∃ v s',
      VLang.runEntry bookReleaseProg 20 "book_reserve_release"
        [.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] s = .ok (v, s') ∧
      BookReserveReleasePost s.1 part bk v s'.1 := by
  have hbkAll : bk ∈ view.allLive s.view p_Book := s.dbInv.mem_allLive_of_live view hbk
  have hix0 : s.view.ix i_Book_ind_order (.row bk) = [] :=
    ownedIxsEmptyB_of_dbInv view s.dbInv hbkAll hbk_ix0 i_Book_ind_order (.row bk) rfl
  have hiblk0 : s.view.iblk i_Book_ind_order (.row bk) = none :=
    ownedIxsUnallocB_of_dbInv view s.dbInv hbkAll hbk_ixU i_Book_ind_order (.row bk)
      ⟨bk, hbkAll, rfl⟩ rfl
  have hix0' : s.1.db.ix i_Book_ind_order (.row bk) = [] := hix0
  have hcap0' : s.1.db.cap i_Book_ind_order (.row bk) = 0 := hbk_cap0
  have hiblk0' : s.1.db.iblk i_Book_ind_order (.row bk) = none := hiblk0
  have hrLit4 : VLang.ranged (G := ESig) 4 = .ok (.int 4) := by
    simp [VLang.ranged, VLang.leI, ESig, amccSig]
  have hreqEq : ixGrowthReq (view.ixc i_Book_ind_order) .thash 0 4 = bookOrderReq := by
    simp [ixGrowthReq, bookOrderReq, ixBookOrder_elem, nextPow2Ge4_4]
  have hcapEq : ixGrowthCap .thash 0 4 = 4 := by decide
  -- Step 1: ixReserveMaybe i_Book_ind_order [bk, 4]
  have hpre1 : Store.pre (G := ESig) (S := WfState view) s.view op_rsvBookOrder
      [.h p_Book (some bk), .int 4] = true := by
    simp [Store.pre, GStore.pre, op_rsvBookOrder, ixMeta_Book_ind_order, rsvKind_Book_ind_order,
      own_Book_ind_order, toGVal, parseOwnArg, parseNatVal, ixReserveMaybe_pre, ownObj,
      isOwnerB, hbkAll]
  cases hr1 : Store.run (G := ESig) s op_rsvBookOrder [.h p_Book (some bk), .int 4] with
  | mk s1 res1 =>
    have h1 := storeRun_eq_runRaw s op_rsvBookOrder [.h p_Book (some bk), .int 4] hpre1
    rw [hr1] at h1; dsimp only at h1
    have hraw1 : GStore.runRaw view storeCfg s.1 op_rsvBookOrder
        ([.h p_Book (some bk), .int 4].map toGVal) =
        let r := ixReserveMaybe_run view i_Book_ind_order .thash s.1 (.row bk) 4
        (r.1, some (.bool r.2)) := by
      simp [GStore.runRaw, op_rsvBookOrder, ixMeta_Book_ind_order, rsvKind_Book_ind_order,
        own_Book_ind_order, toGVal, parseOwnArg, parseNatVal]
    cases hgr : s.1.al.grant s.1.ah bookOrderReq with
    | false =>
      have hrsv1 : ixReserveMaybe_run view i_Book_ind_order .thash s.1 (.row bk) 4 =
          ({ s.1 with ah := .refuse bookOrderReq :: s.1.ah }, false) := by
        simp [ixReserveMaybe_run, own_Book_ind_order, ownObj, hcap0', hreqEq, hgr]
      have hs1_eq : s1.1 = { s.1 with ah := .refuse bookOrderReq :: s.1.ah } := by
        rw [h1.1, hraw1, hrsv1]
      have hres1 : res1 = some (.bool false) := by rw [h1.2, hraw1, hrsv1]; rfl
      have hrunOp1 : VLang.runOp (G := ESig) s op_rsvBookOrder [.h p_Book (some bk), .int 4] =
          .ok (s1, some (.bool false)) := runOp_ok rfl hpre1 (hres1 ▸ hr1) rfl
      refine ⟨.bool false, s1, ?_, Or.inl ⟨hgr, rfl, ?_, ?_, ?_, ?_⟩⟩
      · simp [VLang.runEntry, bookReleaseProg, VLang.lookupFun, bookReserveReleaseFn,
          VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt,
          VLang.evalExpr, hrLit4, VLang.lookupVar, hrunOp1, VLang.bindResult, VLang.setVar,
          VLang.asBool, bind, Except.bind, Functor.map, Except.map]
      · rw [hs1_eq]
      · rw [hs1_eq]
      · rw [hs1_eq]
      · rw [hs1_eq]
    | true =>
      have hrsv1 : ixReserveMaybe_run view i_Book_ind_order .thash s.1 (.row bk) 4 =
          ({ db := s.1.db.setIxCB i_Book_ind_order (.row bk) [] 4 (some s.1.next)
             al := s.1.al
             ah := .alloc bookOrderReq s.1.next :: s.1.ah
             next := s.1.next + 1 }, true) := by
        simp [ixReserveMaybe_run, own_Book_ind_order, ownObj, hcap0',
          hreqEq, hcapEq, hgr, hix0', hiblk0', ixGrowthAh, Amcc.Gen.ThashC.rsvGrowthAh]
      have hs1_eq : s1.1 =
          { db := s.1.db.setIxCB i_Book_ind_order (.row bk) [] 4 (some s.1.next)
            al := s.1.al
            ah := .alloc bookOrderReq s.1.next :: s.1.ah
            next := s.1.next + 1 } := by
        rw [h1.1, hraw1, hrsv1]
      have hres1 : res1 = some (.bool true) := by rw [h1.2, hraw1, hrsv1]; rfl
      have hrunOp1 : VLang.runOp (G := ESig) s op_rsvBookOrder [.h p_Book (some bk), .int 4] =
          .ok (s1, some (.bool true)) := runOp_ok rfl hpre1 (hres1 ▸ hr1) rfl
      have hs1_db : s1.view = s.view.setIxCB i_Book_ind_order (.row bk) [] 4 (some s.1.next) := by
        show s1.1.db = _; rw [hs1_eq]; rfl
      have hs1_live : s1.view.live = s.view.live := by rw [hs1_db]; rfl
      have hbk1 : bk ∈ view.allLive s1.view p_Book := by simpa [VSch.allLive, hs1_live] using hbkAll
      have hord1 : ord ∈ view.allLive s1.view p_Order := by simpa [VSch.allLive, hs1_live] using hord
      have hord_out1 : ∀ o, ord ∉ s1.view.ix i_Book_ind_order o := by
        intro o hm; rw [hs1_db] at hm; simp only [State.setIxCB] at hm
        split at hm
        · cases hm
        · exact hord_out o hm
      have hix1 : s1.view.ix i_Book_ind_order (.row bk) = [] := by rw [hs1_db]; simp [State.setIxCB]
      have hcap1 : s1.view.cap i_Book_ind_order (.row bk) = 4 := by rw [hs1_db]; simp [State.setIxCB]
      -- Step 2: ixInsert i_Book_ind_order [bk, ord]
      have hpre2 : Store.pre (G := ESig) (S := WfState view) s1.view op_insBookOrder
          [.h p_Book (some bk), .h p_Order (some ord)] = true := by
        have hni := notInIxB_of_forall hord_out1
        have hok : okBoundB view s1.view i_Book_ind_order (.row bk) = true := by
          simp [okBoundB, ixBookOrder_noGrow, hix1, hcap1]
        have hfit : fitB view s1.view i_Book_ind_order (.row bk) ord = true := by
          simp [fitB, ixBookOrder_strKey, hix1]
        simp [Store.pre, GStore.pre, op_insBookOrder, ixMeta_Book_ind_order, own_Book_ind_order,
          elem_Book_ind_order, toGVal, parseOwnArg, parseHandleVal, ixInsert_pre, ownObj,
          isOwnerB, hbk1, hord1, hni, hok, hfit]
      cases hr2 : Store.run (G := ESig) s1 op_insBookOrder
          [.h p_Book (some bk), .h p_Order (some ord)] with
      | mk s2 res2 =>
        have h2 := storeRun_eq_runRaw s1 op_insBookOrder
          [.h p_Book (some bk), .h p_Order (some ord)] hpre2
        rw [hr2] at h2; dsimp only at h2
        have hraw2 : GStore.runRaw view storeCfg s1.1 op_insBookOrder
            ([.h p_Book (some bk), .h p_Order (some ord)].map toGVal) =
            ({ s1.1 with db := s1.1.db.setIx i_Book_ind_order (.row bk) [ord] }, none) := by
          simp [GStore.runRaw, op_insBookOrder, own_Book_ind_order, elem_Book_ind_order,
            toGVal, parseOwnArg, parseHandleVal, ixInsert_run, ownObj,
            show s1.1.db.ix i_Book_ind_order (.row bk) = [] from hix1, ixBookOrder_insN]
        have hs2_eq : s2.1 = { s1.1 with db := s1.1.db.setIx i_Book_ind_order (.row bk) [ord] } := by
          rw [h2.1, hraw2]
        have hres2 : res2 = none := by rw [h2.2, hraw2]; rfl
        have hrunOp2 : VLang.runOp (G := ESig) s1 op_insBookOrder
            [.h p_Book (some bk), .h p_Order (some ord)] = .ok (s2, none) :=
          runOp_ok rfl hpre2 (hres2 ▸ hr2) trivial
        have hs2_db : s2.view = s1.view.setIx i_Book_ind_order (.row bk) [ord] := by
          show s2.1.db = _; rw [hs2_eq]; rfl
        have hs2_live : s2.view.live = s.view.live := by rw [hs2_db]; exact hs1_live
        have hbk2 : bk ∈ view.allLive s2.view p_Book := by simpa [VSch.allLive, hs2_live] using hbkAll
        have hix2 : s2.view.ix i_Book_ind_order (.row bk) = [ord] := by
          rw [hs2_db]; simp [State.setIx, State.setIxC]
        -- Step 3: ixRemove i_Book_ind_order [bk, ord]
        have hpre3 : Store.pre (G := ESig) (S := WfState view) s2.view op_remBookOrder
            [.h p_Book (some bk), .h p_Order (some ord)] = true := by
          simp [Store.pre, GStore.pre, op_remBookOrder, ixMeta_Book_ind_order, own_Book_ind_order,
            elem_Book_ind_order, toGVal, parseOwnArg, parseHandleVal, ixRemove_pre, ownObj,
            isOwnerB, hbk2, hix2]
        cases hr3 : Store.run (G := ESig) s2 op_remBookOrder
            [.h p_Book (some bk), .h p_Order (some ord)] with
        | mk s3 res3 =>
          have h3 := storeRun_eq_runRaw s2 op_remBookOrder
            [.h p_Book (some bk), .h p_Order (some ord)] hpre3
          rw [hr3] at h3; dsimp only at h3
          have hraw3 : GStore.runRaw view storeCfg s2.1 op_remBookOrder
              ([.h p_Book (some bk), .h p_Order (some ord)].map toGVal) =
              ({ s2.1 with db := s2.1.db.setIx i_Book_ind_order (.row bk) [] }, none) := by
            simp [GStore.runRaw, op_remBookOrder, own_Book_ind_order, elem_Book_ind_order,
              toGVal, parseOwnArg, parseHandleVal, ixRemove_run, ownObj,
              show s2.1.db.ix i_Book_ind_order (.row bk) = [ord] from hix2]
          have hs3_eq : s3.1 = { s2.1 with db := s2.1.db.setIx i_Book_ind_order (.row bk) [] } := by
            rw [h3.1, hraw3]
          have hres3 : res3 = none := by rw [h3.2, hraw3]; rfl
          have hrunOp3 : VLang.runOp (G := ESig) s2 op_remBookOrder
              [.h p_Book (some bk), .h p_Order (some ord)] = .ok (s3, none) :=
            runOp_ok rfl hpre3 (hres3 ▸ hr3) trivial
          have hs3_db : s3.view = s2.view.setIx i_Book_ind_order (.row bk) [] := by
            show s3.1.db = _; rw [hs3_eq]; rfl
          have hs3_live : s3.view.live = s.view.live := by rw [hs3_db]; exact hs2_live
          have hbk3 : bk ∈ view.allLive s3.view p_Book := by simpa [VSch.allLive, hs3_live] using hbkAll
          have hix3 : s3.view.ix i_Book_ind_order (.row bk) = [] := by
            rw [hs3_db]; simp [State.setIx, State.setIxC]
          have hiblk3 : s3.1.db.iblk i_Book_ind_order (.row bk) = some s.1.next := by
            show s3.view.iblk i_Book_ind_order (.row bk) = some s.1.next
            rw [hs3_db, hs2_db, hs1_db]
            simp [State.setIx, State.setIxC, State.setIxCB]
          -- Step 4: ixRelease i_Book_ind_order [bk]
          have hpre4 : Store.pre (G := ESig) (S := WfState view) s3.view op_relBookOrder
              [.h p_Book (some bk)] = true := by
            simp [Store.pre, GStore.pre, op_relBookOrder, ixMeta_Book_ind_order, rsvKind_Book_ind_order,
              own_Book_ind_order, toGVal, parseOwnArg, ixRelease_pre, ownObj, isOwnerB, hbk3, hix3]
          cases hr4 : Store.run (G := ESig) s3 op_relBookOrder [.h p_Book (some bk)] with
          | mk s4 res4 =>
            have h4 := storeRun_eq_runRaw s3 op_relBookOrder [.h p_Book (some bk)] hpre4
            rw [hr4] at h4; dsimp only at h4
            have hraw4 : GStore.runRaw view storeCfg s3.1 op_relBookOrder
                ([.h p_Book (some bk)].map toGVal) =
                ({ s3.1 with
                   db := s3.1.db.setIxCB i_Book_ind_order (.row bk) [] 0 none
                   ah := .free s.1.next :: s3.1.ah }, none) := by
              simp [GStore.runRaw, op_relBookOrder, ixMeta_Book_ind_order, rsvKind_Book_ind_order,
                own_Book_ind_order, toGVal, parseOwnArg, ixRelease_run, ownObj, hiblk3]
            have hs4_eq : s4.1 =
                { s3.1 with
                  db := s3.1.db.setIxCB i_Book_ind_order (.row bk) [] 0 none
                  ah := .free s.1.next :: s3.1.ah } := by
              rw [h4.1, hraw4]
            have hres4 : res4 = none := by rw [h4.2, hraw4]; rfl
            have hrunOp4 : VLang.runOp (G := ESig) s3 op_relBookOrder [.h p_Book (some bk)] =
                .ok (s4, none) := runOp_ok rfl hpre4 (hres4 ▸ hr4) trivial
            -- After ixRelease, s4.view is literally restored to s.view!
            have hs4_db : s4.view = s.view := by
              show s4.1.db = s.1.db
              rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
              dsimp only
              cases hdb : s.1.db
              simp only [hdb] at hix0' hcap0' hiblk0'
              simp only [State.setIxCB, State.setIx, State.setIxC, State.mk.injEq, true_and, and_true]
              refine ⟨funext fun k => funext fun o => ?_,
                      funext fun k => funext fun o => ?_,
                      funext fun k => funext fun o => ?_⟩
              · by_cases h : k = i_Book_ind_order ∧ o = .row bk
                · obtain ⟨rfl, rfl⟩ := h; simp [hix0']
                · simp [h]
              · by_cases h : k = i_Book_ind_order ∧ o = .row bk
                · obtain ⟨rfl, rfl⟩ := h; simp [hcap0']
                · simp [h]
              · by_cases h : k = i_Book_ind_order ∧ o = .row bk
                · obtain ⟨rfl, rfl⟩ := h; simp [hiblk0']
                · simp [h]
            -- Step 5: poolDelete p_Book [part, bk]
            have hpre5 : Store.pre (G := ESig) (S := WfState view) s4.view op_delBook
                [.h p_Partition (some part), .h p_Book (some bk)] = true := by
              rw [hs4_db]
              have hni := notInAnyIxB_of_forall hbk_out
              have hot := ownedTarysUnallocB_Book s.view bk
              have hop := ownedPoolsEmptyB_Book s.view bk
              simp [Store.pre, GStore.pre, op_delBook, poolDelOk_Book, poolOwn_Book,
                toGVal, parseOwnArg, parseHandleVal, poolDelete_pre, ownObj, isOwnerB,
                show view.allLive s.view p_Partition = s.view.live p_Partition (.glob view.g) from rfl,
                hpart, hbk, hni, hbk_ix0, hbk_ixU, hot, hop]
            cases hr5 : Store.run (G := ESig) s4 op_delBook
                [.h p_Partition (some part), .h p_Book (some bk)] with
            | mk s5 res5 =>
              have h5 := storeRun_eq_runRaw s4 op_delBook
                [.h p_Partition (some part), .h p_Book (some bk)] hpre5
              rw [hr5] at h5; dsimp only at h5
              have hraw5 : GStore.runRaw view storeCfg s4.1 op_delBook
                  ([.h p_Partition (some part), .h p_Book (some bk)].map toGVal) =
                  ({ s4.1 with db := view.deallocAt s4.1.db p_Book (.row part) bk }, none) := by
                simp [GStore.runRaw, op_delBook, poolOwn_Book, toGVal, parseOwnArg,
                  parseHandleVal, poolDelete_run, ownObj]
              have hs5_eq : s5.1 = { s4.1 with db := view.deallocAt s4.1.db p_Book (.row part) bk } := by
                rw [h5.1, hraw5]
              have hres5 : res5 = none := by rw [h5.2, hraw5]; rfl
              have hrunOp5 : VLang.runOp (G := ESig) s4 op_delBook
                  [.h p_Partition (some part), .h p_Book (some bk)] = .ok (s5, none) :=
                runOp_ok rfl hpre5 (hres5 ▸ hr5) trivial
              refine ⟨.bool true, s5, ?_, Or.inr ⟨hgr, rfl, ?_, ?_, ?_, ?_⟩⟩
              · simp [VLang.runEntry, bookReleaseProg, VLang.lookupFun, bookReserveReleaseFn,
                  VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt,
                  VLang.evalExpr, hrLit4, VLang.lookupVar, hrunOp1, hrunOp2, hrunOp3, hrunOp4,
                  hrunOp5, VLang.bindResult, VLang.setVar, VLang.asBool, bind, Except.bind,
                  Functor.map, Except.map]
              · show s5.1.db = view.deallocAt s.1.db p_Book (.row part) bk
                rw [hs5_eq]; exact congrArg (fun db => view.deallocAt db p_Book (.row part) bk) hs4_db
              · rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
              · rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
              · rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]

/-- **Verified-allocator restoration corollary for `book_reserve_release`**:
under any `Valloc.Heap` instance `H` via `Amcc.Alloc.ofValloc`, when the reserve is granted
for the fresh block `s.1.next`, running `book_reserve_release` leaves the verified heap's
live block list, pools, and block placement map **identical** to before the reserve (no block lost). -/
theorem book_reserve_release_valloc_restored {H : Type} [Valloc.Heap H]
    (route : CSubset.AllocReq → Amcc.Alloc.Route) (init : Amcc.Alloc.VState H)
    {n al : Nat} (hroute : route bookOrderReq = .heap n al)
    (s : WfState view) (part bk ord : Nat)
    (hal : s.1.al = Amcc.Alloc.ofValloc route init)
    (hgr : (Amcc.Alloc.ofValloc route init).grant s.1.ah bookOrderReq = true)
    (hpl : ((Amcc.Alloc.vmachine route init).run s.1.ah).place s.1.next = none)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ s.view.live p_Book (.row part))
    (hord : ord ∈ view.allLive s.view p_Order)
    (hord_out : ∀ o, ord ∉ s.view.ix i_Book_ind_order o)
    (hbk_out : ∀ k o, bk ∉ s.view.ix k o)
    (hbk_ix0 : ownedIxsEmptyB view s.view p_Book bk = true)
    (hbk_ixU : ownedIxsUnallocB view s.view p_Book bk = true)
    (hbk_cap0 : s.view.cap i_Book_ind_order (.row bk) = 0) :
    ∃ s',
      VLang.runEntry bookReleaseProg 20 "book_reserve_release"
        [.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] s =
        .ok (.bool true, s') ∧
      s'.view = view.deallocAt s.view p_Book (.row part) bk ∧
      let st0 := (Amcc.Alloc.vmachine route init).run s.1.ah
      let st1 := (Amcc.Alloc.vmachine route init).run s'.1.ah
      (Valloc.Heap.view st1.heap).live = (Valloc.Heap.view st0.heap).live ∧
      st1.pools = st0.pools ∧
      st1.place = st0.place := by
  obtain ⟨v, s', hrun, hpost⟩ :=
    book_reserve_release_spec s part bk ord hpart hbk hord hord_out hbk_out hbk_ix0 hbk_ixU hbk_cap0
  rcases hpost with ⟨href, _⟩ | ⟨_, rfl, hdb, _, hah, _⟩
  · rw [hal, hgr] at href; cases href
  · refine ⟨s', hrun, hdb, ?_⟩
    rw [hah]
    exact Amcc.Alloc.vmachine_free_alloc_heap route init s.1.ah bookOrderReq hroute hgr hpl

/-- Compiled CSubset function for `book_reserve_release`. -/
def compiledBookReserveReleaseFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs bookReleaseProg) bookReserveReleaseFn).get
    (by decide)

theorem cFun_bookReserveRelease :
    cFun (amccTarget view storeCfg) (progSigs bookReleaseProg) bookReserveReleaseFn =
      some compiledBookReserveReleaseFun := by
  decide

/-- Full linked CSubset program: `exchange.ssim` + generated generic-store shims +
`vl_book_reserve_release`. -/
def bookReleaseLinkedProg : CSubset.Program :=
  linkProg (storeProg view storeCfg) [compiledBookReserveReleaseFun]

theorem bookReleaseLinkedProg_ext : ExtOf (storeProg view storeCfg) bookReleaseLinkedProg :=
  extOf_linkProg (storeProg view storeCfg) [compiledBookReserveReleaseFun]

theorem bookReleaseLinkedProg_wf : bookReleaseLinkedProg.wf = true :=
  wf_of_wfFast (by decide)

theorem bookReleaseLinkedProg_lk_bookReserveRelease :
    CSubset.lookupFun bookReleaseLinkedProg "vl_book_reserve_release" =
      .ok compiledBookReserveReleaseFun := by
  have hpw := (wf_unpack bookReleaseLinkedProg_wf).2.2.1
  have hnm : compiledBookReserveReleaseFun.name = "vl_book_reserve_release" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledBookReserveReleaseFun]) hpw (by simp)

theorem bookReleaseLinkedProg_progLinked :
    ProgLinked (amccTarget view storeCfg) bookReleaseProg bookReleaseLinkedProg := by
  intro fd hmem
  simp only [bookReleaseProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨compiledBookReserveReleaseFun, cFun_bookReserveRelease,
    bookReleaseLinkedProg_lk_bookReserveRelease⟩

theorem compiledBookReserveReleaseFun_c17Ok : shimC17Ok compiledBookReserveReleaseFun = true := by
  decide

theorem bookReleaseLinkedProg_c17Ok : C17Ok bookReleaseLinkedProg = true :=
  c17Ok_withShims storeProg_c17Ok bookReleaseLinkedProg_wf (by
    intro fd hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact compiledBookReserveReleaseFun_c17Ok)

theorem bookReleaseLinkedProg_printable_normPrint :
    PrintableOkFast (Codegen.PrintParseProof.normPrint bookReleaseLinkedProg) = true := by
  decide

/-- **End-to-end ISO C17 theorem for `vl_book_reserve_release` on `exchange.ssim`**:
transfers `book_reserve_release_spec` (including exact allocator-history restoration
`m'.ah = .free m.next :: .alloc bookOrderReq m.next :: m.ah` on grant via `GAbs view m' s'.1`)
to the printed ISO C17 program `bookReleaseLinkedProg` (`CSem.CCallFun`) with zero C17 UB. -/
theorem book_reserve_release_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem)
    (part bk ord : Nat)
    (hA : GAbs view m s.1)
    (hpart : part ∈ s.view.live p_Partition (.glob view.g))
    (hbk : bk ∈ s.view.live p_Book (.row part))
    (hord : ord ∈ view.allLive s.view p_Order)
    (hord_out : ∀ o, ord ∉ s.view.ix i_Book_ind_order o)
    (hbk_out : ∀ k o, bk ∉ s.view.ix k o)
    (hbk_ix0 : ownedIxsEmptyB view s.view p_Book bk = true)
    (hbk_ixU : ownedIxsUnallocB view s.view p_Book bk = true)
    (hbk_cap0 : s.view.cap i_Book_ind_order (.row bk) = 0)
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped bookReleaseLinkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped bookReleaseLinkedProg ht m)
    (has : AllSizesOk bookReleaseLinkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy bookReleaseLinkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledBookReserveReleaseFun.params.map Prod.snd)) :
    ∃ cp, parseC bookReleaseLinkedProg.hosts
        (Parse.headerBody (Codegen.header bookReleaseLinkedProg))
        (Parse.implBody bookReleaseLinkedProg.structs (Codegen.impl bookReleaseLinkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        BookReserveReleasePost s.1 part bk v s'.1 ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_book_reserve_release" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped bookReleaseLinkedProg ht' m' ∧ AllSizesOk bookReleaseLinkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := ESig) v) ∨
         (∃ k, CCallFun cp cm "vl_book_reserve_release" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ :=
    book_reserve_release_spec s part bk ord hpart hbk hord hord_out hbk_out hbk_ix0 hbk_ixU hbk_cap0
  have hargs : ∀ x ∈ ([.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] :
      List (VLang.Val (Fin view.np))), VOk (G := ESig) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> trivial
  have hbp : VLang.bindParams bookReserveReleaseFn.params
      [.h p_Partition (some part), .h p_Book (some bk), .h p_Order (some ord)] =
      .ok [("part", .h p_Partition (some part)), ("book", .h p_Book (some bk)),
           ("ord", .h p_Order (some ord))] := rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs bookReleaseLinkedProg_ext instV "vl_"
      bookReleaseLinkedProg_wf bookReleaseLinkedProg_c17Ok bookReleaseLinkedProg_printable_normPrint
      bookReleaseLinkedProg_progLinked
      (fname := "book_reserve_release") (fd := bookReserveReleaseFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun
      bookReleaseLinkedProg_lk_bookReserveRelease
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

end VLang.ExchangeStoreClient
