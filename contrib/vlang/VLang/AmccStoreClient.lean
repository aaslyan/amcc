import VLang.AmccStore
import Generated.CommitterStore
import Amcc.Gen.C17Safety

/-!
# First End-to-End Generic-Store VLang Client on `committer.ssim`

Exercises the full stack using the **auto-generated** `Generated.CommitterStore`
(`storeCfg`, `storeProofs`, `storeProg_wf`, `storeProg_c17Ok`, and named pool,
`Tary`, field, array-field, and index aliases — zero hand-written `StoreCfg` or
`StoreProofs` boilerplate):

1. **`committer_all_pools_flat`** — mechanically verifies `view.flatB t = true` on all 6
   pools of `committer.ssim` (`replica_pool`, `seg_pool`, `six_pool`, `chunk_pool`,
   `boundary_pool`, `pin_pool`).
2. **`reserveAppendIndexFn` (`reserve_append_index`)** — allocates a fresh `Seg` from
   `seg_pool`, reserves 1 entry in `Seg.hdr`, **deletes the fresh `Seg` via `poolDelete p_Seg`
   if the array reserve is refused** (leaving no live row leaked), otherwise appends a header,
   writes `epoch`, `stream_id`, `payload_len`, and `Seg.base`, and inserts the segment into
   `Replica.tr_seg`.
3. **`releaseAndDeleteSegFn` (`release_and_delete_seg`)** — releases a `Seg`'s `Seg.hdr`
   `Tary` block via `aryRelease a_Seg_hdr` and deletes the segment via `poolDelete p_Seg`,
   demonstrating how `aryRelease` establishes `ownedTarysUnallocB` for row deletion.
4. **`reserve_append_index_spec` & `release_and_delete_seg_spec`** — pure VLang-level
   functional contracts proved solely from `VLang.Store.law` and `amccStore_dbInv` (never
   mentioning C memory or allocator):
   - on `reserve_append_index` refusal, returns `null` with `db'.live = db.live`,
     `db'.ix = db.ix`, and every live row's fields and arrays unchanged (zero leaked rows);
   - on `reserve_append_index` grant, returns a **fresh** segment `b` (`∀ t', b ∉ db.live t'`),
     live in `seg_pool`, with `Seg.base = base`, 1 `Seg.hdr` entry with the written fields,
     sorted insertion into `Replica.tr_seg`, and full frame outside `seg_pool`, `b`, and
     `(r, tr_seg)`;
   - on `release_and_delete_seg`, releases `Seg.hdr` and removes `seg` from `seg_pool` with
     full frame.
5. **Compilation, linking, `Iface.liftExt`, `C17Ok`, `WfFast`, `PrintableOkFast ∘ normPrint`,
   and end-to-end ISO C17 transfer (`reserve_append_index_c17`, `release_and_delete_seg_c17`)** —
   compiles `clientProg` to CSubset, links it onto `storeProg view storeCfg`, lifts `amccIface`
   via `liftExt`, proves `wf`, `C17Ok` (reusing `storeProg_c17Ok` + `c17Ok_withShims`), and
   `PrintableOkFast (normPrint linkedProg)` in the Lean kernel, and transfers both specs all
   the way to the printed ISO C17 program (`CSem.CCallFun`) via `compile_correct_c17_normPrint`
   with zero C17 undefined behavior.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace VLang.AmccStoreClient

open Amcc.Logic Amcc.View Amcc.View.GStore VLang VLang.Compile VLang.AmccStore
  Generated.committer Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof
  Codegen.FastCheck

/-! ## 1. Schema Verification & Generated Store Aliases (`Generated.CommitterStore`) -/

/-- Every one of the 6 pools in `committer.ssim` satisfies `view.flatB t = true`. -/
theorem committer_all_pools_flat : ∀ t : Fin view.np, view.flatB t = true := by
  decide

abbrev CSig := amccSig view storeCfg

def op_allocSeg     : CSig.Op := .poolAllocMaybe p_Seg
def op_delSeg       : CSig.Op := .poolDelete p_Seg
def op_resHdr       : CSig.Op := .aryReserveMaybe a_Seg_hdr
def op_allocHdr     : CSig.Op := .aryAllocRoom a_Seg_hdr
def op_relHdr       : CSig.Op := .aryRelease a_Seg_hdr
def op_setEpoch     : CSig.Op := .arySetField af_Seg_hdr_epoch
def op_setStreamId  : CSig.Op := .arySetField af_Seg_hdr_stream_id
def op_setPayLen    : CSig.Op := .arySetField af_Seg_hdr_payload_len
def op_setBase      : CSig.Op := .fieldSet f_Seg_base
def op_insSeg       : CSig.Op := .ixInsert i_Replica_tr_seg

/-! ## 2. VLang Clients (`reserve_append_index` & `release_and_delete_seg`) -/

/-- VLang function `reserve_append_index`:
1. Allocates a fresh `Seg` from `seg_pool` (returns `null` if refused).
2. Reserves 1 slot in `Seg.hdr`; if refused, **deletes `seg` via `poolDelete p_Seg`**
   and returns `null` so no live row is leaked.
3. Appends a header slot and populates `epoch`, `stream_id`, `payload_len`.
4. Sets `Seg.base := base`.
5. Inserts the new `Seg` into `Replica.tr_seg`.
6. Returns the `Seg` handle. -/
def reserveAppendIndexFn : VLang.FunDef CSig where
  name   := "reserve_append_index"
  params := [("rep", .h p_Replica), ("base", .int), ("epoch", .int),
             ("stream_id", .int), ("payload_len", .int)]
  locals := [("seg", .h p_Seg), ("ok", .bool), ("idx", .int)]
  ret    := .h p_Seg
  body   := VLang.Stmt.block [
    .op (some "seg") op_allocSeg [],
    .ite (.isNull (.var "seg")) (.ret (.null p_Seg)) .skip,
    .op (some "ok") op_resHdr [.var "seg", .lit 1],
    .ite (.not (.var "ok"))
      (VLang.Stmt.block [.op none op_delSeg [.var "seg"], .ret (.null p_Seg)])
      .skip,
    .op (some "idx") op_allocHdr [.var "seg"],
    .op none op_setEpoch [.var "seg", .var "idx", .var "epoch"],
    .op none op_setStreamId [.var "seg", .var "idx", .var "stream_id"],
    .op none op_setPayLen [.var "seg", .var "idx", .var "payload_len"],
    .op none op_setBase [.var "seg", .var "base"],
    .op none op_insSeg [.var "rep", .var "seg"],
    .ret (.var "seg")
  ]

/-- VLang function `release_and_delete_seg`:
releases a `Seg`'s `Seg.hdr` dynamic array block via `aryRelease` and deletes the
row from `seg_pool` via `poolDelete`. -/
def releaseAndDeleteSegFn : VLang.FunDef CSig where
  name   := "release_and_delete_seg"
  params := [("seg", .h p_Seg)]
  locals := []
  ret    := .bool
  body   := VLang.Stmt.block [
    .op none op_relHdr [.var "seg"],
    .op none op_delSeg [.var "seg"],
    .ret (.blit true)
  ]

def clientProg : VLang.Program CSig := ⟨[reserveAppendIndexFn, releaseAndDeleteSegFn]⟩

/-! ## 3. Pure VLang-Level Functional Specifications (Allocator- & Memory-Free) -/

/-- Postcondition of `reserve_append_index` purely on `Amcc.View.State`. -/
def ReserveAppendIndexPost (db : Amcc.View.State view.np view.ni)
    (r base epoch stream_id payload_len : Nat)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  -- Refusal: either seg_pool refused (view unchanged) or Seg.hdr reserve refused and the
  -- fresh segment was deleted back to seg_pool — ZERO live rows leaked, every live slot unchanged.
  (v = .h p_Seg none ∧
    (db' = db ∨
      ∃ b, (∀ t', b ∉ view.allLive db t') ∧ db' = view.dealloc (view.alloc db p_Seg b) p_Seg b) ∧
    db'.live = db.live ∧
    db'.ix = db.ix ∧
    (∀ o f, (∀ b, (∀ t', b ∉ view.allLive db t') → ¬ OfRow b o) → db'.val o f = db.val o f) ∧
    (∀ c o, (∀ b, (∀ t', b ∉ view.allLive db t') → ¬ OfRow b o) →
      db'.ary c o = db.ary c o ∧ db'.ablk c o = db.ablk c o ∧ db'.amax c o = db.amax c o)) ∨
  -- Grant: fresh segment b with populated header, base field, sorted tree insertion, and full frame
  (∃ b, v = .h p_Seg (some b) ∧
    (∀ t', b ∉ view.allLive db t') ∧
    b ∈ db'.live p_Seg (.glob view.g) ∧
    db'.val (.row b) "base" = .u64 (UInt64.ofNat base) ∧
    (db'.ary ctx_Seg_hdr (.row b)).length = 1 ∧
    leafOf ctx_Seg_hdr view.structs (db'.ary ctx_Seg_hdr (.row b))[0]! "epoch" =
      some (.u64 (UInt64.ofNat epoch)) ∧
    leafOf ctx_Seg_hdr view.structs (db'.ary ctx_Seg_hdr (.row b))[0]! "stream_id" =
      some (.u64 (UInt64.ofNat stream_id)) ∧
    leafOf ctx_Seg_hdr view.structs (db'.ary ctx_Seg_hdr (.row b))[0]! "payload_len" =
      some (.u32 (UInt32.ofNat payload_len)) ∧
    db'.ix i_Replica_tr_seg (.row r) =
      Amcc.Gen.Rbtree.Side.insertBy
        (fun x => if x = b then base else view.key db i_Replica_tr_seg (Amcc.Gen.Tpool.rowP x))
        true b (db.ix i_Replica_tr_seg (.row r)) ∧
    b ∈ db'.ix i_Replica_tr_seg (.row r) ∧
    -- Frame: all other pools, all other tree owners, all other row fields, all other arrays untouched
    (∀ t', t' ≠ p_Seg → db'.live t' = db.live t') ∧
    (∀ k o, (k ≠ i_Replica_tr_seg ∨ o ≠ .row r) → db'.ix k o = db.ix k o) ∧
    (∀ o f, ¬ OfRow b o → db'.val o f = db.val o f) ∧
    (∀ c o, ¬ OfRow b o → db'.ary c o = db.ary c o))

/-- Postcondition of `release_and_delete_seg` purely on `Amcc.View.State`. -/
def ReleaseAndDeleteSegPost (db : Amcc.View.State view.np view.ni) (b : Nat)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  v = .bool true ∧
  db' = view.dealloc (view.tupd db ctx_Seg_hdr (.row b) [] none 0) p_Seg b ∧
  b ∉ db'.live p_Seg (.glob view.g) ∧
  db'.ablk ctx_Seg_hdr (.row b) = none ∧
  db'.ary ctx_Seg_hdr (.row b) = [] ∧
  (∀ t', t' ≠ p_Seg → db'.live t' = db.live t') ∧
  db'.ix = db.ix ∧
  db'.val = db.val ∧
  (∀ c o, (c ≠ ctx_Seg_hdr ∨ o ≠ .row b) →
    db'.ary c o = db.ary c o ∧ db'.ablk c o = db.ablk c o ∧ db'.amax c o = db.amax c o)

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

/-- `Seg` owns no indexes in `committer.ssim`, so `ownedIxsEmptyB view db p_Seg b` holds for all `db, b`. -/
private theorem ownedIxsEmptyB_seg (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsEmptyB view db p_Seg b = true := by
  simp only [ownedIxsEmptyB, List.all_eq_true]
  intro k _
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [view, ownedObjsOfRow, p_Seg]

/-- `Seg` owns no indexes in `committer.ssim`, so `ownedIxsUnallocB view db p_Seg b` holds for all `db, b`. -/
private theorem ownedIxsUnallocB_seg (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsUnallocB view db p_Seg b = true := by
  simp only [ownedIxsUnallocB, List.all_eq_true]
  intro k _
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp [view, ownedObjsOfRow, p_Seg]

/-- `Seg` owns only `Seg.hdr` in `view.tarys`, so `ownedTarysUnallocB` reduces to `ablk ctx_Seg_hdr (.row b) = none`. -/
private theorem ownedTarysUnallocB_seg {db : Amcc.View.State view.np view.ni} {b : Nat}
    (h : db.ablk ctx_Seg_hdr (.row b) = none) :
    ownedTarysUnallocB view db p_Seg b = true := by
  simp [ownedTarysUnallocB, view, ownedObjsOfRow, p_Seg, h]

/-- `committer.ssim` has only root pools, so `Seg` owns no pools. -/
private theorem ownedPoolsEmptyB_seg (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedPoolsEmptyB view db p_Seg b = true := by
  simp [ownedPoolsEmptyB, view, ownedObjsOfRow]

private theorem dealloc_alloc_live {db : Amcc.View.State view.np view.ni} {t : Fin view.np} {b : Nat} :
    (view.dealloc (view.alloc db t b) t b).live = db.live := by
  funext t' o
  by_cases h : t' = t ∧ o = .glob view.g
  · obtain ⟨rfl, rfl⟩ := h; simp [VSch.dealloc, VSch.alloc, VSch.deallocAt, VSch.allocAt]
  · simp [VSch.dealloc, VSch.alloc, VSch.deallocAt, VSch.allocAt, h]

private theorem ary_set_zrow_leaves (epoch stream_id payload_len : Nat) :
    let r0 := Amcc.Gen.Tary.zrow ctx_Seg_hdr view.structs
    let r1 := Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs r0 "epoch" (.u64 (UInt64.ofNat epoch))
    let r2 := Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs r1 "stream_id" (.u64 (UInt64.ofNat stream_id))
    let r3 := Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs r2 "payload_len" (.u32 (UInt32.ofNat payload_len))
    leafOf ctx_Seg_hdr view.structs r3 "epoch" = some (.u64 (UInt64.ofNat epoch)) ∧
    leafOf ctx_Seg_hdr view.structs r3 "stream_id" = some (.u64 (UInt64.ofNat stream_id)) ∧
    leafOf ctx_Seg_hdr view.structs r3 "payload_len" = some (.u32 (UInt32.ofNat payload_len)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

private theorem poolDelOk_seg : storeCfg.poolDelOk p_Seg = true := rfl
private theorem aryOk_hdr : storeCfg.aryOk a_Seg_hdr = true := rfl
private theorem ixMeta_tr_seg :
    storeCfg.ixMeta i_Replica_tr_seg = some (IxMeta.rbtree tr_Replica_tr_seg) := rfl
private theorem taryCtx_hdr : taryCtx view a_Seg_hdr = ctx_Seg_hdr := rfl
private theorem taryOwn_hdr : taryOwn view a_Seg_hdr = .rows p_Seg := rfl
private theorem own_tr_seg : view.own i_Replica_tr_seg = .rows p_Replica := rfl
private theorem elem_tr_seg : view.elem i_Replica_tr_seg = p_Seg := rfl
private theorem getField_base :
    storeCfg.getField f_Seg_base = (.rows p_Seg, "base", .scalar .u64) := rfl
private theorem getAry_epoch :
    storeCfg.getAryField af_Seg_hdr_epoch = (a_Seg_hdr, "epoch", .u64) := rfl
private theorem getAry_stream :
    storeCfg.getAryField af_Seg_hdr_stream_id = (a_Seg_hdr, "stream_id", .u64) := rfl
private theorem getAry_pay :
    storeCfg.getAryField af_Seg_hdr_payload_len = (a_Seg_hdr, "payload_len", .u32) := rfl

private theorem runOp_ok {s s' : WfState view} {op : CSig.Op}
    {vs : List (VLang.Val (Fin view.np))} {res : Option (VLang.Val (Fin view.np))}
    (htm : VLang.typesMatch (CSig.args op) vs = .ok ())
    (hpre : Store.pre (G := CSig) (S := WfState view) s.view op vs = true)
    (hrun : Store.run (G := CSig) s op vs = (s', res))
    (hrty : match CSig.res op, res with
      | none, none => True | some t, some v => v.ty = t | _, _ => False) :
    VLang.runOp (G := CSig) s op vs = .ok (s', res) := by
  have hpre' : Store.pre (Store.view (G := CSig) s) op vs = true := hpre
  have h1 : (run view storeCfg s op (vs.map toGVal)).1 = s' := congrArg Prod.fst hrun
  have h2 : (run view storeCfg s op (vs.map toGVal)).2.map ofGVal = res := congrArg Prod.snd hrun
  simp only [VLang.runOp, htm, bind, Except.bind, hpre', ↓reduceIte, h1, h2]
  cases hrt : CSig.res op <;> cases res <;> simp_all

/-- **Pure VLang-level functional correctness of `reserve_append_index`** on `amccStore view storeCfg`.
Proved strictly through `VLang.Store.law` and `amccStore_dbInv` — no C memory or allocator reasoning.
On `Seg.hdr` reserve refusal, deletes the freshly allocated `Seg` via `poolDelete p_Seg` so zero
live rows are leaked. -/
theorem reserve_append_index_spec (s : WfState view) (r base epoch stream_id payload_len : Nat)
    (hr : r ∈ s.view.live p_Replica (.glob view.g))
    (hroom : (s.view.ix i_Replica_tr_seg (.row r)).length + 3 < 2 ^ 29)
    (hbase : base < 2 ^ 64) (hepoch : epoch < 2 ^ 64)
    (hstream : stream_id < 2 ^ 64) (hpay : payload_len < 2 ^ 32) :
    ∃ v s',
      VLang.runEntry clientProg 20 "reserve_append_index"
        [.h p_Replica (some r), .int base, .int epoch, .int stream_id, .int payload_len] s = .ok (v, s') ∧
      ReserveAppendIndexPost s.view r base epoch stream_id payload_len v s'.view := by
  have hInv0 : DbInv view s.view := amccStore_dbInv view storeCfg s
  -- Step 1: poolAllocMaybe p_Seg
  have hpre1 : Store.pre (G := CSig) (S := WfState view) s.view op_allocSeg [] = true := by
    simp [Store.pre, GStore.pre, op_allocSeg, storeCfg, view, parseOwnArg, poolAllocMaybe_pre,
      ownObj, isOwnerB]
  have hlaw1 := Store.law (G := CSig) s op_allocSeg [] hpre1
  cases hr1 : Store.run (G := CSig) s op_allocSeg [] with
  | mk s1 res1 =>
    rw [hr1] at hlaw1; dsimp only [Store.view, amccStore] at hlaw1
    obtain ⟨oa1, mb, hoa1, hres1_eq, hspec1⟩ := hlaw1
    simp only [List.map_nil, show view.poolOwn p_Seg = .root from rfl, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, and_true] at hoa1
    subst hoa1
    obtain ⟨po1, hpo1, hspec1⟩ := hspec1
    simp only [show view.poolOwn p_Seg = .root from rfl, ownObj, Option.some.injEq] at hpo1
    subst hpo1
    cases hres1 : res1 with
    | none => rw [hres1] at hres1_eq; cases hres1_eq
    | some v1 =>
      rw [hres1] at hres1_eq
      have hv1 : v1 = .h p_Seg mb := by
        cases v1 with
        | int _ | bool _ => simp [toGVal] at hres1_eq
        | h t' mb' =>
          simp only [Option.map_some, toGVal, Option.some.injEq, GVal.h.injEq] at hres1_eq
          obtain ⟨rfl, rfl⟩ := hres1_eq; rfl
      subst hv1
      have hrunOp1 : VLang.runOp (G := CSig) s op_allocSeg [] = .ok (s1, some (.h p_Seg mb)) :=
        runOp_ok rfl hpre1 (hres1 ▸ hr1) rfl
      cases mb with
      | none =>
        obtain ⟨hs1_eq, _⟩ := hspec1
        refine ⟨.h p_Seg none, s1, ?_, Or.inl ⟨rfl, Or.inl hs1_eq, by rw [hs1_eq], by rw [hs1_eq],
          fun _ _ _ => by rw [hs1_eq], fun _ _ _ => by rw [hs1_eq]; exact ⟨rfl, rfl, rfl⟩⟩⟩
        simp [VLang.runEntry, clientProg, VLang.lookupFun, reserveAppendIndexFn, VLang.bindParams,
          Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt, VLang.evalExpr, VLang.lookupVar,
          hrunOp1, VLang.bindResult, VLang.setVar, VLang.asBool, bind, Except.bind,
          Functor.map, Except.map]
      | some b =>
        obtain ⟨hfresh, hs1_eq⟩ := hspec1
        have hrb : r ≠ b := fun h => hfresh p_Replica (h ▸ hr)
        have hb_live1 : b ∈ s1.view.live p_Seg (.glob view.g) := by
          rw [hs1_eq]; simp [VSch.allocAt]
        have hr_live1 : r ∈ s1.view.live p_Replica (.glob view.g) := by
          rw [hs1_eq]; simp [VSch.allocAt, show p_Replica ≠ p_Seg by decide, hr]
        have hary1_b : s1.view.ary ctx_Seg_hdr (.row b) = [] := by
          rw [hs1_eq]; simp [VSch.allocAt]
        -- Step 2: aryReserveMaybe a_Seg_hdr (seg, 1)
        have hpre2 : Store.pre (G := CSig) (S := WfState view) s1.view op_resHdr
            [.h p_Seg (some b), .int 1] = true := by
          simp [Store.pre, GStore.pre, op_resHdr, aryOk_hdr, taryOwn_hdr, toGVal,
            parseOwnArg, parseNatVal, aryReserveMaybe_pre, ownObj, isOwnerB,
            show view.allLive s1.view p_Seg = s1.view.live p_Seg (.glob view.g) from rfl, hb_live1]
        have hlaw2 := Store.law (G := CSig) s1 op_resHdr [.h p_Seg (some b), .int 1] hpre2
        cases hr2 : Store.run (G := CSig) s1 op_resHdr [.h p_Seg (some b), .int 1] with
        | mk s2 res2 =>
          rw [hr2] at hlaw2; dsimp only [Store.view, amccStore] at hlaw2
          obtain ⟨oa2, vn2, n2, ok2, hoa2, hvn2, hres2_eq, hspec2⟩ := hlaw2
          simp only [List.map_cons, List.map_nil, toGVal, taryOwn_hdr, parseOwnArg,
            beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
            and_true] at hoa2
          obtain ⟨rfl, rfl⟩ := hoa2
          simp only [parseNatVal, Option.some.injEq] at hvn2; subst hvn2
          cases hres2 : res2 with
          | none => rw [hres2] at hres2_eq; cases hres2_eq
          | some v2 =>
            rw [hres2] at hres2_eq
            have hv2 : v2 = .bool ok2 := by
              cases v2 with
              | int _ | h _ _ => simp [toGVal] at hres2_eq
              | bool b' =>
                simp only [Option.map_some, toGVal, Option.some.injEq, GVal.bool.injEq] at hres2_eq
                subst hres2_eq; rfl
            subst hv2
            have hrunOp2 : VLang.runOp (G := CSig) s1 op_resHdr [.h p_Seg (some b), .int 1] =
                .ok (s2, some (.bool ok2)) :=
              runOp_ok rfl hpre2 (hres2 ▸ hr2) rfl
            cases ok2 with
            | false =>
              obtain ⟨o2, _, ⟨habs, _⟩ | ⟨_, hs2_eq, _⟩⟩ := hspec2
              · cases habs
              -- Step 2b (refusal cleanup): poolDelete p_Seg seg
              have hs2_alloc : s2.view = view.alloc s.view p_Seg b := hs2_eq.trans hs1_eq
              have hb_live2 : b ∈ s2.view.live p_Seg (.glob view.g) := hs2_eq ▸ hb_live1
              have hb_not_ix2 : ∀ k o, b ∉ s2.view.ix k o := by
                intro k o hmem
                rw [hs2_alloc] at hmem
                exact hfresh (view.elem k) (hInv0.ixLive k o b hmem)
              have habl2 : s2.view.ablk ctx_Seg_hdr (.row b) = none := by
                rw [hs2_alloc]; simp [VSch.alloc, VSch.allocAt]
              have hpreDel : Store.pre (G := CSig) (S := WfState view) s2.view op_delSeg
                  [.h p_Seg (some b)] = true := by
                have hni := notInAnyIxB_of_forall hb_not_ix2
                have hoi := ownedIxsEmptyB_seg s2.view b
                have hou := ownedIxsUnallocB_seg s2.view b
                have hot := ownedTarysUnallocB_seg habl2
                have hop := ownedPoolsEmptyB_seg s2.view b
                simp [Store.pre, GStore.pre, op_delSeg, poolDelOk_seg, toGVal,
                  show view.poolOwn p_Seg = .root from rfl, parseOwnArg, parseHandleVal,
                  poolDelete_pre, ownObj, isOwnerB, hb_live2, hni, hoi, hou, hot, hop]
              have hlawDel := Store.law (G := CSig) s2 op_delSeg [.h p_Seg (some b)] hpreDel
              cases hrDel : Store.run (G := CSig) s2 op_delSeg [.h p_Seg (some b)] with
              | mk sDel resDel =>
                rw [hrDel] at hlawDel; dsimp only [Store.view, amccStore] at hlawDel
                obtain ⟨hresDel_none, oaDel, vDel, mbDel, hoaDel, hmbDel, hspecDel⟩ := hlawDel
                have hresDel : resDel = none := by cases resDel <;> simp at hresDel_none ⊢
                simp only [List.map_cons, List.map_nil, toGVal,
                  show view.poolOwn p_Seg = .root from rfl, parseOwnArg,
                  Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoaDel
                obtain ⟨rfl, rfl⟩ := hoaDel
                simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmbDel
                subst hmbDel
                obtain ⟨poDel, hpoDel, hspecDel⟩ := hspecDel
                simp only [show view.poolOwn p_Seg = .root from rfl, ownObj,
                  Option.some.injEq] at hpoDel
                subst hpoDel
                have hsDel_eq : sDel.view = view.dealloc (view.alloc s.view p_Seg b) p_Seg b := by
                  simpa [hs2_alloc] using hspecDel
                have hrunOpDel : VLang.runOp (G := CSig) s2 op_delSeg [.h p_Seg (some b)] =
                    .ok (sDel, none) :=
                  runOp_ok rfl hpreDel (hresDel ▸ hrDel) trivial
                refine ⟨.h p_Seg none, sDel, ?_,
                  Or.inl ⟨rfl, Or.inr ⟨b, hfresh, hsDel_eq⟩, ?_, ?_, ?_, ?_⟩⟩
                · simp [VLang.runEntry, clientProg, VLang.lookupFun, reserveAppendIndexFn,
                    VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block, VLang.execStmt,
                    VLang.evalExpr, VLang.lookupVar, VLang.ranged, VLang.leI, amccSig,
                    hrunOp1, hrunOp2, hrunOpDel, VLang.bindResult, VLang.setVar, VLang.asBool,
                    bind, Except.bind, Functor.map, Except.map]
                · rw [hsDel_eq]; exact dealloc_alloc_live
                · rw [hsDel_eq]; rfl
                · intro o f ho
                  rw [hsDel_eq]; simp only [VSch.dealloc, VSch.deallocAt]
                  exact val_alloc_other (ho b hfresh) f
                · intro c o ho
                  rw [hsDel_eq]; simp only [VSch.dealloc, VSch.deallocAt]
                  exact ary_alloc_other (ho b hfresh) c
            | true =>
              obtain ⟨o2, ho2, ⟨_, B2, mx2, hs2_eq, hmx2_ge, _⟩ | ⟨habs, _⟩⟩ := hspec2
              · simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho2; subst ho2
                simp only [taryCtx_hdr] at hs2_eq
                have hb_live2 : b ∈ s2.view.live p_Seg (.glob view.g) := by rw [hs2_eq]; simpa using hb_live1
                have hary2_b : s2.view.ary ctx_Seg_hdr (.row b) = [] := by
                  rw [hs2_eq]; simp [VSch.tupd, hary1_b]
                have hamax2_b : 1 ≤ s2.view.amax ctx_Seg_hdr (.row b) := by
                  rw [hs2_eq]; simp [VSch.tupd]; exact hmx2_ge
                -- Step 3: aryAllocRoom a_Seg_hdr (seg)
                have hpre3 : Store.pre (G := CSig) (S := WfState view) s2.view op_allocHdr
                    [.h p_Seg (some b)] = true := by
                  simp [Store.pre, GStore.pre, op_allocHdr, aryOk_hdr, taryOwn_hdr, taryCtx_hdr,
                    toGVal, parseOwnArg, aryAllocRoom_pre, ownObj, isOwnerB,
                    show view.allLive s2.view p_Seg = s2.view.live p_Seg (.glob view.g) from rfl,
                    hb_live2, hary2_b]
                  omega
                have hlaw3 := Store.law (G := CSig) s2 op_allocHdr [.h p_Seg (some b)] hpre3
                cases hr3 : Store.run (G := CSig) s2 op_allocHdr [.h p_Seg (some b)] with
                | mk s3 res3 =>
                  rw [hr3] at hlaw3; dsimp only [Store.view, amccStore] at hlaw3
                  obtain ⟨oa3, idx3, hoa3, hres3_eq, hspec3⟩ := hlaw3
                  simp only [List.map_cons, List.map_nil, toGVal, taryOwn_hdr, parseOwnArg,
                    beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hoa3
                  subst hoa3
                  obtain ⟨o3, ho3, hidx3_eq, hs3_eq⟩ := hspec3
                  simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho3; subst ho3
                  simp only [taryCtx_hdr, hary2_b, List.length_nil] at hidx3_eq hs3_eq
                  subst hidx3_eq
                  cases hres3 : res3 with
                  | none => rw [hres3] at hres3_eq; cases hres3_eq
                  | some v3 =>
                    rw [hres3] at hres3_eq
                    have hv3 : v3 = .int 0 := by
                      cases v3 with
                      | bool _ | h _ _ => simp [toGVal] at hres3_eq
                      | int x =>
                        simp only [Option.map_some, toGVal, Option.some.injEq, GVal.int.injEq] at hres3_eq
                        subst hres3_eq; rfl
                    subst hv3
                    have hrunOp3 : VLang.runOp (G := CSig) s2 op_allocHdr [.h p_Seg (some b)] =
                        .ok (s3, some (.int 0)) :=
                      runOp_ok rfl hpre3 (hres3 ▸ hr3) rfl
                    have hb_live3 : b ∈ s3.view.live p_Seg (.glob view.g) := by rw [hs3_eq]; simpa using hb_live2
                    have hary3_b : s3.view.ary ctx_Seg_hdr (.row b) =
                        [Amcc.Gen.Tary.zrow ctx_Seg_hdr view.structs] := by
                      rw [hs3_eq]; simp [VSch.tupd]
                    -- Step 4: arySetField epoch
                    have hpre4 : Store.pre (G := CSig) (S := WfState view) s3.view op_setEpoch
                        [.h p_Seg (some b), .int 0, .int epoch] = true := by
                      have hleaf : hasTaryLeafB view ctx_Seg_hdr "epoch" = true := by decide
                      simp [Store.pre, GStore.pre, op_setEpoch, getAry_epoch, aryOk_hdr,
                        taryOwn_hdr, taryCtx_hdr, toGVal, parseOwnArg, parseNatVal, GVal.toFVal,
                        arySetField_pre, ownObj, isOwnerB,
                        show view.allLive s3.view p_Seg = s3.view.live p_Seg (.glob view.g) from rfl,
                        hb_live3, hary3_b, hleaf, fitsFTB, hepoch]
                    have hlaw4 := Store.law (G := CSig) s3 op_setEpoch
                      [.h p_Seg (some b), .int 0, .int epoch] hpre4
                    cases hr4 : Store.run (G := CSig) s3 op_setEpoch
                        [.h p_Seg (some b), .int 0, .int epoch] with
                    | mk s4 res4 =>
                      rw [hr4] at hlaw4
                      dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setEpoch] at hlaw4
                      rw [getAry_epoch] at hlaw4; dsimp only at hlaw4
                      obtain ⟨hres4_none, oa4, vi4, gv4, idx4, fv4, hoa4, hvi4, hgv4, hspec4⟩ := hlaw4
                      have hres4 : res4 = none := by cases res4 <;> simp at hres4_none ⊢
                      simp only [taryOwn_hdr, List.map_cons, List.map_nil, toGVal,
                        parseOwnArg, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
                        List.cons.injEq, and_true] at hoa4
                      obtain ⟨rfl, rfl, rfl⟩ := hoa4
                      simp only [parseNatVal, Option.some.injEq] at hvi4; subst hvi4
                      simp only [GVal.toFVal, Option.some.injEq] at hgv4; subst hgv4
                      obtain ⟨o4, v4, ho4, hv4, hs4_eq⟩ := hspec4
                      simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho4; subst ho4
                      simp only [encFieldVal, Option.some.injEq] at hv4; subst hv4
                      simp only [taryCtx_hdr] at hs4_eq
                      have hrunOp4 : VLang.runOp (G := CSig) s3 op_setEpoch
                          [.h p_Seg (some b), .int 0, .int epoch] = .ok (s4, none) :=
                        runOp_ok rfl hpre4 (hres4 ▸ hr4) trivial
                      have hb_live4 : b ∈ s4.view.live p_Seg (.glob view.g) := by rw [hs4_eq]; simpa using hb_live3
                      have hary4_b : s4.view.ary ctx_Seg_hdr (.row b) =
                          [Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                            (Amcc.Gen.Tary.zrow ctx_Seg_hdr view.structs) "epoch" (.u64 (UInt64.ofNat epoch))] := by
                        rw [hs4_eq]; simp [VSch.tset, hary3_b]
                      -- Step 5: arySetField stream_id
                      have hpre5 : Store.pre (G := CSig) (S := WfState view) s4.view op_setStreamId
                          [.h p_Seg (some b), .int 0, .int stream_id] = true := by
                        have hleaf : hasTaryLeafB view ctx_Seg_hdr "stream_id" = true := by decide
                        simp [Store.pre, GStore.pre, op_setStreamId, getAry_stream, aryOk_hdr,
                          taryOwn_hdr, taryCtx_hdr, toGVal, parseOwnArg, parseNatVal, GVal.toFVal,
                          arySetField_pre, ownObj, isOwnerB,
                          show view.allLive s4.view p_Seg = s4.view.live p_Seg (.glob view.g) from rfl,
                          hb_live4, hary4_b, hleaf, fitsFTB, hstream]
                      have hlaw5 := Store.law (G := CSig) s4 op_setStreamId
                        [.h p_Seg (some b), .int 0, .int stream_id] hpre5
                      cases hr5 : Store.run (G := CSig) s4 op_setStreamId
                          [.h p_Seg (some b), .int 0, .int stream_id] with
                      | mk s5 res5 =>
                        rw [hr5] at hlaw5
                        dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setStreamId] at hlaw5
                        rw [getAry_stream] at hlaw5; dsimp only at hlaw5
                        obtain ⟨hres5_none, oa5, vi5, gv5, idx5, fv5, hoa5, hvi5, hgv5, hspec5⟩ := hlaw5
                        have hres5 : res5 = none := by cases res5 <;> simp at hres5_none ⊢
                        simp only [taryOwn_hdr, List.map_cons, List.map_nil, toGVal,
                          parseOwnArg, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
                          List.cons.injEq, and_true] at hoa5
                        obtain ⟨rfl, rfl, rfl⟩ := hoa5
                        simp only [parseNatVal, Option.some.injEq] at hvi5; subst hvi5
                        simp only [GVal.toFVal, Option.some.injEq] at hgv5; subst hgv5
                        obtain ⟨o5, v5, ho5, hv5, hs5_eq⟩ := hspec5
                        simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho5; subst ho5
                        simp only [encFieldVal, Option.some.injEq] at hv5; subst hv5
                        simp only [taryCtx_hdr] at hs5_eq
                        have hrunOp5 : VLang.runOp (G := CSig) s4 op_setStreamId
                            [.h p_Seg (some b), .int 0, .int stream_id] = .ok (s5, none) :=
                          runOp_ok rfl hpre5 (hres5 ▸ hr5) trivial
                        have hb_live5 : b ∈ s5.view.live p_Seg (.glob view.g) := by rw [hs5_eq]; simpa using hb_live4
                        have hary5_b : s5.view.ary ctx_Seg_hdr (.row b) =
                            [Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                              (Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                                (Amcc.Gen.Tary.zrow ctx_Seg_hdr view.structs) "epoch" (.u64 (UInt64.ofNat epoch)))
                              "stream_id" (.u64 (UInt64.ofNat stream_id))] := by
                          rw [hs5_eq]; simp [VSch.tset, hary4_b]
                        -- Step 6: arySetField payload_len
                        have hpre6 : Store.pre (G := CSig) (S := WfState view) s5.view op_setPayLen
                            [.h p_Seg (some b), .int 0, .int payload_len] = true := by
                          have hleaf : hasTaryLeafB view ctx_Seg_hdr "payload_len" = true := by decide
                          simp [Store.pre, GStore.pre, op_setPayLen, getAry_pay, aryOk_hdr,
                            taryOwn_hdr, taryCtx_hdr, toGVal, parseOwnArg, parseNatVal, GVal.toFVal,
                            arySetField_pre, ownObj, isOwnerB,
                            show view.allLive s5.view p_Seg = s5.view.live p_Seg (.glob view.g) from rfl,
                            hb_live5, hary5_b, hleaf, fitsFTB, hpay]
                        have hlaw6 := Store.law (G := CSig) s5 op_setPayLen
                          [.h p_Seg (some b), .int 0, .int payload_len] hpre6
                        cases hr6 : Store.run (G := CSig) s5 op_setPayLen
                            [.h p_Seg (some b), .int 0, .int payload_len] with
                        | mk s6 res6 =>
                          rw [hr6] at hlaw6
                          dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setPayLen] at hlaw6
                          rw [getAry_pay] at hlaw6; dsimp only at hlaw6
                          obtain ⟨hres6_none, oa6, vi6, gv6, idx6, fv6, hoa6, hvi6, hgv6, hspec6⟩ := hlaw6
                          have hres6 : res6 = none := by cases res6 <;> simp at hres6_none ⊢
                          simp only [taryOwn_hdr, List.map_cons, List.map_nil, toGVal,
                            parseOwnArg, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
                            List.cons.injEq, and_true] at hoa6
                          obtain ⟨rfl, rfl, rfl⟩ := hoa6
                          simp only [parseNatVal, Option.some.injEq] at hvi6; subst hvi6
                          simp only [GVal.toFVal, Option.some.injEq] at hgv6; subst hgv6
                          obtain ⟨o6, v6, ho6, hv6, hs6_eq⟩ := hspec6
                          simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho6; subst ho6
                          simp only [encFieldVal, Option.some.injEq] at hv6; subst hv6
                          simp only [taryCtx_hdr] at hs6_eq
                          have hrunOp6 : VLang.runOp (G := CSig) s5 op_setPayLen
                              [.h p_Seg (some b), .int 0, .int payload_len] = .ok (s6, none) :=
                            runOp_ok rfl hpre6 (hres6 ▸ hr6) trivial
                          have hs6_live : s6.view.live = s1.view.live := by
                            rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq]; simp
                          have hs6_ix : s6.view.ix = s.view.ix := by
                            rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; simp [VSch.allocAt]
                          have hs6_val : s6.view.val = s1.view.val := by
                            rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq]; simp
                          have hb_not_ix6 : ∀ k o, b ∉ s6.view.ix k o := by
                            intro k o hmem
                            rw [hs6_ix] at hmem
                            exact hfresh (view.elem k) (hInv0.ixLive k o b hmem)
                          have hary6_b : s6.view.ary ctx_Seg_hdr (.row b) =
                              [Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                                (Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                                  (Amcc.Gen.Tary.setLeaf ctx_Seg_hdr view.structs
                                    (Amcc.Gen.Tary.zrow ctx_Seg_hdr view.structs) "epoch" (.u64 (UInt64.ofNat epoch)))
                                  "stream_id" (.u64 (UInt64.ofNat stream_id)))
                                "payload_len" (.u32 (UInt32.ofNat payload_len))] := by
                            rw [hs6_eq]; simp [VSch.tset, hary5_b]
                          -- Step 7: fieldSet Seg.base (seg, base)
                          have hpre7 : Store.pre (G := CSig) (S := WfState view) s6.view op_setBase
                              [.h p_Seg (some b), .int base] = true := by
                            have hhf : tgtHasFieldB view (.rows p_Seg) "base" = true := by decide
                            have hkw : keyWriteScalarAtB view p_Seg .u64 "base" = true := by decide
                            have hwk : writeKeyOkB view s6.view "base" b = true :=
                              writeKeyOkB_of_not_in_any hb_not_ix6
                            have hbl : b ∈ s6.view.live p_Seg (.glob view.g) := by rw [hs6_live]; exact hb_live1
                            simp [Store.pre, GStore.pre, op_setBase, getField_base, toGVal,
                              parseOwnArg, GVal.toFVal, fieldSet_pre, hhf, ownObj, isOwnerB,
                              show view.allLive s6.view p_Seg = s6.view.live p_Seg (.glob view.g) from rfl,
                              hbl, fitsFTB, hbase, hkw, hwk]
                          have hlaw7 := Store.law (G := CSig) s6 op_setBase
                            [.h p_Seg (some b), .int base] hpre7
                          cases hr7 : Store.run (G := CSig) s6 op_setBase
                              [.h p_Seg (some b), .int base] with
                          | mk s7 res7 =>
                            rw [hr7] at hlaw7
                            dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_setBase] at hlaw7
                            rw [getField_base] at hlaw7; dsimp only at hlaw7
                            obtain ⟨hres7_none, arg7, gv7, fv7, harg7, hgv7, hspec7⟩ := hlaw7
                            have hres7 : res7 = none := by cases res7 <;> simp at hres7_none ⊢
                            simp only [List.map_cons, List.map_nil, toGVal,
                              parseOwnArg, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
                              Prod.mk.injEq, List.cons.injEq, and_true] at harg7
                            obtain ⟨rfl, rfl⟩ := harg7
                            simp only [GVal.toFVal, Option.some.injEq] at hgv7; subst hgv7
                            obtain ⟨o7, v7, ho7, hv7, hs7_eq⟩ := hspec7
                            simp only [ownObj, Option.some.injEq] at ho7; subst ho7
                            simp only [encFieldVal, Option.some.injEq] at hv7; subst hv7
                            have hrunOp7 : VLang.runOp (G := CSig) s6 op_setBase
                                [.h p_Seg (some b), .int base] = .ok (s7, none) :=
                              runOp_ok rfl hpre7 (hres7 ▸ hr7) trivial
                            have hs7_live : s7.view.live = s1.view.live := by
                              rw [hs7_eq]; simpa using hs6_live
                            have hs7_ix : s7.view.ix = s.view.ix := by
                              rw [hs7_eq]; simpa using hs6_ix
                            -- Step 8: ixInsert i_Replica_tr_seg (rep, seg)
                            have hpre8 : Store.pre (G := CSig) (S := WfState view) s7.view op_insSeg
                                [.h p_Replica (some r), .h p_Seg (some b)] = true := by
                              have hfit : fitB view s7.view i_Replica_tr_seg (.row r) b = true :=
                                fitB_triv_eq_true view s7.view i_Replica_tr_seg (.row r) b rfl rfl
                              have hrl : r ∈ s7.view.live p_Replica (.glob view.g) := by rw [hs7_live]; exact hr_live1
                              have hbl : b ∈ s7.view.live p_Seg (.glob view.g) := by rw [hs7_live]; exact hb_live1
                              have hni : notInIxB view s7.view i_Replica_tr_seg b = true :=
                                notInIxB_of_forall (fun o => by
                                  rw [hs7_ix]
                                  exact fun hm => hfresh p_Seg (hInv0.ixLive i_Replica_tr_seg o b hm))
                              have hnoGrow : (view.ix i_Replica_tr_seg).noGrow = true := by decide
                              simp [Store.pre, GStore.pre, op_insSeg, ixMeta_tr_seg, own_tr_seg,
                                elem_tr_seg, toGVal, parseOwnArg, parseHandleVal, ixInsert_pre,
                                ownObj, isOwnerB,
                                show view.allLive s7.view p_Replica = s7.view.live p_Replica (.glob view.g) from rfl,
                                show view.allLive s7.view p_Seg = s7.view.live p_Seg (.glob view.g) from rfl,
                                hrl, hbl, hni, okBoundB, hnoGrow, hs7_ix,
                                hroom, hfit]
                            have hlaw8 := Store.law (G := CSig) s7 op_insSeg
                              [.h p_Replica (some r), .h p_Seg (some b)] hpre8
                            cases hr8 : Store.run (G := CSig) s7 op_insSeg
                                [.h p_Replica (some r), .h p_Seg (some b)] with
                            | mk s8 res8 =>
                              rw [hr8] at hlaw8; dsimp only [Store.view, amccStore] at hlaw8
                              obtain ⟨hres8_none, oa8, vb8, mb8, hoa8, hvb8, hspec8⟩ := hlaw8
                              have hres8 : res8 = none := by cases res8 <;> simp at hres8_none ⊢
                              simp only [List.map_cons, List.map_nil, toGVal, own_tr_seg,
                                parseOwnArg, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
                                Prod.mk.injEq, List.cons.injEq, and_true] at hoa8
                              obtain ⟨rfl, rfl⟩ := hoa8
                              simp only [elem_tr_seg, parseHandleVal, beq_self_eq_true, ↓reduceIte,
                                Option.some.injEq] at hvb8
                              subst hvb8
                              obtain ⟨o8, b8, ho8, hb8, hs8_eq⟩ := hspec8
                              simp only [own_tr_seg, ownObj, Option.some.injEq] at ho8; subst ho8
                              cases hb8
                              have hrunOp8 : VLang.runOp (G := CSig) s7 op_insSeg
                                  [.h p_Replica (some r), .h p_Seg (some b)] = .ok (s8, none) :=
                                runOp_ok rfl hpre8 (hres8 ▸ hr8) trivial
                              -- Package the full postcondition!
                              refine ⟨.h p_Seg (some b), s8, ?_,
                                Or.inr ⟨b, rfl, hfresh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
                              · -- runEntry evaluation
                                simp [VLang.runEntry, clientProg, VLang.lookupFun,
                                  reserveAppendIndexFn, VLang.bindParams, Val.ty, Ty.default,
                                  VLang.Stmt.block, VLang.execStmt, VLang.evalExpr, VLang.lookupVar,
                                  VLang.ranged, VLang.leI, amccSig, hrunOp1, hrunOp2, hrunOp3,
                                  hrunOp4, hrunOp5, hrunOp6, hrunOp7, hrunOp8, VLang.bindResult,
                                  VLang.setVar, VLang.asBool, bind, Except.bind,
                                  Functor.map, Except.map]
                              · -- b ∈ s8.view.live p_Seg
                                rw [hs8_eq, State.setIx_live, hs7_live]; exact hb_live1
                              · -- s8.view.val (.row b) "base" = .u64 base
                                rw [hs8_eq, State.setIx_val, hs7_eq]; simp [State.setVal]
                              · -- (s8.view.ary ctx_Seg_hdr (.row b)).length = 1
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, hs7_eq, State.setVal, hary6_b]; rfl
                              · -- epoch leaf
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, hs7_eq, State.setVal, hary6_b]
                                exact (ary_set_zrow_leaves epoch stream_id payload_len).1
                              · -- stream_id leaf
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, hs7_eq, State.setVal, hary6_b]
                                exact (ary_set_zrow_leaves epoch stream_id payload_len).2.1
                              · -- payload_len leaf
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, hs7_eq, State.setVal, hary6_b]
                                exact (ary_set_zrow_leaves epoch stream_id payload_len).2.2
                              · -- sorted Rbtree insertion
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, and_self, ↓reduceIte, hs7_ix]
                                have hkey_eq :
                                    (fun x => view.key s7.view i_Replica_tr_seg (Amcc.Gen.Tpool.rowP x)) =
                                    (fun x => if x = b then base
                                      else view.key s.view i_Replica_tr_seg (Amcc.Gen.Tpool.rowP x)) := by
                                  funext x
                                  by_cases hxb : x = b
                                  · subst hxb
                                    simp [VSch.key, i_Replica_tr_seg, view, hs7_eq, State.setVal,
                                      Amcc.View.natOfV]
                                    exact hbase
                                  · have hne : Obj.row x ≠ .row b := fun h => hxb (Obj.row.inj h)
                                    have hno : ¬ OfRow b (.row x) := fun h => hxb h
                                    have hvalx : s7.view.val (.row x) "base" = s.view.val (.row x) "base" := by
                                      rw [hs7_eq]
                                      simp only [State.setVal, hne, false_and, ↓reduceIte, hs6_val, hs1_eq]
                                      exact val_alloc_other hno "base"
                                    simp [hxb, VSch.key, i_Replica_tr_seg, view, hvalx]
                                show Amcc.Gen.Rbtree.Side.insertBy
                                    (fun x => view.key s7.view i_Replica_tr_seg (Amcc.Gen.Tpool.rowP x))
                                    true b (s.view.ix i_Replica_tr_seg (.row r)) = _
                                rw [hkey_eq]
                              · -- b ∈ s8.view.ix i_Replica_tr_seg (.row r)
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, and_self, ↓reduceIte, hs7_ix]
                                exact Amcc.Gen.Rbtree.Side.mem_insertBy.mpr (Or.inl rfl)
                              · -- Frame: other pools
                                intro t' ht'
                                funext o
                                rw [hs8_eq, State.setIx_live, hs7_live, hs1_eq]; simp [VSch.allocAt, ht']
                              · -- Frame: other tree owners/indexes
                                intro k o hko
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC]
                                have hne : ¬ (k = i_Replica_tr_seg ∧ o = .row r) := by
                                  rintro ⟨rfl, rfl⟩; rcases hko with h | h <;> exact h rfl
                                simp [hne, hs7_ix]
                              · -- Frame: other row fields
                                intro o f ho
                                have hne : o ≠ .row b := fun h => ho (by rw [h]; rfl)
                                rw [hs8_eq, State.setIx_val, hs7_eq]
                                simp only [State.setVal, hne, false_and, ↓reduceIte, hs6_val, hs1_eq]
                                exact val_alloc_other ho f
                              · -- Frame: other arrays
                                intro c o ho
                                have hne : o ≠ .row b := fun h => ho (by rw [h]; rfl)
                                rw [hs8_eq]; simp only [State.setIx, State.setIxC, hs7_eq,
                                  State.setVal, hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_eq,
                                  VSch.tset, VSch.tupd, hne, and_false, ↓reduceIte, hs1_eq]
                                exact (ary_alloc_other ho c).1
              · cases habs

/-- **Pure VLang-level functional correctness of `release_and_delete_seg`** on `amccStore view storeCfg`:
releasing `Seg.hdr` via `aryRelease` establishes `ownedTarysUnallocB`, enabling `poolDelete p_Seg`
even on a segment whose `Seg.hdr` `Tary` block was allocated. -/
theorem release_and_delete_seg_spec (s : WfState view) (b : Nat)
    (hb : b ∈ s.view.live p_Seg (.glob view.g))
    (hout : ∀ k o, b ∉ s.view.ix k o) :
    ∃ v s',
      VLang.runEntry clientProg 20 "release_and_delete_seg" [.h p_Seg (some b)] s = .ok (v, s') ∧
      ReleaseAndDeleteSegPost s.view b v s'.view := by
  have hInv0 : DbInv view s.view := amccStore_dbInv view storeCfg s
  have hnodupSeg : (s.view.live p_Seg (.glob view.g)).Nodup :=
    DbInv.live_nodup view hInv0 p_Seg (.glob view.g)
  -- Step 1: aryRelease a_Seg_hdr (seg)
  have hpre1 : Store.pre (G := CSig) (S := WfState view) s.view op_relHdr
      [.h p_Seg (some b)] = true := by
    simp [Store.pre, GStore.pre, op_relHdr, aryOk_hdr, taryOwn_hdr, toGVal,
      parseOwnArg, aryRelease_pre, ownObj, isOwnerB,
      show view.allLive s.view p_Seg = s.view.live p_Seg (.glob view.g) from rfl, hb]
  have hlaw1 := Store.law (G := CSig) s op_relHdr [.h p_Seg (some b)] hpre1
  cases hr1 : Store.run (G := CSig) s op_relHdr [.h p_Seg (some b)] with
  | mk s1 res1 =>
    rw [hr1] at hlaw1; dsimp only [Store.view, amccStore] at hlaw1
    obtain ⟨hres1_none, oa1, hoa1, hspec1⟩ := hlaw1
    have hres1 : res1 = none := by cases res1 <;> simp at hres1_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, taryOwn_hdr, parseOwnArg,
      beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hoa1
    subst hoa1
    obtain ⟨o1, ho1, hs1_eq⟩ := hspec1
    simp only [taryOwn_hdr, ownObj, Option.some.injEq] at ho1; subst ho1
    simp only [taryCtx_hdr] at hs1_eq
    have hrunOp1 : VLang.runOp (G := CSig) s op_relHdr [.h p_Seg (some b)] = .ok (s1, none) :=
      runOp_ok rfl hpre1 (hres1 ▸ hr1) trivial
    have hb_live1 : b ∈ s1.view.live p_Seg (.glob view.g) := by rw [hs1_eq]; exact hb
    have habl1 : s1.view.ablk ctx_Seg_hdr (.row b) = none := by rw [hs1_eq]; simp [VSch.tupd]
    have hb_not_ix1 : ∀ k o, b ∉ s1.view.ix k o := by rw [hs1_eq]; exact hout
    -- Step 2: poolDelete p_Seg (seg)
    have hpre2 : Store.pre (G := CSig) (S := WfState view) s1.view op_delSeg
        [.h p_Seg (some b)] = true := by
      have hni := notInAnyIxB_of_forall hb_not_ix1
      have hoi := ownedIxsEmptyB_seg s1.view b
      have hou := ownedIxsUnallocB_seg s1.view b
      have hot := ownedTarysUnallocB_seg habl1
      have hop := ownedPoolsEmptyB_seg s1.view b
      simp [Store.pre, GStore.pre, op_delSeg, poolDelOk_seg, toGVal,
        show view.poolOwn p_Seg = .root from rfl, parseOwnArg, parseHandleVal,
        poolDelete_pre, ownObj, isOwnerB, hb_live1, hni, hoi, hou, hot, hop]
    have hlaw2 := Store.law (G := CSig) s1 op_delSeg [.h p_Seg (some b)] hpre2
    cases hr2 : Store.run (G := CSig) s1 op_delSeg [.h p_Seg (some b)] with
    | mk s2 res2 =>
      rw [hr2] at hlaw2; dsimp only [Store.view, amccStore] at hlaw2
      obtain ⟨hres2_none, oa2, v2, mb2, hoa2, hmb2, hspec2⟩ := hlaw2
      have hres2 : res2 = none := by cases res2 <;> simp at hres2_none ⊢
      simp only [List.map_cons, List.map_nil, toGVal,
        show view.poolOwn p_Seg = .root from rfl, parseOwnArg,
        Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa2
      obtain ⟨rfl, rfl⟩ := hoa2
      simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmb2
      subst hmb2
      obtain ⟨po2, hpo2, hspec2⟩ := hspec2
      simp only [show view.poolOwn p_Seg = .root from rfl, ownObj, Option.some.injEq] at hpo2
      subst hpo2
      have hs2_eq : s2.view = view.dealloc (view.tupd s.view ctx_Seg_hdr (.row b) [] none 0) p_Seg b := by
        simpa [hs1_eq] using hspec2
      have hrunOp2 : VLang.runOp (G := CSig) s1 op_delSeg [.h p_Seg (some b)] = .ok (s2, none) :=
        runOp_ok rfl hpre2 (hres2 ▸ hr2) trivial
      refine ⟨.bool true, s2, ?_, rfl, hs2_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VLang.runEntry, clientProg, VLang.lookupFun, releaseAndDeleteSegFn,
          reserveAppendIndexFn, VLang.bindParams, Val.ty, Ty.default, VLang.Stmt.block,
          VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp1, hrunOp2, VLang.bindResult,
          bind, Except.bind, Functor.map, Except.map]
      · rw [hs2_eq]; simp only [VSch.dealloc, VSch.deallocAt, VSch.tupd, and_self, ↓reduceIte]
        exact List.Nodup.not_mem_erase hnodupSeg
      · rw [hs2_eq]; simp [VSch.dealloc, VSch.deallocAt, VSch.tupd]
      · rw [hs2_eq]; simp [VSch.dealloc, VSch.deallocAt, VSch.tupd]
      · intro t' ht'; funext o; rw [hs2_eq]; simp [VSch.dealloc, VSch.deallocAt, VSch.tupd, ht']
      · rw [hs2_eq]; rfl
      · rw [hs2_eq]; rfl
      · intro c o hco
        have hne : ¬ (c = ctx_Seg_hdr ∧ o = .row b) := by
          rintro ⟨rfl, rfl⟩; rcases hco with h | h <;> exact h rfl
        rw [hs2_eq]; simp [VSch.dealloc, VSch.deallocAt, VSch.tupd, hne]

/-! ## 4. Compilation, `Iface.liftExt`, `C17Ok`, `FastCheck` (`normPrint`), and ISO C17 Transfer -/

/-- Compiled CSubset function for `reserve_append_index`. -/
def compiledReserveFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs clientProg) reserveAppendIndexFn).get
    (by decide)

/-- Compiled CSubset function for `release_and_delete_seg`. -/
def compiledReleaseFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs clientProg) releaseAndDeleteSegFn).get
    (by decide)

theorem cFun_reserveAppendIndex :
    cFun (amccTarget view storeCfg) (progSigs clientProg) reserveAppendIndexFn =
      some compiledReserveFun := by
  decide

theorem cFun_releaseAndDeleteSeg :
    cFun (amccTarget view storeCfg) (progSigs clientProg) releaseAndDeleteSegFn =
      some compiledReleaseFun := by
  decide

/-- Full linked CSubset program: `committer.ssim` + generated generic-store shims +
`vl_reserve_append_index` + `vl_release_and_delete_seg`. -/
def linkedProg : CSubset.Program :=
  linkProg (storeProg view storeCfg) [compiledReserveFun, compiledReleaseFun]

theorem linkedProg_ext : ExtOf (storeProg view storeCfg) linkedProg :=
  extOf_linkProg (storeProg view storeCfg) [compiledReserveFun, compiledReleaseFun]

/-- Store interface lifted into `linkedProg` via generic `VLang.AmccStore.liftExt`. -/
def linkedIface (instV : CSubset.Value) :
    VLang.Compile.Iface (amccEnc view storeCfg) (amccTarget view storeCfg) linkedProg
      (WfState view) :=
  liftExt linkedProg_ext
    (amccIface view storeCfg storeProofs ⟨rfl, fun _ _ h => h⟩ instV)

theorem linkedProg_wf : linkedProg.wf = true :=
  wf_of_wfFast (by decide)

theorem linkedProg_lk_reserve :
    CSubset.lookupFun linkedProg "vl_reserve_append_index" = .ok compiledReserveFun := by
  have hpw := (wf_unpack linkedProg_wf).2.2.1
  have hnm : compiledReserveFun.name = "vl_reserve_append_index" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledReserveFun, compiledReleaseFun]) hpw (by simp)

theorem linkedProg_lk_release :
    CSubset.lookupFun linkedProg "vl_release_and_delete_seg" = .ok compiledReleaseFun := by
  have hpw := (wf_unpack linkedProg_wf).2.2.1
  have hnm : compiledReleaseFun.name = "vl_release_and_delete_seg" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledReserveFun, compiledReleaseFun]) hpw (by simp)

theorem linkedProg_progLinked :
    ProgLinked (amccTarget view storeCfg) clientProg linkedProg := by
  intro fd hmem
  simp only [clientProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨compiledReserveFun, cFun_reserveAppendIndex, linkedProg_lk_reserve⟩
  · exact ⟨compiledReleaseFun, cFun_releaseAndDeleteSeg, linkedProg_lk_release⟩

theorem compiledReserveFun_c17Ok : shimC17Ok compiledReserveFun = true := by
  decide

theorem compiledReleaseFun_c17Ok : shimC17Ok compiledReleaseFun = true := by
  decide

theorem linkedProg_c17Ok : C17Ok linkedProg = true :=
  c17Ok_withShims storeProg_c17Ok linkedProg_wf (by
    intro fd hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact compiledReserveFun_c17Ok
    · exact compiledReleaseFun_c17Ok)

theorem linkedProg_printable_normPrint :
    PrintableOkFast (Codegen.PrintParseProof.normPrint linkedProg) = true := by
  decide

/-- **End-to-end ISO C17 theorem for `vl_reserve_append_index` on `committer.ssim`**:
from any initial ISO C17 memory `cm` coupled to a well-formed `committer.ssim` store state `s`,
parsing the printed C header & implementation of `linkedProg` succeeds and executing
`vl_reserve_append_index` under ISO C17 semantics (`CSem.CCallFun`) has **zero C17 UB**
and ends in a state satisfying `ReserveAppendIndexPost` (zero leaked live rows on refusal,
freshness + sorted insertion + full frame on grant) — or a non-compiler `Soft` trap. -/
theorem reserve_append_index_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem)
    (r base epoch stream_id payload_len : Nat)
    (hA : GAbs view m s.1)
    (hr : r ∈ s.view.live p_Replica (.glob view.g))
    (hroom : (s.view.ix i_Replica_tr_seg (.row r)).length + 3 < 2 ^ 29)
    (hbase : base < 2 ^ 64) (hepoch : epoch < 2 ^ 64)
    (hstream : stream_id < 2 ^ 64) (hpay : payload_len < 2 ^ 32)
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped linkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped linkedProg ht m) (has : AllSizesOk linkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.h p_Replica (some r), .int base, .int epoch, .int stream_id, .int payload_len] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy linkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.h p_Replica (some r), .int base, .int epoch, .int stream_id, .int payload_len] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledReserveFun.params.map Prod.snd)) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        ReserveAppendIndexPost s.view r base epoch stream_id payload_len v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_reserve_append_index" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := CSig) v) ∨
         (∃ k, CCallFun cp cm "vl_reserve_append_index" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ :=
    reserve_append_index_spec s r base epoch stream_id payload_len hr hroom hbase hepoch hstream hpay
  have hargs : ∀ x ∈ ([.h p_Replica (some r), .int base, .int epoch, .int stream_id, .int payload_len] :
      List (VLang.Val (Fin view.np))), VOk (G := CSig) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hbase⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hepoch⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hstream⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.lt_trans hpay (by decide))⟩
  have hbp : VLang.bindParams reserveAppendIndexFn.params
      [.h p_Replica (some r), .int base, .int epoch, .int stream_id, .int payload_len] =
      .ok [("rep", .h p_Replica (some r)), ("base", .int base), ("epoch", .int epoch),
           ("stream_id", .int stream_id), ("payload_len", .int payload_len)] := by
    rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs linkedProg_ext instV "vl_"
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "reserve_append_index") (fd := reserveAppendIndexFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun linkedProg_lk_reserve
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

/-- **End-to-end ISO C17 theorem for `vl_release_and_delete_seg` on `committer.ssim`**:
executes `aryRelease a_Seg_hdr` followed by `poolDelete p_Seg` under ISO C17 semantics
with zero undefined behavior, releasing any allocated `Seg.hdr` block and deleting `seg`
from `seg_pool`. -/
theorem release_and_delete_seg_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem) (b : Nat)
    (hA : GAbs view m s.1)
    (hb : b ∈ s.view.live p_Seg (.glob view.g))
    (hout : ∀ k o, b ∉ s.view.ix k o)
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped linkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped linkedProg ht m) (has : AllSizesOk linkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.h p_Seg (some b)] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy linkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.h p_Seg (some b)] :
        List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledReleaseFun.params.map Prod.snd)) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        ReleaseAndDeleteSegPost s.view b v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_release_and_delete_seg" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := CSig) v) ∨
         (∃ k, CCallFun cp cm "vl_release_and_delete_seg" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ := release_and_delete_seg_spec s b hb hout
  have hargs : ∀ x ∈ ([.h p_Seg (some b)] : List (VLang.Val (Fin view.np))), VOk (G := CSig) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; trivial
  have hbp : VLang.bindParams releaseAndDeleteSegFn.params [.h p_Seg (some b)] =
      .ok [("seg", .h p_Seg (some b))] := rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs linkedProg_ext instV "vl_"
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "release_and_delete_seg") (fd := releaseAndDeleteSegFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun linkedProg_lk_release
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

end VLang.AmccStoreClient
