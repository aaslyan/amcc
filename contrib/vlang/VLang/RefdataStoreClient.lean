import VLang.AmccStore
import Generated.RefdataStore
import Amcc.Gen.C17Safety

/-!
# Third End-to-End Generic-Store VLang Client on `refdata.ssim`

Exercises `rpascal` `Smallstr` operations (`strClear`, `strPush`, `strLen`, `strGetByte`)
and unique string-keyed `Thash` lookup (`hashFind` via probe row) on `refdata.ssim`, using
the auto-generated `Generated.RefdataStore`:

1. **`symbolNameRoundtripFn` (`symbol_name_roundtrip`)** — given two byte values `b0`, `b1`:
   - allocates a fresh `Symbol` (`sym`) from `RefDb.sym_pool` (returns `false` on refusal);
   - clears and populates `Symbol.name := [b0, b1]` via `strClear` + 2× `strPush`;
   - reads `RefDb.ind_symname`'s length (`ixN`), reserves `len + 1` buckets (`ixReserveMaybe`),
     rolling back `sym` via `poolDelete p_Symbol` on refusal;
   - inserts `sym` into `RefDb.ind_symname` (`ixInsert`);
   - allocates a probe `Symbol` (`probe`) from `RefDb.sym_pool` (rolling back `sym` from
     `ind_symname` and `sym_pool` on refusal) and populates `probe.name := [b0, b1]`;
   - looks up the inserted `Symbol` by name via `hashFind i_RefDb_ind_symname [probe]`;
   - reads back `strLen` and both bytes via `strGetByte`;
   - deletes `probe` back to `RefDb.sym_pool` (`poolDelete p_Symbol`) and returns
     `(found == sym) && (len == 2) && (c0 == b0) && (c1 == b1)`.
2. **`symbol_name_roundtrip_spec`** — pure VLang-level contract on `Amcc.View.State` from any
   well-formed store state `s`, proved strictly through `VLang.Store.law` and `amccStore_dbInv`:
   - on refusal (`false`), zero live rows are leaked (`db'.live = db.live ∧ db'.ix = db.ix`);
   - on grant (`true`), a fresh `Symbol` row `b` is live in `RefDb.sym_pool`, holds
     `db'.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1]`, is the head of
     `RefDb.ind_symname`, and `probe` has been deleted back to the free list with full frame.
3. **`symbol_name_roundtrip_c17`** & **`symbol_name_roundtrip_c17_start`** — compiles
   `clientProg` to CSubset, links it onto `storeProg view storeCfg`, proves `wf`, `C17Ok`,
   and `PrintableOkFast (normPrint linkedProg)` in the Lean kernel, and transfers the spec
   to the printed ISO C17 program (`CSem.CCallFun`), including directly from `cStartMem` with
   zero memory hypotheses (`compile_correct_c17_normPrint_start`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace VLang.RefdataStoreClient

open Amcc.Logic Amcc.View Amcc.View.GStore VLang VLang.Compile VLang.AmccStore
  Generated.refdata Codegen Codegen.CSem Codegen.CRep Codegen.CCompileProof
  Codegen.CStart Codegen.FastCheck

/-! ## 1. Generated Store Aliases (`Generated.RefdataStore`) -/

abbrev RSig := amccSig view storeCfg

def op_allocSym    : RSig.Op := .poolAllocMaybe p_Symbol
def op_delSym      : RSig.Op := .poolDelete p_Symbol
def op_strClear    : RSig.Op := .strClear sf_Symbol_name
def op_strPush     : RSig.Op := .strPush sf_Symbol_name
def op_strLen      : RSig.Op := .strLen sf_Symbol_name
def op_strGetByte  : RSig.Op := .strGetByte sf_Symbol_name
def op_ixNSymName  : RSig.Op := .ixN i_RefDb_ind_symname
def op_rsvSymName  : RSig.Op := .ixReserveMaybe i_RefDb_ind_symname
def op_insSymName  : RSig.Op := .ixInsert i_RefDb_ind_symname
def op_remSymName  : RSig.Op := .ixRemove i_RefDb_ind_symname
def op_findSymName : RSig.Op := .hashFind i_RefDb_ind_symname

/-! ## 2. VLang Client (`symbol_name_roundtrip`) -/

/-- VLang function `symbol_name_roundtrip`:
allocates a `Symbol`, sets `Symbol.name := [b0, b1]`, reserves and inserts it into
`RefDb.ind_symname`, finds it again by name using a probe row, verifies `strLen` and
`strGetByte`, deletes the probe row, and returns `true` (or rolls back cleanly on refusal). -/
def symbolNameRoundtripFn : VLang.FunDef RSig where
  name   := "symbol_name_roundtrip"
  params := [("b0", .int), ("b1", .int)]
  locals := [("sym", .h p_Symbol), ("probe", .h p_Symbol), ("found", .h p_Symbol),
             ("cur_n", .int), ("ok", .bool), ("len", .int), ("c0", .int), ("c1", .int)]
  ret    := .bool
  body   := VLang.Stmt.block [
    .op (some "sym") op_allocSym [],
    .ite (.isNull (.var "sym")) (.ret (.blit false)) .skip,
    .op none op_strClear [.var "sym"],
    .op none op_strPush [.var "sym", .var "b0"],
    .op none op_strPush [.var "sym", .var "b1"],
    .op (some "cur_n") op_ixNSymName [],
    .op (some "ok") op_rsvSymName [.bin .add (.var "cur_n") (.lit 1)],
    .ite (.not (.var "ok"))
      (VLang.Stmt.block [.op none op_delSym [.var "sym"], .ret (.blit false)])
      .skip,
    .op none op_insSymName [.var "sym"],
    .op (some "probe") op_allocSym [],
    .ite (.isNull (.var "probe"))
      (VLang.Stmt.block [
        .op none op_remSymName [.var "sym"],
        .op none op_delSym [.var "sym"],
        .ret (.blit false)
      ])
      .skip,
    .op none op_strClear [.var "probe"],
    .op none op_strPush [.var "probe", .var "b0"],
    .op none op_strPush [.var "probe", .var "b1"],
    .op (some "found") op_findSymName [.var "probe"],
    .op (some "len") op_strLen [.var "found"],
    .op (some "c0") op_strGetByte [.var "found", .lit 0],
    .op (some "c1") op_strGetByte [.var "found", .lit 1],
    .op none op_delSym [.var "probe"],
    .ret (.bin .and
      (.bin .and (.bin .eq (.var "found") (.var "sym")) (.bin .eq (.var "len") (.lit 2)))
      (.bin .and (.bin .eq (.var "c0") (.var "b0")) (.bin .eq (.var "c1") (.var "b1"))))
  ]

def clientProg : VLang.Program RSig := ⟨[symbolNameRoundtripFn]⟩

/-! ## 3. Pure VLang-Level Functional Specification -/

/-- Postcondition of `symbol_name_roundtrip` purely on `Amcc.View.State`:
- Refusal (`false`): zero live rows leaked (`db'.live = db.live ∧ db'.ix = db.ix`).
- Grant (`true`): a fresh `Symbol` row `b` is live in `RefDb.sym_pool`, holds
  `db'.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1]`, sits at the head of
  `RefDb.ind_symname`, every other pool and index is unchanged, and every live pre-existing
  row's string fields are unchanged. -/
def SymbolNameRoundtripPost (db : Amcc.View.State view.np view.ni) (b0 b1 : Nat)
    (v : VLang.Val (Fin view.np)) (db' : Amcc.View.State view.np view.ni) : Prop :=
  (v = .bool false ∧ db'.live = db.live ∧ db'.ix = db.ix) ∨
  (v = .bool true ∧
    ∃ b, (∀ t', b ∉ view.allLive db t') ∧
      db'.live p_Symbol (.glob view.g) = b :: db.live p_Symbol (.glob view.g) ∧
      (∀ t' o', (t' ≠ p_Symbol ∨ o' ≠ .glob view.g) → db'.live t' o' = db.live t' o') ∧
      db'.ix i_RefDb_ind_symname (.glob view.g) = b :: db.ix i_RefDb_ind_symname (.glob view.g) ∧
      (∀ k o, (k ≠ i_RefDb_ind_symname ∨ o ≠ .glob view.g) → db'.ix k o = db.ix k o) ∧
      db'.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1] ∧
      (∀ r f, (∃ t', r ∈ view.allLive db t') → db'.sval (.row r) f = db.sval (.row r) f))

private theorem poolOwn_Symbol : view.poolOwn p_Symbol = .root := rfl
private theorem poolDelOk_Symbol : storeCfg.poolDelOk p_Symbol = true := rfl
private theorem getStr_Symbol_name : storeCfg.getStrField sf_Symbol_name = (p_Symbol, "name", 16) := rfl
private theorem ixMeta_ind_symname :
    storeCfg.ixMeta i_RefDb_ind_symname = some (IxMeta.thashStr th_RefDb_ind_symname "name") := rfl
private theorem own_ind_symname : view.own i_RefDb_ind_symname = .root := rfl
private theorem elem_ind_symname : view.elem i_RefDb_ind_symname = p_Symbol := rfl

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

private theorem writeStrKeyOkB_of_not_in_any {db : Amcc.View.State view.np view.ni} {b : Nat}
    (h : ∀ k o, b ∉ db.ix k o) :
    view.writeStrKeyOkB db p_Symbol "name" b = true := by
  simp only [VSch.writeStrKeyOkB, List.all_eq_true]
  intro k _
  split
  · simp only [List.all_eq_true, Bool.not_eq_true']
    intro o _
    cases hc : (db.ix k o).contains b with
    | false => rfl
    | true => exact False.elim (h k o (List.contains_iff_mem.mp hc))
  · rfl

private theorem ownedPoolsEmptyB_Symbol (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedPoolsEmptyB view db p_Symbol b = true := by
  simp [ownedPoolsEmptyB, view, ownedObjsOfRow]

private theorem ownedIxsEmptyB_Symbol (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsEmptyB view db p_Symbol b = true := by
  simp only [ownedIxsEmptyB, List.all_eq_true]
  intro k _
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [view, ownedObjsOfRow]

private theorem ownedIxsUnallocB_Symbol (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedIxsUnallocB view db p_Symbol b = true := by
  simp only [ownedIxsUnallocB, List.all_eq_true]
  intro k _
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [view, ownedObjsOfRow]

private theorem ownedTarysUnallocB_Symbol (db : Amcc.View.State view.np view.ni) (b : Nat) :
    ownedTarysUnallocB view db p_Symbol b = true := by
  simp [ownedTarysUnallocB, view]

private theorem dealloc_alloc_live {db : Amcc.View.State view.np view.ni} {t : Fin view.np} {b : Nat} :
    (view.deallocAt (view.allocAt db t (.glob view.g) b) t (.glob view.g) b).live = db.live := by
  funext t' o
  by_cases h : t' = t ∧ o = .glob view.g
  · obtain ⟨rfl, rfl⟩ := h; simp [VSch.deallocAt, VSch.allocAt]
  · simp [VSch.deallocAt, VSch.allocAt, h]

private theorem runOp_ok {s s' : WfState view} {op : RSig.Op}
    {vs : List (VLang.Val (Fin view.np))} {res : Option (VLang.Val (Fin view.np))}
    (htm : VLang.typesMatch (RSig.args op) vs = .ok ())
    (hpre : Store.pre (G := RSig) (S := WfState view) s.view op vs = true)
    (hrun : Store.run (G := RSig) s op vs = (s', res))
    (hrty : match RSig.res op, res with
      | none, none => True | some t, some v => v.ty = t | _, _ => False) :
    VLang.runOp (G := RSig) s op vs = .ok (s', res) := by
  have hpre' : Store.pre (Store.view (G := RSig) s) op vs = true := hpre
  have h1 : (run view storeCfg s op (vs.map toGVal)).1 = s' := congrArg Prod.fst hrun
  have h2 : (run view storeCfg s op (vs.map toGVal)).2.map ofGVal = res := congrArg Prod.snd hrun
  simp only [VLang.runOp, htm, bind, Except.bind, hpre', ↓reduceIte, h1, h2]
  cases hrt : RSig.res op <;> cases res <;> simp_all

private theorem ranged_nat_lt64 {n : Nat} (hn : n < 2 ^ 64) :
    VLang.ranged (G := RSig) (n : Int) = .ok (.int (n : Int)) := by
  have hhi : VLang.leI (n : Int) RSig.hi = true := by
    rw [VLang.leI_iff]; change (n : Int) ≤ 2 ^ 64 - 1; omega
  have hlo : VLang.leI RSig.lo (n : Int) = true := by
    rw [VLang.leI_iff]; change (0 : Int) ≤ (n : Int); omega
  simp only [VLang.ranged, hlo, hhi, Bool.and_self, ↓reduceIte]

private theorem step_allocSym (s : WfState view) :
    ∃ s' mb,
      VLang.runOp (G := RSig) s op_allocSym [] = .ok (s', some (.h p_Symbol mb)) ∧
      match mb with
      | none => s'.view = s.view
      | some b => (∀ t', b ∉ view.allLive s.view t') ∧
          s'.view = view.allocAt s.view p_Symbol (.glob view.g) b := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_allocSym [] = true := by
    simp [Store.pre, GStore.pre, op_allocSym, storeCfg, poolOwn_Symbol,
      parseOwnArg, poolAllocMaybe_pre, ownObj, isOwnerB]
  have hlaw := Store.law (G := RSig) s op_allocSym [] hpre
  cases hr : Store.run (G := RSig) s op_allocSym [] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, amccStore] at hlaw
    obtain ⟨oa, mb, hoa, hres_eq, po, hpo, hspec⟩ := hlaw
    simp only [List.map_nil, poolOwn_Symbol, parseOwnArg, Option.some.injEq, Prod.mk.injEq, and_true] at hoa
    subst hoa
    simp only [poolOwn_Symbol, ownObj, Option.some.injEq] at hpo; subst hpo
    have hres : res = some (.h p_Symbol mb) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | int _ | bool _ => simp [toGVal] at hres_eq
        | h t' x' =>
          simp only [Option.map_some, toGVal, Option.some.injEq, GVal.h.injEq] at hres_eq
          obtain ⟨rfl, rfl⟩ := hres_eq; rfl
    refine ⟨s', mb, runOp_ok rfl hpre (hres ▸ hr) rfl, ?_⟩
    cases mb with
    | none => exact hspec.1
    | some b => exact hspec

private theorem step_delSym (s : WfState view) (b : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g))
    (hni : ∀ k o, b ∉ s.view.ix k o) :
    ∃ s',
      VLang.runOp (G := RSig) s op_delSym [.h p_Symbol (some b)] = .ok (s', none) ∧
      s'.view = view.deallocAt s.view p_Symbol (.glob view.g) b := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_delSym [.h p_Symbol (some b)] = true := by
    have hniB := notInAnyIxB_of_forall hni
    simp [Store.pre, GStore.pre, op_delSym, poolDelOk_Symbol, poolOwn_Symbol,
      toGVal, parseOwnArg, parseHandleVal, poolDelete_pre, ownObj, isOwnerB,
      hlive, hniB, ownedPoolsEmptyB_Symbol, ownedIxsEmptyB_Symbol, ownedIxsUnallocB_Symbol,
      ownedTarysUnallocB_Symbol]
  have hlaw := Store.law (G := RSig) s op_delSym [.h p_Symbol (some b)] hpre
  cases hr : Store.run (G := RSig) s op_delSym [.h p_Symbol (some b)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_delSym] at hlaw
    obtain ⟨hres_none, oa, vb, mb, hoa, hph, po, hpo, hs'_eq⟩ := hlaw
    have hres : res = none := by cases res <;> simp at hres_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, poolOwn_Symbol, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa
    obtain ⟨rfl, rfl⟩ := hoa
    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [poolOwn_Symbol, ownObj, Option.some.injEq] at hpo; subst hpo
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) trivial, hs'_eq⟩

private theorem step_strClear (s : WfState view) (b : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g))
    (hni : ∀ k o, b ∉ s.view.ix k o) :
    ∃ s',
      VLang.runOp (G := RSig) s op_strClear [.h p_Symbol (some b)] = .ok (s', none) ∧
      s'.view = s.view.setSVal (.row b) "name" [] := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_strClear [.h p_Symbol (some b)] = true := by
    have hwk := writeStrKeyOkB_of_not_in_any hni
    simp [Store.pre, GStore.pre, op_strClear, getStr_Symbol_name, toGVal, parseHandleVal,
      strClear_pre, show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl,
      hlive, hwk]
  have hlaw := Store.law (G := RSig) s op_strClear [.h p_Symbol (some b)] hpre
  cases hr : Store.run (G := RSig) s op_strClear [.h p_Symbol (some b)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_strClear] at hlaw
    rw [getStr_Symbol_name] at hlaw; dsimp only at hlaw
    obtain ⟨hres_none, vb, mb, hvb, hph, b', hmb, hs'_eq⟩ := hlaw
    have hres : res = none := by cases res <;> simp at hres_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, List.cons.injEq, and_true] at hvb; subst hvb
    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [Option.some.injEq] at hmb; subst hmb
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) trivial, hs'_eq⟩

private theorem step_strPush (s : WfState view) (b c : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g))
    (hni : ∀ k o, b ∉ s.view.ix k o) (hc : c < 256) :
    ∃ s',
      VLang.runOp (G := RSig) s op_strPush [.h p_Symbol (some b), .int c] = .ok (s', none) ∧
      s'.view = s.view.setSVal (.row b) "name"
        (Amcc.Gen.Smallstr.addM 16 (s.view.sval (.row b) "name") (UInt8.ofNat c)) := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_strPush [.h p_Symbol (some b), .int c] = true := by
    have hwk := writeStrKeyOkB_of_not_in_any hni
    simp [Store.pre, GStore.pre, op_strPush, getStr_Symbol_name, toGVal, parseHandleVal,
      parseNatVal, strPush_pre,
      show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl,
      hlive, hwk, hc]
  have hlaw := Store.law (G := RSig) s op_strPush [.h p_Symbol (some b), .int c] hpre
  cases hr : Store.run (G := RSig) s op_strPush [.h p_Symbol (some b), .int c] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_strPush] at hlaw
    rw [getStr_Symbol_name] at hlaw; dsimp only at hlaw
    obtain ⟨hres_none, vb, vc, mb, c', hv, hph, hpn, b', hmb, hs'_eq⟩ := hlaw
    have hres : res = none := by cases res <;> simp at hres_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [parseNatVal, Option.some.injEq] at hpn; subst hpn
    simp only [Option.some.injEq] at hmb; subst hmb
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) trivial, hs'_eq⟩

private theorem step_ixN (s : WfState view)
    (hlt : (s.view.ix i_RefDb_ind_symname (.glob view.g)).length < 2 ^ 32) :
    ∃ s',
      VLang.runOp (G := RSig) s op_ixNSymName [] =
        .ok (s', some (.int (s.view.ix i_RefDb_ind_symname (.glob view.g)).length)) ∧
      s'.view = s.view := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_ixNSymName [] = true := by
    simp [Store.pre, GStore.pre, op_ixNSymName, ixMeta_ind_symname, own_ind_symname,
      parseOwnArg, ixN_pre, ownObj, isOwnerB, hlt]
  have hlaw := Store.law (G := RSig) s op_ixNSymName [] hpre
  cases hr : Store.run (G := RSig) s op_ixNSymName [] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_ixNSymName] at hlaw
    obtain ⟨oa, len, hoa, hres_eq, hs'_eq, o, ho, hlen⟩ := hlaw
    simp only [List.map_nil, own_ind_symname, parseOwnArg, Option.some.injEq, Prod.mk.injEq, and_true] at hoa
    subst hoa
    simp only [own_ind_symname, ownObj, Option.some.injEq] at ho; subst ho
    subst hlen
    have hres : res = some (.int (s.view.ix i_RefDb_ind_symname (.glob view.g)).length) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | int x => simp [toGVal] at hres_eq; subst hres_eq; rfl
        | bool _ | h _ _ => simp [toGVal] at hres_eq
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) rfl, hs'_eq⟩

private theorem step_ixReserve (s : WfState view) (n : Nat) (hle : n ≤ 2 ^ 29) :
    ∃ s' ok,
      VLang.runOp (G := RSig) s op_rsvSymName [.int (n : Int)] = .ok (s', some (.bool ok)) ∧
      match ok with
      | true => ∃ cap blk, s'.view = s.view.setIxCB i_RefDb_ind_symname (.glob view.g)
          (s.view.ix i_RefDb_ind_symname (.glob view.g)) cap blk ∧ n ≤ cap
      | false => s'.view = s.view := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_rsvSymName [.int (n : Int)] = true := by
    simp only [Store.pre, GStore.pre, op_rsvSymName, ixMeta_ind_symname, IxMeta.thashStr,
      own_ind_symname, List.map_cons, List.map_nil, toGVal, parseOwnArg, parseNatVal,
      ixReserveMaybe_pre, ownObj, isOwnerB, hle, decide_true, Bool.and_self]
  have hlaw := Store.law (G := RSig) s op_rsvSymName [.int (n : Int)] hpre
  cases hr : Store.run (G := RSig) s op_rsvSymName [.int (n : Int)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_rsvSymName] at hlaw
    obtain ⟨oa, vn, n', ok, hoa, hpn, hres_eq, o, ho, hspec⟩ := hlaw
    simp only [List.map_cons, List.map_nil, toGVal, own_ind_symname, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa
    obtain ⟨rfl, rfl⟩ := hoa
    simp only [parseNatVal, Option.some.injEq] at hpn; subst hpn
    simp only [own_ind_symname, ownObj, Option.some.injEq] at ho; subst ho
    have hres : res = some (.bool ok) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | bool y => simp [toGVal] at hres_eq; subst hres_eq; rfl
        | int _ | h _ _ => simp [toGVal] at hres_eq
    refine ⟨s', ok, runOp_ok rfl hpre (hres ▸ hr) rfl, ?_⟩
    rcases hspec with ⟨rfl, cap, blk, hs'_eq, hcap_ge, _⟩ | ⟨rfl, hs'_eq, _⟩
    · exact ⟨cap, blk, hs'_eq, hcap_ge⟩
    · exact hs'_eq

private theorem step_ixInsert (s : WfState view) (b : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g))
    (hni : ∀ o, b ∉ s.view.ix i_RefDb_ind_symname o)
    (huniq : ∀ r ∈ s.view.ix i_RefDb_ind_symname (.glob view.g),
      s.view.sval (.row r) "name" ≠ s.view.sval (.row b) "name")
    (hlen : (s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 3 < 2 ^ 29)
    (hcap : (s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 1 ≤
      s.view.cap i_RefDb_ind_symname (.glob view.g)) :
    ∃ s',
      VLang.runOp (G := RSig) s op_insSymName [.h p_Symbol (some b)] = .ok (s', none) ∧
      s'.view.live = s.view.live ∧
      s'.view.sval = s.view.sval ∧
      s'.view.ix i_RefDb_ind_symname (.glob view.g) = b :: s.view.ix i_RefDb_ind_symname (.glob view.g) ∧
      (∀ k o, (k ≠ i_RefDb_ind_symname ∨ o ≠ .glob view.g) → s'.view.ix k o = s.view.ix k o) := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_insSymName [.h p_Symbol (some b)] = true := by
    have hniB := notInIxB_of_forall hni
    have hfit : fitB view s.view i_RefDb_ind_symname (.glob view.g) b = true := by
      have hsk : (view.ix i_RefDb_ind_symname).strKey = some "name" := rfl
      have huk : (view.spec s.view i_RefDb_ind_symname).uniqKey = some "name" := rfl
      simp only [fitB, huk, hsk, Option.isNone_some, Option.isSome_some,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne]
      exact huniq
    simp [Store.pre, GStore.pre, op_insSymName, ixMeta_ind_symname, own_ind_symname,
      elem_ind_symname, toGVal, parseOwnArg, parseHandleVal, ixInsert_pre, okBoundB,
      ownObj, isOwnerB,
      show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl,
      hlive, hniB, hfit, hlen, hcap]
  have hlaw := Store.law (G := RSig) s op_insSymName [.h p_Symbol (some b)] hpre
  cases hr : Store.run (G := RSig) s op_insSymName [.h p_Symbol (some b)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_insSymName] at hlaw
    obtain ⟨hres_none, oa, vb, mb, hoa, hph, o, b', ho, hmb, hs'_eq⟩ := hlaw
    have hres : res = none := by cases res <;> simp at hres_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, own_ind_symname, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa
    obtain ⟨rfl, rfl⟩ := hoa
    simp only [elem_ind_symname, parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [own_ind_symname, ownObj, Option.some.injEq] at ho; subst ho
    simp only [Option.some.injEq] at hmb; subst hmb
    refine ⟨s', runOp_ok rfl hpre (hres ▸ hr) trivial, ?_, ?_, ?_, ?_⟩
    · rw [hs'_eq]; rfl
    · rw [hs'_eq]; rfl
    · rw [hs'_eq]; simp [State.setIx, State.setIxC]; rfl
    · intro k o hko
      have hne : ¬ (k = i_RefDb_ind_symname ∧ o = .glob view.g) := by
        rintro ⟨rfl, rfl⟩; rcases hko with h | h <;> exact h rfl
      rw [hs'_eq]; simp [State.setIx, State.setIxC, hne]

private theorem step_ixRemove (s : WfState view) (b : Nat)
    (hin : b ∈ s.view.ix i_RefDb_ind_symname (.glob view.g)) :
    ∃ s',
      VLang.runOp (G := RSig) s op_remSymName [.h p_Symbol (some b)] = .ok (s', none) ∧
      s'.view.live = s.view.live ∧
      s'.view.ix i_RefDb_ind_symname (.glob view.g) = (s.view.ix i_RefDb_ind_symname (.glob view.g)).erase b ∧
      (∀ k o, (k ≠ i_RefDb_ind_symname ∨ o ≠ .glob view.g) → s'.view.ix k o = s.view.ix k o) := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_remSymName [.h p_Symbol (some b)] = true := by
    simp [Store.pre, GStore.pre, op_remSymName, ixMeta_ind_symname, own_ind_symname,
      elem_ind_symname, toGVal, parseOwnArg, parseHandleVal, ixRemove_pre, ownObj, isOwnerB, hin]
  have hlaw := Store.law (G := RSig) s op_remSymName [.h p_Symbol (some b)] hpre
  cases hr : Store.run (G := RSig) s op_remSymName [.h p_Symbol (some b)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_remSymName] at hlaw
    obtain ⟨hres_none, oa, vb, mb, hoa, hph, o, b', ho, hmb, hs'_eq⟩ := hlaw
    have hres : res = none := by cases res <;> simp at hres_none ⊢
    simp only [List.map_cons, List.map_nil, toGVal, own_ind_symname, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa
    obtain ⟨rfl, rfl⟩ := hoa
    simp only [elem_ind_symname, parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [own_ind_symname, ownObj, Option.some.injEq] at ho; subst ho
    simp only [Option.some.injEq] at hmb; subst hmb
    refine ⟨s', runOp_ok rfl hpre (hres ▸ hr) trivial, ?_, ?_, ?_⟩
    · rw [hs'_eq]; rfl
    · rw [hs'_eq]; simp [State.setIx, State.setIxC]
    · intro k o hko
      have hne : ¬ (k = i_RefDb_ind_symname ∧ o = .glob view.g) := by
        rintro ⟨rfl, rfl⟩; rcases hko with h | h <;> exact h rfl
      rw [hs'_eq]; simp [State.setIx, State.setIxC, hne]

private theorem step_hashFind (s : WfState view) (pb : Nat)
    (hlive : pb ∈ s.view.live p_Symbol (.glob view.g)) :
    ∃ s' r,
      VLang.runOp (G := RSig) s op_findSymName [.h p_Symbol (some pb)] = .ok (s', some (.h p_Symbol r)) ∧
      s'.view = s.view ∧
      r = (s.view.ix i_RefDb_ind_symname (.glob view.g)).find?
        (fun x => s.view.sval (.row x) "name" == s.view.sval (.row pb) "name") := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_findSymName [.h p_Symbol (some pb)] = true := by
    simp [Store.pre, GStore.pre, op_findSymName, ixMeta_ind_symname, IxMeta.thashStr,
      own_ind_symname, elem_ind_symname, toGVal, parseOwnArg, parseHandleVal, hashFindStr_pre,
      ownObj, isOwnerB,
      show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl, hlive]
  have hlaw := Store.law (G := RSig) s op_findSymName [.h p_Symbol (some pb)] hpre
  cases hr : Store.run (G := RSig) s op_findSymName [.h p_Symbol (some pb)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_findSymName] at hlaw
    rw [ixMeta_ind_symname] at hlaw; dsimp only [IxMeta.thashStr] at hlaw
    obtain ⟨oa, vk, mkey, r, hoa, hph, hres_eq, hs'_eq, o, bk, ho, hmk, hr_eq⟩ := hlaw
    simp only [List.map_cons, List.map_nil, toGVal, own_ind_symname, parseOwnArg,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hoa
    obtain ⟨rfl, rfl⟩ := hoa
    simp only [elem_ind_symname, parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [own_ind_symname, ownObj, Option.some.injEq] at ho; subst ho
    simp only [Option.some.injEq] at hmk; subst hmk
    have hres : res = some (.h p_Symbol r) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | int _ | bool _ => simp [toGVal] at hres_eq
        | h t' x' =>
          simp only [Option.map_some, toGVal, Option.some.injEq, GVal.h.injEq] at hres_eq
          obtain ⟨rfl, rfl⟩ := hres_eq; rfl
    exact ⟨s', r, runOp_ok rfl hpre (hres ▸ hr) rfl, hs'_eq, hr_eq⟩

private theorem step_strLen (s : WfState view) (b : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g)) :
    ∃ s',
      VLang.runOp (G := RSig) s op_strLen [.h p_Symbol (some b)] =
        .ok (s', some (.int (s.view.sval (.row b) "name").length)) ∧
      s'.view = s.view := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_strLen [.h p_Symbol (some b)] = true := by
    simp [Store.pre, GStore.pre, op_strLen, getStr_Symbol_name, toGVal, parseHandleVal,
      strLen_pre, show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl, hlive]
  have hlaw := Store.law (G := RSig) s op_strLen [.h p_Symbol (some b)] hpre
  cases hr : Store.run (G := RSig) s op_strLen [.h p_Symbol (some b)] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_strLen] at hlaw
    rw [getStr_Symbol_name] at hlaw; dsimp only at hlaw
    obtain ⟨vb, mb, len, hvb, hph, hres_eq, hs'_eq, b', hmb, hlen⟩ := hlaw
    simp only [List.map_cons, List.map_nil, toGVal, List.cons.injEq, and_true] at hvb; subst hvb
    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [Option.some.injEq] at hmb; subst hmb
    subst hlen
    have hres : res = some (.int (s.view.sval (.row b) "name").length) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | int x => simp [toGVal] at hres_eq; subst hres_eq; rfl
        | bool _ | h _ _ => simp [toGVal] at hres_eq
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) rfl, hs'_eq⟩

private theorem step_strGetByte (s : WfState view) (b idx : Nat)
    (hlive : b ∈ s.view.live p_Symbol (.glob view.g))
    (hidx : idx < (s.view.sval (.row b) "name").length) :
    ∃ s',
      VLang.runOp (G := RSig) s op_strGetByte [.h p_Symbol (some b), .int idx] =
        .ok (s', some (.int ((s.view.sval (.row b) "name").getD idx 0).toNat)) ∧
      s'.view = s.view := by
  have hpre : Store.pre (G := RSig) (S := WfState view) s.view op_strGetByte
      [.h p_Symbol (some b), .int idx] = true := by
    simp [Store.pre, GStore.pre, op_strGetByte, getStr_Symbol_name, toGVal, parseHandleVal,
      parseNatVal, strGetByte_pre,
      show view.allLive s.view p_Symbol = s.view.live p_Symbol (.glob view.g) from rfl, hlive, hidx]
  have hlaw := Store.law (G := RSig) s op_strGetByte [.h p_Symbol (some b), .int idx] hpre
  cases hr : Store.run (G := RSig) s op_strGetByte [.h p_Symbol (some b), .int idx] with
  | mk s' res =>
    rw [hr] at hlaw; dsimp only [Store.view, Store.spec, amccStore, GStore.spec, op_strGetByte] at hlaw
    rw [getStr_Symbol_name] at hlaw; dsimp only at hlaw
    obtain ⟨vb, vi, mb, idx', byte, hv, hph, hpn, hres_eq, hs'_eq, b', hmb, _, hbyte⟩ := hlaw
    simp only [List.map_cons, List.map_nil, toGVal, List.cons.injEq, and_true] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [parseHandleVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hph; subst hph
    simp only [parseNatVal, Option.some.injEq] at hpn; subst hpn
    simp only [Option.some.injEq] at hmb; subst hmb
    rw [hbyte] at hres_eq
    have hres : res = some (.int ((s.view.sval (.row b) "name").getD idx 0).toNat) := by
      cases res with
      | none => simp at hres_eq
      | some v =>
        cases v with
        | int x => simp [toGVal] at hres_eq; subst hres_eq; rfl
        | bool _ | h _ _ => simp [toGVal] at hres_eq
    exact ⟨s', runOp_ok rfl hpre (hres ▸ hr) rfl, hs'_eq⟩

private theorem exec_seq {f : Nat} {a b : VLang.Stmt RSig} {st st1 : VLang.St RSig (WfState view)}
    {res : Except VLang.Err (VLang.St RSig (WfState view) × VLang.Outcome (Fin view.np))}
    (ha : VLang.execStmt clientProg f a st = .ok (st1, .normal))
    (hb : VLang.execStmt clientProg f b st1 = res) :
    VLang.execStmt clientProg (f + 1) (.seq a b) st = res := by
  simp only [VLang.execStmt, bind, Except.bind, ha, hb]

private theorem exec_seq_ret {f : Nat} {a b : VLang.Stmt RSig} {st st1 : VLang.St RSig (WfState view)}
    {v : VLang.Val (Fin view.np)}
    (ha : VLang.execStmt clientProg f a st = .ok (st1, .ret v)) :
    VLang.execStmt clientProg (f + 1) (.seq a b) st = .ok (st1, .ret v) := by
  simp only [VLang.execStmt, bind, Except.bind, ha]

private theorem runEntry_sym {s s' : WfState view} {b0 b1 : Nat} {v : Bool}
    {env' : List (String × VLang.Val (Fin view.np))}
    (h : VLang.execStmt clientProg 30 symbolNameRoundtripFn.body
      { store := s,
        env := [("b0", .int b0), ("b1", .int b1), ("sym", .h p_Symbol none),
                ("probe", .h p_Symbol none), ("found", .h p_Symbol none),
                ("cur_n", .int 0), ("ok", .bool false), ("len", .int 0),
                ("c0", .int 0), ("c1", .int 0)] } = .ok ({ store := s', env := env' }, .ret (.bool v))) :
    VLang.runEntry clientProg 30 "symbol_name_roundtrip" [.int b0, .int b1] s = .ok (.bool v, s') := by
  have h1 : VLang.lookupFun clientProg "symbol_name_roundtrip" = .ok symbolNameRoundtripFn := rfl
  have h2 : VLang.bindParams symbolNameRoundtripFn.params [.int b0, .int b1] =
      .ok [("b0", .int b0), ("b1", .int b1)] := rfl
  have h3 : [("b0", .int b0), ("b1", .int b1)] ++
      symbolNameRoundtripFn.locals.map (fun x => (x.1, x.2.default)) =
      [("b0", .int b0), ("b1", .int b1), ("sym", .h p_Symbol none),
       ("probe", .h p_Symbol none), ("found", .h p_Symbol none),
       ("cur_n", .int 0), ("ok", .bool false), ("len", .int 0),
       ("c0", .int 0), ("c1", .int 0)] := rfl
  simp only [VLang.runEntry, h1, h2, h3, bind, Except.bind, h]
  rfl

/-- **Pure VLang-level functional correctness of `symbol_name_roundtrip`** on `amccStore view storeCfg`.
Proved strictly through `VLang.Store.law` and `amccStore_dbInv` — no C memory or allocator reasoning. -/
theorem symbol_name_roundtrip_spec (s : WfState view) (b0 b1 : Nat)
    (hb0 : b0 < 256) (hb1 : b1 < 256)
    (hroom : (s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 4 < 2 ^ 29)
    (huniq : ∀ r ∈ s.view.ix i_RefDb_ind_symname (.glob view.g),
      s.view.sval (.row r) "name" ≠ [UInt8.ofNat b0, UInt8.ofNat b1]) :
    ∃ v s',
      VLang.runEntry clientProg 30 "symbol_name_roundtrip" [.int b0, .int b1] s = .ok (v, s') ∧
      SymbolNameRoundtripPost s.view b0 b1 v s'.view := by
  have hInv0 : DbInv view s.view := amccStore_dbInv view storeCfg s
  obtain ⟨s1, mb1, hrunOp1, hspec1⟩ := step_allocSym s
  cases mb1 with
  | none =>
    refine ⟨.bool false, s1, ?_, Or.inl ⟨rfl, by rw [hspec1], by rw [hspec1]⟩⟩
    apply runEntry_sym
    simp only [symbolNameRoundtripFn, VLang.Stmt.block]
    refine exec_seq (by simp [VLang.execStmt, hrunOp1, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
    exact exec_seq_ret (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl)
  | some b =>
    obtain ⟨hfreshB, hs1_eq⟩ := hspec1
    have hb_live1 : b ∈ s1.view.live p_Symbol (.glob view.g) := by rw [hs1_eq]; simp [VSch.allocAt]
    have hs1_ix : s1.view.ix = s.view.ix := by rw [hs1_eq]; rfl
    have hb_not_ix1 : ∀ k o, b ∉ s1.view.ix k o := fun k o hm => by
      rw [hs1_ix] at hm; exact hfreshB (view.elem k) (hInv0.ixLive k o b hm)
    obtain ⟨s2, hrunOp2, hs2_eq⟩ := step_strClear s1 b hb_live1 hb_not_ix1
    have hs2_live : s2.view.live = s1.view.live := by rw [hs2_eq]; rfl
    have hs2_ix : s2.view.ix = s.view.ix := by rw [hs2_eq]; exact hs1_ix
    have hb_live2 : b ∈ s2.view.live p_Symbol (.glob view.g) := by rw [hs2_live]; exact hb_live1
    have hb_not_ix2 : ∀ k o, b ∉ s2.view.ix k o := fun k o hm => by
      rw [hs2_ix] at hm; exact hfreshB (view.elem k) (hInv0.ixLive k o b hm)
    obtain ⟨s3, hrunOp3, hs3_eq⟩ := step_strPush s2 b b0 hb_live2 hb_not_ix2 hb0
    have hs3_live : s3.view.live = s1.view.live := by rw [hs3_eq]; exact hs2_live
    have hs3_ix : s3.view.ix = s.view.ix := by rw [hs3_eq]; exact hs2_ix
    have hb_live3 : b ∈ s3.view.live p_Symbol (.glob view.g) := by rw [hs3_live]; exact hb_live1
    have hb_not_ix3 : ∀ k o, b ∉ s3.view.ix k o := fun k o hm => by
      rw [hs3_ix] at hm; exact hfreshB (view.elem k) (hInv0.ixLive k o b hm)
    have hb_sval3 : s3.view.sval (.row b) "name" = [UInt8.ofNat b0] := by
      rw [hs3_eq, hs2_eq]; simp [State.setSVal, Amcc.Gen.Smallstr.addM]
    obtain ⟨s4, hrunOp4, hs4_eq⟩ := step_strPush s3 b b1 hb_live3 hb_not_ix3 hb1
    have hs4_live : s4.view.live = s1.view.live := by rw [hs4_eq]; exact hs3_live
    have hs4_ix : s4.view.ix = s.view.ix := by rw [hs4_eq]; exact hs3_ix
    have hb_sval4 : s4.view.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1] := by
      rw [hs4_eq]; simp only [State.setSVal, hb_sval3]; rfl
    have hlt32 : (s4.view.ix i_RefDb_ind_symname (.glob view.g)).length < 2 ^ 32 := by
      rw [hs4_ix]; omega
    obtain ⟨s5, hrunOp5, hs5_eq⟩ := step_ixN s4 hlt32
    rw [hs4_ix] at hrunOp5
    have hrLit0 : VLang.ranged (G := RSig) 0 = .ok (.int 0) := by
      simp [VLang.ranged, VLang.leI, RSig, amccSig]
    have hrLit1 : VLang.ranged (G := RSig) 1 = .ok (.int 1) := by
      simp [VLang.ranged, VLang.leI, RSig, amccSig]
    have hrLit2 : VLang.ranged (G := RSig) 2 = .ok (.int 2) := by
      simp [VLang.ranged, VLang.leI, RSig, amccSig]
    have hadd_eq : (((s.view.ix i_RefDb_ind_symname (.glob view.g)).length : Int) + 1) =
        ↑((s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 1) :=
      (Int.natCast_add _ 1).symm
    have hrangedAdd : VLang.ranged (G := RSig)
        (((s.view.ix i_RefDb_ind_symname (.glob view.g)).length : Int) + 1) =
        .ok (.int ↑((s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 1)) := by
      rw [hadd_eq]; exact ranged_nat_lt64 (by omega)
    obtain ⟨s6, ok6, hrunOp6, hspec6⟩ :=
      step_ixReserve s5 ((s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 1) (by omega)
    rw [← hadd_eq] at hrunOp6
    cases ok6 with
    | false =>
      have hs6_live : s6.view.live = s1.view.live := by rw [hspec6, hs5_eq]; exact hs4_live
      have hs6_ix : s6.view.ix = s.view.ix := by rw [hspec6, hs5_eq]; exact hs4_ix
      have hb_live6 : b ∈ s6.view.live p_Symbol (.glob view.g) := by rw [hs6_live]; exact hb_live1
      have hb_not_ix6 : ∀ k o, b ∉ s6.view.ix k o := fun k o hm => by
        rw [hs6_ix] at hm; exact hfreshB (view.elem k) (hInv0.ixLive k o b hm)
      obtain ⟨s7, hrunOp7, hs7_eq⟩ := step_delSym s6 b hb_live6 hb_not_ix6
      have hs7_live : s7.view.live = s.view.live := by
        funext t' o'
        by_cases hto : t' = p_Symbol ∧ o' = .glob view.g
        · obtain ⟨rfl, rfl⟩ := hto
          rw [hs7_eq]; simp [VSch.deallocAt, hs6_live, hs1_eq, VSch.allocAt]
        · rw [hs7_eq]; simp [VSch.deallocAt, hto, hs6_live, hs1_eq, VSch.allocAt]
      have hs7_ix : s7.view.ix = s.view.ix := by rw [hs7_eq]; exact hs6_ix
      refine ⟨.bool false, s7, ?_, Or.inl ⟨rfl, hs7_live, hs7_ix⟩⟩
      apply runEntry_sym
      simp only [symbolNameRoundtripFn, VLang.Stmt.block]
      refine exec_seq (by simp [VLang.execStmt, hrunOp1, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp2, VLang.bindResult, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp3, VLang.bindResult, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp4, VLang.bindResult, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, hrunOp5, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
      refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.evalBin, hrLit1, hrangedAdd, VLang.lookupVar, hrunOp6, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
      exact exec_seq_ret (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, hrunOp7, VLang.bindResult, bind, Except.bind]; rfl)
    | true =>
      obtain ⟨cap6, blk6, hs6_eq, hcap6_ge⟩ := hspec6
      have hs6_live : s6.view.live = s1.view.live := by
        rw [hs6_eq]; simp [State.setIxCB, hs5_eq, hs4_live]
      have hs6_ix : s6.view.ix = s.view.ix := by
        funext k o; rw [hs6_eq]; simp only [State.setIxCB]
        split
        · next h => obtain ⟨rfl, rfl⟩ := h; rw [hs5_eq, hs4_ix]
        · rw [hs5_eq, hs4_ix]
      have hs6_cap : s6.view.cap i_RefDb_ind_symname (.glob view.g) = cap6 := by
        rw [hs6_eq]; simp [State.setIxCB]
      have hs6_sval : s6.view.sval = s4.view.sval := by
        rw [hs6_eq]; simp [State.setIxCB, hs5_eq]
      have hb_live6 : b ∈ s6.view.live p_Symbol (.glob view.g) := by rw [hs6_live]; exact hb_live1
      have hb_sval6 : s6.view.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1] := by
        rw [hs6_sval]; exact hb_sval4
      have huniq6 : ∀ r ∈ s6.view.ix i_RefDb_ind_symname (.glob view.g),
          s6.view.sval (.row r) "name" ≠ s6.view.sval (.row b) "name" := by
        intro r hr
        rw [hs6_ix] at hr
        have hrb : r ≠ b := fun h => hfreshB p_Symbol (h ▸ hInv0.ixLive i_RefDb_ind_symname (.glob view.g) r hr)
        have hr_sval : s6.view.sval (.row r) "name" = s.view.sval (.row r) "name" := by
          rw [hs6_sval, hs4_eq, hs3_eq, hs2_eq]
          have hne : Obj.row r ≠ .row b := fun h => hrb (Obj.row.inj h)
          simp [State.setSVal, hne, hs1_eq, VSch.allocAt, hrb]
        rw [hr_sval, hb_sval6]; exact huniq r hr
      obtain ⟨s7, hrunOp7, hs7_live', hs7_sval', hs7_ix_self', hs7_ix_other'⟩ :=
        step_ixInsert s6 b hb_live6
          (fun o hm => by rw [hs6_ix] at hm; exact hfreshB p_Symbol (hInv0.ixLive i_RefDb_ind_symname o b hm))
          huniq6 (by rw [hs6_ix]; omega) (by rw [hs6_ix, hs6_cap]; exact hcap6_ge)
      have hInv7 : DbInv view s7.view := amccStore_dbInv view storeCfg s7
      have hs7_live : s7.view.live = s1.view.live := hs7_live'.trans hs6_live
      have hs7_sval : s7.view.sval = s4.view.sval := hs7_sval'.trans hs6_sval
      have hs7_ix_self : s7.view.ix i_RefDb_ind_symname (.glob view.g) =
          b :: s.view.ix i_RefDb_ind_symname (.glob view.g) := by rw [hs7_ix_self', hs6_ix]
      have hs7_ix_other : ∀ k o, (k ≠ i_RefDb_ind_symname ∨ o ≠ .glob view.g) →
          s7.view.ix k o = s.view.ix k o := fun k o hko => by rw [hs7_ix_other' k o hko, hs6_ix]
      obtain ⟨s8, mb8, hrunOp8, hspec8⟩ := step_allocSym s7
      cases mb8 with
      | none =>
        have hb_in8 : b ∈ s8.view.ix i_RefDb_ind_symname (.glob view.g) := by
          rw [hspec8, hs7_ix_self]; simp
        obtain ⟨s9, hrunOp9, hs9_live', hs9_ix_self', hs9_ix_other'⟩ := step_ixRemove s8 b hb_in8
        have hs9_ix : s9.view.ix = s.view.ix := by
          funext k o
          by_cases hko : k = i_RefDb_ind_symname ∧ o = .glob view.g
          · obtain ⟨rfl, rfl⟩ := hko; rw [hs9_ix_self', hspec8, hs7_ix_self]; simp
          · have hko' : k ≠ i_RefDb_ind_symname ∨ o ≠ .glob view.g := by
              by_cases hk : k = i_RefDb_ind_symname
              · exact Or.inr (fun ho => hko ⟨hk, ho⟩)
              · exact Or.inl hk
            rw [hs9_ix_other' k o hko', hspec8]; exact hs7_ix_other k o hko'
        have hs9_live : s9.view.live = s1.view.live := by rw [hs9_live', hspec8]; exact hs7_live
        have hb_live9 : b ∈ s9.view.live p_Symbol (.glob view.g) := by rw [hs9_live]; exact hb_live1
        have hb_not_ix9 : ∀ k o, b ∉ s9.view.ix k o := fun k o hm => by
          rw [hs9_ix] at hm; exact hfreshB (view.elem k) (hInv0.ixLive k o b hm)
        obtain ⟨s10, hrunOp10, hs10_eq⟩ := step_delSym s9 b hb_live9 hb_not_ix9
        have hs10_live : s10.view.live = s.view.live := by
          funext t' o'
          by_cases hto : t' = p_Symbol ∧ o' = .glob view.g
          · obtain ⟨rfl, rfl⟩ := hto
            rw [hs10_eq]; simp [VSch.deallocAt, hs9_live, hs1_eq, VSch.allocAt]
          · rw [hs10_eq]; simp [VSch.deallocAt, hto, hs9_live, hs1_eq, VSch.allocAt]
        have hs10_ix : s10.view.ix = s.view.ix := by rw [hs10_eq]; exact hs9_ix
        refine ⟨.bool false, s10, ?_, Or.inl ⟨rfl, hs10_live, hs10_ix⟩⟩
        apply runEntry_sym
        simp only [symbolNameRoundtripFn, VLang.Stmt.block]
        refine exec_seq (by simp [VLang.execStmt, hrunOp1, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp2, VLang.bindResult, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp3, VLang.bindResult, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp4, VLang.bindResult, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, hrunOp5, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.evalBin, hrLit1, hrangedAdd, VLang.lookupVar, hrunOp6, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp7, VLang.bindResult, bind, Except.bind]; rfl) ?_
        refine exec_seq (by simp [VLang.execStmt, hrunOp8, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
        exact exec_seq_ret (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, hrunOp9, hrunOp10, VLang.bindResult, bind, Except.bind]; rfl)
      | some pb =>
        obtain ⟨hfreshPb, hs8_eq⟩ := hspec8
        have hpb_ne_b : pb ≠ b := fun h => hfreshPb p_Symbol (by
          change pb ∈ s7.view.live p_Symbol (.glob view.g); rw [h, hs7_live]; exact hb_live1)
        have hpb_live8 : pb ∈ s8.view.live p_Symbol (.glob view.g) := by rw [hs8_eq]; simp [VSch.allocAt]
        have hb_live8 : b ∈ s8.view.live p_Symbol (.glob view.g) := by
          rw [hs8_eq]; simp [VSch.allocAt, hs7_live, hb_live1]
        have hs8_ix : s8.view.ix = s7.view.ix := by rw [hs8_eq]; rfl
        have hpb_not_ix8 : ∀ k o, pb ∉ s8.view.ix k o := fun k o hm => by
          rw [hs8_ix] at hm; exact hfreshPb (view.elem k) (hInv7.ixLive k o pb hm)
        obtain ⟨s9, hrunOp9, hs9_eq⟩ := step_strClear s8 pb hpb_live8 hpb_not_ix8
        have hs9_live : s9.view.live = s8.view.live := by rw [hs9_eq]; rfl
        have hs9_ix : s9.view.ix = s7.view.ix := by rw [hs9_eq]; exact hs8_ix
        have hpb_live9 : pb ∈ s9.view.live p_Symbol (.glob view.g) := by rw [hs9_live]; exact hpb_live8
        have hpb_not_ix9 : ∀ k o, pb ∉ s9.view.ix k o := fun k o hm => by
          rw [hs9_ix] at hm; exact hfreshPb (view.elem k) (hInv7.ixLive k o pb hm)
        obtain ⟨s10, hrunOp10, hs10_eq⟩ := step_strPush s9 pb b0 hpb_live9 hpb_not_ix9 hb0
        have hs10_live : s10.view.live = s8.view.live := by rw [hs10_eq]; exact hs9_live
        have hs10_ix : s10.view.ix = s7.view.ix := by rw [hs10_eq]; exact hs9_ix
        have hpb_live10 : pb ∈ s10.view.live p_Symbol (.glob view.g) := by rw [hs10_live]; exact hpb_live8
        have hpb_not_ix10 : ∀ k o, pb ∉ s10.view.ix k o := fun k o hm => by
          rw [hs10_ix] at hm; exact hfreshPb (view.elem k) (hInv7.ixLive k o pb hm)
        have hpb_sval10 : s10.view.sval (.row pb) "name" = [UInt8.ofNat b0] := by
          rw [hs10_eq, hs9_eq]; simp [State.setSVal, Amcc.Gen.Smallstr.addM]
        obtain ⟨s11, hrunOp11, hs11_eq⟩ := step_strPush s10 pb b1 hpb_live10 hpb_not_ix10 hb1
        have hs11_live : s11.view.live = s8.view.live := by rw [hs11_eq]; exact hs10_live
        have hs11_ix : s11.view.ix = s7.view.ix := by rw [hs11_eq]; exact hs10_ix
        have hpb_live11 : pb ∈ s11.view.live p_Symbol (.glob view.g) := by rw [hs11_live]; exact hpb_live8
        have hb_live11 : b ∈ s11.view.live p_Symbol (.glob view.g) := by rw [hs11_live]; exact hb_live8
        have hpb_sval11 : s11.view.sval (.row pb) "name" = [UInt8.ofNat b0, UInt8.ofNat b1] := by
          rw [hs11_eq]; simp only [State.setSVal, hpb_sval10]; rfl
        have hb_sval11 : s11.view.sval (.row b) "name" = [UInt8.ofNat b0, UInt8.ofNat b1] := by
          have hne : Obj.row b ≠ .row pb := fun h => hpb_ne_b (Obj.row.inj h).symm
          rw [hs11_eq, hs10_eq, hs9_eq]
          simp only [State.setSVal, hne, false_and, ↓reduceIte, hs8_eq, VSch.allocAt,
            hpb_ne_b.symm, hs7_sval, hb_sval4]
        obtain ⟨s12, r12, hrunOp12, hs12_eq, hr12_eq⟩ := step_hashFind s11 pb hpb_live11
        have hr12_some : r12 = some b := by
          rw [hr12_eq, hs11_ix, hs7_ix_self]; simp [List.find?, hb_sval11, hpb_sval11]
        subst hr12_some
        obtain ⟨s13, hrunOp13, hs13_eq⟩ := step_strLen s12 b (by rw [hs12_eq]; exact hb_live11)
        rw [hs12_eq, hb_sval11] at hrunOp13
        obtain ⟨s14, hrunOp14, hs14_eq⟩ := step_strGetByte s13 b 0
          (by rw [hs13_eq, hs12_eq]; exact hb_live11) (by rw [hs13_eq, hs12_eq, hb_sval11]; simp)
        have hbyte14 : ((s13.view.sval (.row b) "name").getD 0 0).toNat = b0 := by
          rw [hs13_eq, hs12_eq, hb_sval11]; simp [List.getD, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb0]
        rw [hbyte14] at hrunOp14
        change VLang.runOp (G := RSig) s13 op_strGetByte [.h p_Symbol (some b), .int 0] =
          .ok (s14, some (.int b0)) at hrunOp14
        obtain ⟨s15, hrunOp15, hs15_eq⟩ := step_strGetByte s14 b 1
          (by rw [hs14_eq, hs13_eq, hs12_eq]; exact hb_live11)
          (by rw [hs14_eq, hs13_eq, hs12_eq, hb_sval11]; simp)
        have hbyte15 : ((s14.view.sval (.row b) "name").getD 1 0).toNat = b1 := by
          rw [hs14_eq, hs13_eq, hs12_eq, hb_sval11]; simp [List.getD, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb1]
        rw [hbyte15] at hrunOp15
        change VLang.runOp (G := RSig) s14 op_strGetByte [.h p_Symbol (some b), .int 1] =
          .ok (s15, some (.int b1)) at hrunOp15
        have hs15_eq11 : s15.view = s11.view := by rw [hs15_eq, hs14_eq, hs13_eq, hs12_eq]
        obtain ⟨s16, hrunOp16, hs16_eq⟩ := step_delSym s15 pb (by rw [hs15_eq11]; exact hpb_live11)
          (fun k o hm => by rw [hs15_eq11, hs11_ix] at hm; exact hfreshPb (view.elem k) (hInv7.ixLive k o pb hm))
        refine ⟨.bool true, s16, ?_, Or.inr ⟨rfl, b, hfreshB, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · apply runEntry_sym
          simp only [symbolNameRoundtripFn, VLang.Stmt.block]
          refine exec_seq (by simp [VLang.execStmt, hrunOp1, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp2, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp3, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp4, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, hrunOp5, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.evalBin, hrLit1, hrangedAdd, VLang.lookupVar, hrunOp6, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp7, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, hrunOp8, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, VLang.asBool, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp9, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp10, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp11, VLang.bindResult, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp12, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp13, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, hrLit0, VLang.lookupVar, hrunOp14, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, hrLit1, VLang.lookupVar, hrunOp15, VLang.bindResult, VLang.setVar, bind, Except.bind]; rfl) ?_
          refine exec_seq (by simp [VLang.execStmt, VLang.evalExpr, VLang.lookupVar, hrunOp16, VLang.bindResult, bind, Except.bind]; rfl) ?_
          simp [VLang.execStmt, VLang.evalExpr, VLang.evalBin, hrLit2, VLang.lookupVar, bind, Except.bind]; rfl
        · rw [hs16_eq]
          simp [VSch.deallocAt, hs15_eq11, hs11_live, hs8_eq, VSch.allocAt, hs7_live, hs1_eq]
        · intro t' o' hto
          have hne : ¬ (t' = p_Symbol ∧ o' = .glob view.g) := by
            rintro ⟨rfl, rfl⟩; rcases hto with h | h <;> exact h rfl
          rw [hs16_eq]
          simp [VSch.deallocAt, hne, hs15_eq11, hs11_live, hs8_eq, VSch.allocAt, hs7_live, hs1_eq]
        · rw [hs16_eq]; simp [VSch.deallocAt, hs15_eq11, hs11_ix, hs7_ix_self]
        · intro k o hko
          rw [hs16_eq]; simp only [VSch.deallocAt, hs15_eq11, hs11_ix]
          exact hs7_ix_other k o hko
        · rw [hs16_eq]; simp only [VSch.deallocAt, hs15_eq11]; exact hb_sval11
        · intro r f ⟨t', hrt'⟩
          have hrb : r ≠ b := fun h => hfreshB t' (h ▸ hrt')
          have hrpb : r ≠ pb := fun h => hfreshPb t' (by
            rw [← h]
            cases t' with
            | mk i hi =>
              match i with
              | 0 =>
                change r ∈ s7.view.live p_Symbol (.glob view.g)
                rw [hs7_live, hs1_eq]; simp [VSch.allocAt]; exact Or.inr hrt'
              | 1 =>
                change r ∈ s7.view.live ⟨1, hi⟩ (.glob view.g)
                rw [hs7_live, hs1_eq]
                simpa [VSch.allLive, VSch.allLiveFuel, VSch.allocAt, view, p_Symbol] using hrt'
              | 2 =>
                change r ∈ s7.view.live ⟨2, hi⟩ (.glob view.g)
                rw [hs7_live, hs1_eq]
                simpa [VSch.allLive, VSch.allLiveFuel, VSch.allocAt, view, p_Symbol] using hrt')
          have hneB : Obj.row r ≠ .row b := fun h => hrb (Obj.row.inj h)
          have hnePb : Obj.row r ≠ .row pb := fun h => hrpb (Obj.row.inj h)
          rw [hs16_eq]; simp only [VSch.deallocAt, hs15_eq11]
          rw [hs11_eq, hs10_eq, hs9_eq]
          simp only [State.setSVal, hnePb, false_and, ↓reduceIte, hs8_eq,
            VSch.allocAt, hrpb, hs7_sval, hs4_eq, hs3_eq, hs2_eq, hneB,
            hs1_eq, hrb]

/-! ## 4. Compilation, `C17Ok`, `FastCheck` (`normPrint`), and ISO C17 Transfer -/

/-- Compiled CSubset function for `symbol_name_roundtrip`. -/
def compiledSymbolNameRoundtripFun : CSubset.FunDef :=
  (cFun (amccTarget view storeCfg) (progSigs clientProg) symbolNameRoundtripFn).get
    (by decide)

theorem cFun_symbolNameRoundtrip :
    cFun (amccTarget view storeCfg) (progSigs clientProg) symbolNameRoundtripFn =
      some compiledSymbolNameRoundtripFun := by
  decide

/-- Full linked CSubset program: `refdata.ssim` + generated generic-store shims +
`vl_symbol_name_roundtrip`. -/
def linkedProg : CSubset.Program :=
  linkProg (storeProg view storeCfg) [compiledSymbolNameRoundtripFun]

theorem linkedProg_ext : ExtOf (storeProg view storeCfg) linkedProg :=
  extOf_linkProg (storeProg view storeCfg) [compiledSymbolNameRoundtripFun]

theorem linkedProg_wf : linkedProg.wf = true :=
  wf_of_wfFast (by decide)

theorem linkedProg_lk_symbolNameRoundtrip :
    CSubset.lookupFun linkedProg "vl_symbol_name_roundtrip" = .ok compiledSymbolNameRoundtripFun := by
  have hpw := (wf_unpack linkedProg_wf).2.2.1
  have hnm : compiledSymbolNameRoundtripFun.name = "vl_symbol_name_roundtrip" := by decide
  rw [← hnm]
  exact lookupFun_withShims_mem (p := storeProg view storeCfg)
    (shims := [compiledSymbolNameRoundtripFun]) hpw (by simp)

theorem linkedProg_progLinked :
    ProgLinked (amccTarget view storeCfg) clientProg linkedProg := by
  intro fd hmem
  simp only [clientProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨compiledSymbolNameRoundtripFun, cFun_symbolNameRoundtrip, linkedProg_lk_symbolNameRoundtrip⟩

theorem compiledSymbolNameRoundtripFun_c17Ok : shimC17Ok compiledSymbolNameRoundtripFun = true := by
  decide

theorem linkedProg_c17Ok : C17Ok linkedProg = true :=
  c17Ok_withShims storeProg_c17Ok linkedProg_wf (by
    intro fd hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    exact compiledSymbolNameRoundtripFun_c17Ok)

theorem linkedProg_printable_normPrint :
    PrintableOkFast (Codegen.PrintParseProof.normPrint linkedProg) = true := by
  decide

/-- **End-to-end ISO C17 theorem for `vl_symbol_name_roundtrip` on `refdata.ssim`**:
transfers `symbol_name_roundtrip_spec` (setting `Symbol.name`, inserting into `RefDb.ind_symname`,
finding by name via probe row, reading back length & bytes, deleting probe row) to printed ISO C17. -/
theorem symbol_name_roundtrip_c17
    (instV : CSubset.Value) (s : WfState view) (m : CSubset.Mem)
    (b0 b1 : Nat)
    (hA : GAbs view m s.1)
    (hb0 : b0 < 256) (hb1 : b1 < 256)
    (hroom : (s.view.ix i_RefDb_ind_symname (.glob view.g)).length + 4 < 2 ^ 29)
    (huniq : ∀ r ∈ s.view.ix i_RefDb_ind_symname (.glob view.g),
      s.view.sval (.row r) "name" ≠ [UInt8.ofNat b0, UInt8.ofNat b1])
    {ht : HeapTypes} {cm : CMem} {cargs : List CSem.Val}
    (hht : HostTyped linkedProg m.host)
    (hmr : MemRep cm m) (hmt : MemTyped linkedProg ht m) (has : AllSizesOk linkedProg ht)
    (hrargs : Forall₂ ValRep cargs
      (instV :: ([.int b0, .int b1] : List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg))))
    (htyargs : Forall₂ (fun v vt => CRep.ValHasTy linkedProg ht v vt.toTy ∧
        (vt = .span → CSubset.SpanIn (m.toStore []) v))
      (instV :: ([.int b0, .int b1] : List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))
      (compiledSymbolNameRoundtripFun.params.map Prod.snd)) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        SymbolNameRoundtripPost s.view b0 b1 v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp cm "vl_symbol_name_roundtrip" cargs (.ok cm' cr) ∧
            HtLe ht ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := RSig) v) ∨
         (∃ k, CCallFun cp cm "vl_symbol_name_roundtrip" cargs (.trap k) ∧ Soft k)) := by
  obtain ⟨v, s', hrun, hpost⟩ := symbol_name_roundtrip_spec s b0 b1 hb0 hb1 hroom huniq
  have hargs : ∀ x ∈ ([.int b0, .int b1] : List (VLang.Val (Fin view.np))), VOk (G := RSig) x := by
    have hb0_64 : b0 < 2 ^ 64 := by omega
    have hb1_64 : b1 < 2 ^ 64 := by omega
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hb0_64⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hb1_64⟩
  have hbp : VLang.bindParams symbolNameRoundtripFn.params [.int b0, .int b1] =
      .ok [("b0", .int b0), ("b1", .int b1)] := rfl
  obtain ⟨cp, hpc, hres⟩ :=
    compile_correct_c17_normPrint view storeCfg storeProofs linkedProg_ext instV "vl_"
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "symbol_name_roundtrip") (fd := symbolNameRoundtripFn) (by rfl)
      hargs hbp hA (c := 0) (d := 0) (Or.inr (by decide)) hrun linkedProg_lk_symbolNameRoundtrip
      hht hmr hmt has hrargs htyargs
  exact ⟨cp, hpc, v, s', hpost, hres⟩

/-- **From-start ISO C17 theorem for `vl_symbol_name_roundtrip` on `refdata.ssim`**:
executes directly from the zero-initialised C17 start memory `cStartMem cp al CHost.none []`
with **zero memory hypotheses** (no `GAbs`, `MemRep`, `MemTyped`, `AllSizesOk`, `HostTyped`,
or `htyargs` hypotheses). -/
theorem symbol_name_roundtrip_c17_start
    (al : CSubset.Alloc) (b0 b1 : Nat)
    (hb0 : b0 < 256) (hb1 : b1 < 256)
    {cargs : List CSem.Val}
    (hrargs : Forall₂ ValRep cargs
      ((.ptr ⟨.glob view.g, []⟩) ::
        ([.int b0, .int b1] : List (VLang.Val (Fin view.np))).map (encV (amccEnc view storeCfg)))) :
    ∃ cp, parseC linkedProg.hosts
        (Parse.headerBody (Codegen.header linkedProg))
        (Parse.implBody linkedProg.structs (Codegen.impl linkedProg)) = some cp ∧
      cStartMem? cp al CHost.none [] = some (cStartMem cp al CHost.none []) ∧
      ∃ (v : VLang.Val (Fin view.np)) (s' : WfState view),
        SymbolNameRoundtripPost (storeStart al).view b0 b1 v s'.view ∧
        ((∃ m' cm' cr ht',
            CCallFun cp (cStartMem cp al CHost.none []) "vl_symbol_name_roundtrip" cargs (.ok cm' cr) ∧
            HtLe startHeapTypes ht' ∧ MemRep cm' m' ∧
            OptValRep cr (some (encV (amccEnc view storeCfg) v)) ∧
            MemTyped linkedProg ht' m' ∧ AllSizesOk linkedProg ht' ∧
            GAbs view m' s'.1 ∧ VOk (G := RSig) v) ∨
         (∃ k, CCallFun cp (cStartMem cp al CHost.none []) "vl_symbol_name_roundtrip" cargs (.trap k) ∧
            Soft k)) := by
  have hroom : ((storeStart al).view.ix i_RefDb_ind_symname (.glob view.g)).length + 4 < 2 ^ 29 := by
    have hE := (storeStart_empty al).2.2.2.1 i_RefDb_ind_symname (.glob view.g)
    rw [hE.1]; decide
  have huniq : ∀ r ∈ (storeStart al).view.ix i_RefDb_ind_symname (.glob view.g),
      (storeStart al).view.sval (.row r) "name" ≠ [UInt8.ofNat b0, UInt8.ofNat b1] := by
    have hE := (storeStart_empty al).2.2.2.1 i_RefDb_ind_symname (.glob view.g)
    rw [hE.1]; intro _ h; cases h
  obtain ⟨v, s', hrun, hpost⟩ :=
    symbol_name_roundtrip_spec (storeStart al) b0 b1 hb0 hb1 hroom huniq
  have hargs : ∀ x ∈ ([.int b0, .int b1] : List (VLang.Val (Fin view.np))), VOk (G := RSig) x := by
    have hb0_64 : b0 < 2 ^ 64 := by omega
    have hb1_64 : b1 < 2 ^ 64 := by omega
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hb0_64⟩
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hb1_64⟩
  have hnoH : ∀ x ∈ ([.int b0, .int b1] : List (VLang.Val (Fin view.np))),
      ∀ t b, x ≠ .h t (some b) := by
    intro x hx t b hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> cases hEq
  have hbp : VLang.bindParams symbolNameRoundtripFn.params [.int b0, .int b1] =
      .ok [("b0", .int b0), ("b1", .int b1)] := rfl
  have hinst : CRep.ValHasTy linkedProg startHeapTypes
      (.ptr ⟨.glob view.g, []⟩) (.ptr storeCfg.instTy) :=
    rootPtr_valHasTy_start view storeCfg rfl
  obtain ⟨cp, hpc, hcst, hres⟩ :=
    compile_correct_c17_normPrint_start view storeCfg storeProofs linkedProg_ext
      rfl rfl storeBase_wf view_startOk (.ptr ⟨.glob view.g, []⟩) "vl_" al
      linkedProg_wf linkedProg_c17Ok linkedProg_printable_normPrint linkedProg_progLinked
      (fname := "symbol_name_roundtrip") (fd := symbolNameRoundtripFn) (by rfl)
      hargs hnoH hbp (c := 0) (Or.inr (by decide)) hrun linkedProg_lk_symbolNameRoundtrip
      hinst hrargs
  exact ⟨cp, hpc, hcst, v, s', hpost, hres⟩

end VLang.RefdataStoreClient
