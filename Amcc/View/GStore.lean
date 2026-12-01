import Amcc.View.GStoreRsv
import Amcc.View.GStoreStr

/-!
# Generic Store — Unified Multi-Operation Store (`Amcc.View.GStore`)

Combines all 26 operations (`GStoreBase`, `GStoreAry`, `GStoreIx`, `GStoreRsv`) into
one schema-generic verified store parameterized by `(V : VSch p)` and pure
configuration data `(cfg : StoreCfg V)`:

* `GTy np`, `GVal np`, `GVal.ty`, `GVal.ok`, `GVal.toAbi`: VLang-independent
  value/type ABI mirroring `VLang.Ty (Fin np)` / `VLang.Val (Fin np)`.
* `StoreCfg V`: pure, `Repr`-friendly configuration of exposed pools, fields,
  `Tary` arrays/element fields, and registered `VIx`/`Rbtree`/hash indexes.
* `GOp V cfg`: finite inductive of all 25 operations (derives `DecidableEq`, `Repr`).
* `GStore.pre`, `GStore.spec`, `GStore.run`, `GStore.fp`:
  - `run` operates on `WfState V := { st : GState V // GWf V st }`, preserving
    `GWf` by construction;
  - `GStore.law` is **unconditional** on `WfState V` (including freshness of
    `poolAllocMaybe`/`poolReserve` and uniqueness of `ixNext`/`rbPrev`);
  - `GStore.frame` proves `SameOutside V (fp ...) s.1 (run s op vs).1.1`;
  - `WfState.dbInv` exports `∀ s : WfState V, DbInv V s.view`.
* `allShims V cfg` and `storeProg V cfg := withShims p (allShims V cfg)`:
  - `allShims_c17Ok` and `c17Ok_storeProg`: universal `C17Ok` preservation;
  - `StoreProofs V cfg`: per-schema proof bundle (only for ops enabled in `cfg`),
    with builders for all 6 `VIx` index kinds (`Llist`, `Rbtree`, `Ohash`,
    `Thash`, `ThashNu`, `Bheap`);
  - `op_shim_callAt`: single unified trap-free `callAt` soundness theorem at
    uniform depth `d + storeK V`, lifted along any `ExtOf (storeProg V cfg) q`,
    ready to plug directly into `VLang.Compile.Iface.opSpec` (`Or.inl`).
-/

set_option maxHeartbeats 1600000

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc Amcc.Containers
open Amcc.Gen.Tpool (rowP encR)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Value/type ABI mirroring `VLang.Val (Fin np)` -/

/-- Store value types (isomorphic to `VLang.Ty (Fin np)`). -/
inductive GTy (np : Nat) where
  | int
  | bool
  | h (t : Fin np)
  deriving DecidableEq, Repr

/-- Store runtime values (isomorphic to `VLang.Val (Fin np)`). -/
inductive GVal (np : Nat) where
  | int  (x : Int)
  | bool (b : Bool)
  | h    (t : Fin np) (x : Option Nat)
  deriving DecidableEq, Repr

def GVal.ty {np : Nat} : GVal np → GTy np
  | .int _  => .int
  | .bool _ => .bool
  | .h t _  => .h t

def GTy.default {np : Nat} : GTy np → GVal np
  | .int  => .int 0
  | .bool => .bool false
  | .h t  => .h t none

/-- Range well-formedness on values (matches `VLang.Compile.VOk`). -/
def GVal.ok {np : Nat} : GVal np → Prop
  | .int x  => 0 ≤ x ∧ x < 2 ^ 64
  | .bool _ => True
  | .h _ _  => True

/-- CSubset ABI encoding of a `GVal` (matches `VLang.Compile.encV`). -/
def GVal.toAbi {np : Nat} : GVal np → Value
  | .int x   => .u64 (UInt64.ofNat x.toNat)
  | .bool b  => .bool b
  | .h _ mb  => encR mb

/-- Check that a list of runtime values matches a list of declared `GTy`s. -/
def gTypesMatch {np : Nat} : List (GTy np) → List (GVal np) → Bool
  | [], [] => true
  | t :: ts, v :: vs => decide (v.ty = t) && gTypesMatch ts vs
  | _, _ => false

/-- Match an optional returned `GVal` against an optional declared `GTy` (matches `VLang.Compile.ResOk`). -/
def gResOk {np : Nat} : Option (GTy np) → Option (GVal np) → Prop
  | none, none => True
  | some t, some v => v.ty = t ∧ v.ok
  | _, _ => False

/-- Convert `FieldTy np` to `GTy np`. -/
def FieldTy.toGTy {np : Nat} : FieldTy np → GTy np
  | .scalar .bool => .bool
  | .scalar _     => .int
  | .upptr t      => .h t

/-- Convert `FVal` (for field type `ft`) to `GVal np`. -/
def FVal.toGVal {np : Nat} : FieldTy np → FVal → GVal np
  | .scalar .bool, .bool b => .bool b
  | .scalar .u8,   .nat n  => .int (Int.ofNat n)
  | .scalar .u32,  .nat n  => .int (Int.ofNat n)
  | .scalar .u64,  .nat n  => .int (Int.ofNat n)
  | .upptr t,      .ptr mb => .h t mb
  | ft,            _       => ft.toGTy.default

/-- Decode a `GVal np` into `FVal` for field type `ft` (rejects negative ints and sort mismatches). -/
def GVal.toFVal {np : Nat} : FieldTy np → GVal np → Option FVal
  | .scalar .bool, .bool b        => some (.bool b)
  | .scalar .u8,   .int (.ofNat n) => some (.nat n)
  | .scalar .u32,  .int (.ofNat n) => some (.nat n)
  | .scalar .u64,  .int (.ofNat n) => some (.nat n)
  | .upptr t,      .h t' mb       => if t' == t then some (.ptr mb) else none
  | _,             _              => none

theorem gVal_toFVal_toAbi {np : Nat} {ft : FieldTy np} {gv : GVal np} {fv : FVal}
    (h : gv.toFVal ft = some fv) : gv.toAbi = fv.toAbi := by
  cases ft with
  | scalar st =>
    cases st <;> cases gv with
    | int x => cases x <;> simp [GVal.toFVal] at h <;> subst h <;> rfl
    | bool b => simp [GVal.toFVal] at h; try (subst h; rfl)
    | h _ _ => simp [GVal.toFVal] at h
  | upptr t =>
    cases gv with
    | h t' mb =>
      simp only [GVal.toFVal] at h
      split at h
      · cases h; rfl
      · cases h
    | int _ | bool _ => simp [GVal.toFVal] at h

theorem decFieldVal_toGVal {np : Nat} {ft : FieldTy np} {v : Value} {fv : FVal}
    (h : decFieldVal ft v = some fv) :
    (fv.toGVal ft).toAbi = fv.toAbi ∧ (fv.toGVal ft).ty = ft.toGTy ∧ (fv.toGVal ft).ok := by
  cases ft with
  | scalar st =>
    cases st <;> cases v <;> simp [decFieldVal] at h <;> subst h
    · rename_i x
      have hx : x.toNat < 2 ^ 8 := x.toNat_lt
      exact ⟨rfl, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.lt_trans hx (by decide))⟩
    · rename_i x
      have hx : x.toNat < 2 ^ 32 := x.toNat_lt
      exact ⟨rfl, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.lt_trans hx (by decide))⟩
    · rename_i x
      have hx : x.toNat < 2 ^ 64 := x.toNat_lt
      exact ⟨rfl, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr (by omega)⟩
    · exact ⟨rfl, rfl, trivial⟩
  | upptr t =>
    cases v with
    | null => simp [decFieldVal] at h; subst h; exact ⟨rfl, rfl, trivial⟩
    | ptr P =>
      cases P with
      | mk rt ss =>
        cases rt <;> cases ss <;> simp [decFieldVal] at h
        subst h; exact ⟨rfl, rfl, trivial⟩
    | u8 _ | u32 _ | u64 _ | bool _ | strct _ | arr _ | span _ _ _ => simp [decFieldVal] at h

/-- Runtime argument types for an owner `w : Own np`. -/
def ownArgTys {np : Nat} : Own np → List (GTy np)
  | .root | .rootSub _ _  => []
  | .rootInl _ _          => [.int]
  | .rows t | .sub t _ _  => [.h t]
  | .inl t _ _            => [.h t, .int]

/-- Parse an `OwnArg` prefix from runtime `GVal` arguments (rejects negative inline indices and sort mismatches). -/
def parseOwnArg {np : Nat} : Own np → List (GVal np) → Option (OwnArg × List (GVal np))
  | .root, vs | .rootSub _ _, vs => some (.root, vs)
  | .rootInl _ _, .int (.ofNat j) :: rest => some (.rootInl j, rest)
  | .rows t, .h t' mb :: rest | .sub t _ _, .h t' mb :: rest =>
    if t' == t then some (.row mb, rest) else none
  | .inl t _ _, .h t' mb :: .int (.ofNat j) :: rest =>
    if t' == t then some (.inl mb j, rest) else none
  | _, _ => none

theorem parseOwnArg_toAbi {p : Program} (V : VSch p) {w : Own V.np}
    {vs rest : List (GVal V.np)} {oa : OwnArg}
    (h : parseOwnArg w vs = some (oa, rest)) :
    vs.map GVal.toAbi = ownArgVals V w oa ++ rest.map GVal.toAbi := by
  cases w with
  | root | rootSub _ _ =>
    simp only [parseOwnArg, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | rootInl _ _ =>
    cases vs with
    | nil => simp [parseOwnArg] at h
    | cons v tl =>
      cases v with
      | int x =>
        cases x with
        | ofNat j =>
          simp only [parseOwnArg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        | negSucc _ => simp [parseOwnArg] at h
      | bool _ | h _ _ => simp [parseOwnArg] at h
  | rows t | sub t _ _ =>
    cases vs with
    | nil => simp [parseOwnArg] at h
    | cons v tl =>
      cases v with
      | int _ | bool _ => simp [parseOwnArg] at h
      | h t' mb =>
        simp only [parseOwnArg] at h
        split at h
        · cases h; rfl
        · cases h
  | inl t f n =>
    cases vs with
    | nil => simp [parseOwnArg] at h
    | cons v1 tl1 =>
      cases v1 with
      | int _ | bool _ => simp [parseOwnArg] at h
      | h t' mb =>
        cases tl1 with
        | nil => simp [parseOwnArg] at h
        | cons v2 tl2 =>
          cases v2 with
          | int x =>
            cases x with
            | ofNat j =>
              simp only [parseOwnArg] at h
              split at h
              · cases h; rfl
              · cases h
            | negSucc _ => simp [parseOwnArg] at h
          | bool _ | h _ _ => simp [parseOwnArg] at h

/-- Parse a non-negative integer from a single `GVal`. -/
def parseNatVal {np : Nat} : GVal np → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

/-- Parse a handle of sort `t` from a single `GVal`. -/
def parseHandleVal {np : Nat} (t : Fin np) : GVal np → Option (Option Nat)
  | .h t' mb => if t' == t then some mb else none
  | _ => none

theorem parseHandleVal_toAbi {np : Nat} {t : Fin np} {v : GVal np} {mb : Option Nat}
    (h : parseHandleVal t v = some mb) : v.toAbi = encR mb := by
  cases v with
  | h t' mb' =>
    simp only [parseHandleVal] at h
    split at h <;> cases h; rfl
  | int _ | bool _ => simp [parseHandleVal] at h

theorem parseNatVal_toAbi {np : Nat} {v : GVal np} {n : Nat}
    (h : parseNatVal v = some n) : v.toAbi = .u64 (UInt64.ofNat n) := by
  cases v with
  | int x => cases x <;> simp [parseNatVal] at h; subst h; rfl
  | bool _ | h _ _ => simp [parseNatVal] at h

/-! ## 2. Configuration (`StoreCfg`), operations (`GOp`), and shim program (`storeProg`) -/

/-- Pure capacity-source metadata for `ixCap`. -/
inductive IxCapCfg where
  | const     (c : Nat)
  | field     (f : Ident)
  | halfField (f : Ident)
  deriving DecidableEq, Repr

/-- Pure metadata for one registered index `k : Fin V.ni` in `StoreCfg`. -/
structure IxMeta where
  insOp      : Ident := "Insert"
  insHasRet  : Bool  := false
  cntField   : Ident
  capSrc     : Option IxCapCfg := none
  rsvKind    : Option IxRsvKind := none
  hasFirst   : Bool  := false
  hasNext    : Bool  := false
  rbKeyTy    : Option ScalarTy := none
  hashKeyTy  : Option ScalarTy := none
  hashStrKey : Option Ident := none
  deriving DecidableEq, Repr

/-- Convenience `IxMeta` for a standard `Rbtree` index with context `t : RbtreeC.Tr`. -/
def IxMeta.rbtree (t : RbtreeC.Tr) : IxMeta where
  insOp     := "Insert"
  insHasRet := false
  cntField  := t.cnt
  capSrc    := some (.const (2 ^ 29))
  rsvKind   := none
  hasFirst  := true
  hasNext   := true
  rbKeyTy   := some t.kt
  hashKeyTy := none

/-- Convenience `IxMeta` for a standard `Llist` index with context `c : FieldCtx`. -/
def IxMeta.llist (c : FieldCtx) : IxMeta where
  insOp     := "Insert"
  insHasRet := false
  cntField  := c.pfN "n"
  capSrc    := some (.const (2 ^ 29))
  rsvKind   := none
  hasFirst  := true
  hasNext   := true
  rbKeyTy   := none
  hashKeyTy := none

/-- Convenience `IxMeta` for an open-addressed `Ohash` index with context `t : OhashC.Oh`. -/
def IxMeta.ohash (t : OhashC.Oh) : IxMeta where
  insOp     := "InsertMaybe"
  insHasRet := true
  cntField  := t.cnt
  capSrc    := some (.halfField t.sN)
  rsvKind   := some .ohash
  hasFirst  := false
  hasNext   := false
  rbKeyTy   := none
  hashKeyTy := some t.kt

/-- Convenience `IxMeta` for a unique chained `Thash` index with context `t : ThashC.Th`. -/
def IxMeta.thash (t : ThashC.Th) : IxMeta where
  insOp     := "InsertMaybe"
  insHasRet := true
  cntField  := t.cnt
  capSrc    := some (.field t.bN)
  rsvKind   := some .thash
  hasFirst  := false
  hasNext   := false
  rbKeyTy   := none
  hashKeyTy := some t.kt

/-- Convenience `IxMeta` for a non-unique chained `ThashNu` index with context `t : ThashC.Th`. -/
def IxMeta.thashNu (t : ThashC.Th) : IxMeta where
  insOp     := "InsertMaybe"
  insHasRet := true
  cntField  := t.cnt
  capSrc    := some (.field t.bN)
  rsvKind   := some .thash
  hasFirst  := false
  hasNext   := false
  rbKeyTy   := none
  hashKeyTy := none

/-- Convenience `IxMeta` for a unique string-keyed chained `Thash` index
with context `t : ThashC.G` and `rpascal` `Smallstr` key field `key`. -/
def IxMeta.thashStr (t : ThashC.G) (key : Ident) : IxMeta where
  insOp      := "InsertMaybe"
  insHasRet  := true
  cntField   := t.cnt
  capSrc     := some (.field t.bN)
  rsvKind    := some .thash
  hasFirst   := false
  hasNext    := false
  rbKeyTy    := none
  hashKeyTy  := none
  hashStrKey := some key

/-- Convenience `IxMeta` for a non-unique string-keyed chained `Thash` index
with context `t : ThashC.G`. -/
def IxMeta.thashStrNu (t : ThashC.G) : IxMeta where
  insOp      := "InsertMaybe"
  insHasRet  := true
  cntField   := t.cnt
  capSrc     := some (.field t.bN)
  rsvKind    := some .thash
  hasFirst   := false
  hasNext    := false
  rbKeyTy    := none
  hashKeyTy  := none
  hashStrKey := none

/-- Convenience `IxMeta` for a `Bheap` index with context `t : BheapC.Bh`. -/
def IxMeta.bheap (t : BheapC.Bh) : IxMeta where
  insOp     := "Insert"
  insHasRet := false
  cntField  := t.nN
  capSrc    := some (.field t.mX)
  rsvKind   := some .bheap
  hasFirst  := false
  hasNext   := false
  rbKeyTy   := none
  hashKeyTy := none

/-- Pure configuration of the generic store for a schema view `V : VSch p`.
Only enabled pools/arrays/indexes/fields generate shims and require proofs in `StoreProofs`. -/
structure StoreCfg {p : Program} (V : VSch p) where
  instTy      : Ty
  poolAllocOk : Fin V.np → Bool := fun _ => true
  poolDelOk   : Fin V.np → Bool := V.flatB
  poolRsvOk   : Fin V.np → Bool := fun _ => false
  fields      : List (FTgt V.np × Ident × FieldTy V.np) := []
  strFields   : List (Fin V.np × Ident × Nat) := []
  aryOk       : Fin V.tarys.length → Bool := fun _ => true
  aryFields   : List (Fin V.tarys.length × Ident × ScalarTy) := []
  ixMeta      : Fin V.ni → Option IxMeta := fun _ => none

/-- Stable accessor for `cfg.fields` (avoids `List.get`/`GetElem` normalization drift). -/
def StoreCfg.getField {p : Program} {V : VSch p} (cfg : StoreCfg V) (i : Fin cfg.fields.length) :
    FTgt V.np × Ident × FieldTy V.np :=
  cfg.fields.get i

/-- Stable accessor for `cfg.strFields` (avoids `List.get`/`GetElem` normalization drift). -/
def StoreCfg.getStrField {p : Program} {V : VSch p} (cfg : StoreCfg V) (i : Fin cfg.strFields.length) :
    Fin V.np × Ident × Nat :=
  cfg.strFields.get i

/-- Stable accessor for `cfg.aryFields` (avoids `List.get`/`GetElem` normalization drift). -/
def StoreCfg.getAryField {p : Program} {V : VSch p} (cfg : StoreCfg V) (i : Fin cfg.aryFields.length) :
    Fin V.tarys.length × Ident × ScalarTy :=
  cfg.aryFields.get i

/-- Unified operation type for the generic store (all 31 operations). -/
inductive GOp {p : Program} (V : VSch p) (cfg : StoreCfg V) where
  | poolAllocMaybe  (t : Fin V.np)
  | poolDelete      (t : Fin V.np)
  | poolReserve     (t : Fin V.np)
  | fieldGet        (i : Fin cfg.fields.length)
  | fieldSet        (i : Fin cfg.fields.length)
  | strClear        (i : Fin cfg.strFields.length)
  | strPush         (i : Fin cfg.strFields.length)
  | strLen          (i : Fin cfg.strFields.length)
  | strGetByte      (i : Fin cfg.strFields.length)
  | strEq           (i : Fin cfg.strFields.length)
  | aryReserveMaybe (ai : Fin V.tarys.length)
  | aryAllocRoom    (ai : Fin V.tarys.length)
  | aryN            (ai : Fin V.tarys.length)
  | aryGetField     (i : Fin cfg.aryFields.length)
  | arySetField     (i : Fin cfg.aryFields.length)
  | aryRemoveLast   (ai : Fin V.tarys.length)
  | aryRemoveAll    (ai : Fin V.tarys.length)
  | aryRelease      (ai : Fin V.tarys.length)
  | ixInsert        (k : Fin V.ni)
  | ixRemove        (k : Fin V.ni)
  | ixN             (k : Fin V.ni)
  | ixCap           (k : Fin V.ni)
  | ixFirst         (k : Fin V.ni)
  | ixNext          (k : Fin V.ni)
  | rbLast          (k : Fin V.ni)
  | rbPrev          (k : Fin V.ni)
  | rbFind          (k : Fin V.ni)
  | rbFirstGe       (k : Fin V.ni)
  | rbLastLt        (k : Fin V.ni)
  | hashFind        (k : Fin V.ni)
  | ixReserveMaybe  (k : Fin V.ni)
  | ixRelease       (k : Fin V.ni)
  deriving DecidableEq, Repr

section StoreDefs

variable {p : Program} (V : VSch p) (cfg : StoreCfg V)

/-- Declared argument types of every operation. -/
def GOp.args : GOp V cfg → List (GTy V.np)
  | .poolAllocMaybe t  => ownArgTys (V.poolOwn t)
  | .poolDelete t      => ownArgTys (V.poolOwn t) ++ [.h t]
  | .poolReserve t     => ownArgTys (V.poolOwn t) ++ [.int]
  | .fieldGet i =>
    ownArgTys (cfg.getField i).1
  | .fieldSet i =>
    let (tgt, _, ft) := cfg.getField i
    ownArgTys tgt ++ [ft.toGTy]
  | .strClear i         => [.h (cfg.getStrField i).1]
  | .strPush i          => [.h (cfg.getStrField i).1, .int]
  | .strLen i           => [.h (cfg.getStrField i).1]
  | .strGetByte i       => [.h (cfg.getStrField i).1, .int]
  | .strEq i            => [.h (cfg.getStrField i).1, .h (cfg.getStrField i).1]
  | .aryReserveMaybe ai => ownArgTys (taryOwn V ai) ++ [.int]
  | .aryAllocRoom ai    => ownArgTys (taryOwn V ai)
  | .aryN ai            => ownArgTys (taryOwn V ai)
  | .aryGetField i      => ownArgTys (taryOwn V (cfg.getAryField i).1) ++ [.int]
  | .arySetField i =>
    let (ai, _, st) := cfg.getAryField i
    ownArgTys (taryOwn V ai) ++ [.int, (FieldTy.scalar (np := V.np) st).toGTy]
  | .aryRemoveLast ai   => ownArgTys (taryOwn V ai)
  | .aryRemoveAll ai    => ownArgTys (taryOwn V ai)
  | .aryRelease ai      => ownArgTys (taryOwn V ai)
  | .ixInsert k         => ownArgTys (V.own k) ++ [.h (V.elem k)]
  | .ixRemove k         => ownArgTys (V.own k) ++ [.h (V.elem k)]
  | .ixN k              => ownArgTys (V.own k)
  | .ixCap k            => ownArgTys (V.own k)
  | .ixFirst k          => ownArgTys (V.own k)
  | .ixNext k           => [.h (V.elem k)]
  | .rbLast k           => ownArgTys (V.own k)
  | .rbPrev k           => [.h (V.elem k)]
  | .rbFind k           => ownArgTys (V.own k) ++ [.int]
  | .rbFirstGe k        => ownArgTys (V.own k) ++ [.int]
  | .rbLastLt k         => ownArgTys (V.own k) ++ [.int]
  | .hashFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.hashKeyTy, im.hashStrKey with
      | some _, _ => ownArgTys (V.own k) ++ [.int]
      | none, some _ => ownArgTys (V.own k) ++ [.h (V.elem k)]
      | none, none => ownArgTys (V.own k) ++ [.int]
    | none => ownArgTys (V.own k) ++ [.int]
  | .ixReserveMaybe k   => ownArgTys (V.own k) ++ [.int]
  | .ixRelease k        => ownArgTys (V.own k)

/-- Declared result type of every operation. -/
def GOp.res : GOp V cfg → Option (GTy V.np)
  | .poolAllocMaybe t  => some (.h t)
  | .poolDelete _      => none
  | .poolReserve _     => some .int
  | .fieldGet i        => some (cfg.getField i).2.2.toGTy
  | .fieldSet _        => none
  | .strClear _        => none
  | .strPush _         => none
  | .strLen _          => some .int
  | .strGetByte _      => some .int
  | .strEq _           => some .bool
  | .aryReserveMaybe _ => some .bool
  | .aryAllocRoom _    => some .int
  | .aryN _            => some .int
  | .aryGetField i     => some (FieldTy.scalar (np := V.np) (cfg.getAryField i).2.2).toGTy
  | .arySetField _     => none
  | .aryRemoveLast _   => none
  | .aryRemoveAll _    => none
  | .aryRelease _      => none
  | .ixInsert _        => none
  | .ixRemove _        => none
  | .ixN _             => some .int
  | .ixCap _           => some .int
  | .ixFirst k         => some (.h (V.elem k))
  | .ixNext k          => some (.h (V.elem k))
  | .rbLast k          => some (.h (V.elem k))
  | .rbPrev k          => some (.h (V.elem k))
  | .rbFind k          => some (.h (V.elem k))
  | .rbFirstGe k       => some (.h (V.elem k))
  | .rbLastLt k        => some (.h (V.elem k))
  | .hashFind k        => some (.h (V.elem k))
  | .ixReserveMaybe _  => some .bool
  | .ixRelease _       => none

/-- Shim C function name for every operation. -/
def GOp.shimName : GOp V cfg → Ident
  | .poolAllocMaybe t   => poolAllocMaybeShimName V t
  | .poolDelete t       => poolDeleteShimName V t
  | .poolReserve t      => poolReserveShimName V t
  | .fieldGet i         => let (tgt, f, _) := cfg.getField i; fieldGetShimName V tgt f
  | .fieldSet i         => let (tgt, f, _) := cfg.getField i; fieldSetShimName V tgt f
  | .strClear i         => let (t, f, _) := cfg.getStrField i; strClearShimName V t f
  | .strPush i          => let (t, f, _) := cfg.getStrField i; strPushShimName V t f
  | .strLen i           => let (t, f, _) := cfg.getStrField i; strLenShimName V t f
  | .strGetByte i       => let (t, f, _) := cfg.getStrField i; strGetByteShimName V t f
  | .strEq i            => let (t, f, _) := cfg.getStrField i; strEqShimName V t f
  | .aryReserveMaybe ai => aryReserveMaybeShimName V ai
  | .aryAllocRoom ai    => aryAllocRoomShimName V ai
  | .aryN ai            => aryNShimName V ai
  | .aryGetField i      => let (ai, f, _) := cfg.getAryField i; aryGetFieldShimName V ai f
  | .arySetField i      => let (ai, f, _) := cfg.getAryField i; arySetFieldShimName V ai f
  | .aryRemoveLast ai   => aryRemoveLastShimName V ai
  | .aryRemoveAll ai    => aryRemoveAllShimName V ai
  | .aryRelease ai      => aryReleaseShimName V ai
  | .ixInsert k         => ixInsertShimName V k
  | .ixRemove k         => ixRemoveShimName V k
  | .ixN k              => ixNShimName V k
  | .ixCap k            => ixCapShimName V k
  | .ixFirst k          => ixFirstShimName V k
  | .ixNext k           => ixNextShimName V k
  | .rbLast k           => rbLastShimName V k
  | .rbPrev k           => rbPrevShimName V k
  | .rbFind k           => rbFindShimName V k
  | .rbFirstGe k        => rbFirstGeShimName V k
  | .rbLastLt k         => rbLastLtShimName V k
  | .hashFind k         => hashFindShimName V k
  | .ixReserveMaybe k   => ixReserveMaybeShimName V k
  | .ixRelease k        => ixReleaseShimName V k

/-- Pure cap-shim generator from `IxCapCfg` metadata (no `Prop` proof needed). -/
def ixCapShimOfMeta (k : Fin V.ni) (src : IxCapCfg) : FunDef :=
  let w := V.own k
  { name   := ixCapShimName V k
    params := ("_inst", .ptr cfg.instTy) :: ownParams V w
    ret    := some (.scalar .u64)
    locals := ownLocals V w
    body   := match src with
      | .const c     => .ret (some (.lit (.u64 (UInt64.ofNat c))))
      | .field f     => .ret (some (.cast .u64 (.rd (ownFieldLVal V w f))))
      | .halfField f => .ret (some (.cast .u64 (.bin .shr (.rd (ownFieldLVal V w f)) (.lit (.u32 1))))) }

theorem ixCapShimOfMeta_c17Ok (k : Fin V.ni) (src : IxCapCfg) :
    shimC17Ok (ixCapShimOfMeta V cfg k src) = true := by
  cases src with
  | const c =>
    simp only [shimC17Ok, ixCapShimOfMeta, funHasSpan, List.any_cons, ownParams_noSpan,
      ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk]
    rfl
  | field f =>
    simp only [shimC17Ok, ixCapShimOfMeta, funHasSpan, List.any_cons, ownParams_noSpan,
      ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, exprIdxOk, ownFieldLVal_idxOk]
    rfl
  | halfField f =>
    simp only [shimC17Ok, ixCapShimOfMeta, funHasSpan, List.any_cons, ownParams_noSpan,
      ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, exprIdxOk, ownFieldLVal_idxOk]
    rfl

theorem ixCapShimOfMeta_eq_const (k : Fin V.ni) (c : Nat) (h : (V.ix k).roomC = some c) :
    ixCapShimOfMeta V cfg k (.const c) = ixCapShim V cfg.instTy k (.const c h) := rfl

theorem ixCapShimOfMeta_eq_field (k : Fin V.ni) (f : Ident)
    (h : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
      rdP m o f = some (.u32 (UInt32.ofNat ((V.ix k).room m o)))) :
    ixCapShimOfMeta V cfg k (.field f) = ixCapShim V cfg.instTy k (.field f h) := rfl

theorem ixCapShimOfMeta_eq_halfField (k : Fin V.ni) (f : Ident)
    (h : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
      ∃ S : UInt32, rdP m o f = some (.u32 S) ∧ (V.ix k).room m o = S.toNat / 2) :
    ixCapShimOfMeta V cfg k (.halfField f) = ixCapShim V cfg.instTy k (.halfField f h) := rfl

/-- Optional shim `FunDef` for an operation (`none` when the op is disabled in `cfg`). -/
def GOp.shim? : GOp V cfg → Option FunDef
  | .poolAllocMaybe t =>
    if cfg.poolAllocOk t then some (poolAllocMaybeShim V cfg.instTy t) else none
  | .poolDelete t =>
    if cfg.poolDelOk t then some (poolDeleteShim V cfg.instTy t) else none
  | .poolReserve t =>
    if cfg.poolRsvOk t then some (poolReserveShim V cfg.instTy t) else none
  | .fieldGet i =>
    let (tgt, f, ft) := cfg.getField i
    some (fieldGetShim V cfg.instTy tgt f ft)
  | .fieldSet i =>
    let (tgt, f, ft) := cfg.getField i
    some (fieldSetShim V cfg.instTy tgt f ft)
  | .strClear i =>
    let (t, f, _) := cfg.getStrField i
    some (strClearShim V cfg.instTy t f)
  | .strPush i =>
    let (t, f, _) := cfg.getStrField i
    some (strPushShim V cfg.instTy t f)
  | .strLen i =>
    let (t, f, _) := cfg.getStrField i
    some (strLenShim V cfg.instTy t f)
  | .strGetByte i =>
    let (t, f, _) := cfg.getStrField i
    some (strGetByteShim V cfg.instTy t f)
  | .strEq i =>
    let (t, f, _) := cfg.getStrField i
    some (strEqShim V cfg.instTy t f)
  | .aryReserveMaybe ai =>
    if cfg.aryOk ai then some (aryReserveMaybeShim V cfg.instTy ai) else none
  | .aryAllocRoom ai =>
    if cfg.aryOk ai then some (aryAllocRoomShim V cfg.instTy ai) else none
  | .aryN ai =>
    if cfg.aryOk ai then some (aryNShim V cfg.instTy ai) else none
  | .aryGetField i =>
    let (ai, f, st) := cfg.getAryField i
    if cfg.aryOk ai then some (aryGetFieldShim V cfg.instTy ai f st) else none
  | .arySetField i =>
    let (ai, f, st) := cfg.getAryField i
    if cfg.aryOk ai then some (arySetFieldShim V cfg.instTy ai f st) else none
  | .aryRemoveLast ai =>
    if cfg.aryOk ai then some (aryRemoveLastShim V cfg.instTy ai) else none
  | .aryRemoveAll ai =>
    if cfg.aryOk ai then some (aryRemoveAllShim V cfg.instTy ai) else none
  | .aryRelease ai =>
    if cfg.aryOk ai then some (aryReleaseShim V cfg.instTy ai) else none
  | .ixInsert k =>
    match cfg.ixMeta k with
    | some im => some (ixInsertShim V cfg.instTy k im.insOp im.insHasRet)
    | none    => none
  | .ixRemove k =>
    match cfg.ixMeta k with
    | some _ => some (ixRemoveShim V cfg.instTy k)
    | none   => none
  | .ixN k =>
    match cfg.ixMeta k with
    | some im => some (ixNShim V cfg.instTy k im.cntField)
    | none    => none
  | .ixCap k =>
    match cfg.ixMeta k with
    | some im => im.capSrc.map (ixCapShimOfMeta V cfg k)
    | none    => none
  | .ixFirst k =>
    match cfg.ixMeta k with
    | some im => if im.hasFirst then some (ixFirstShim V cfg.instTy k) else none
    | none    => none
  | .ixNext k =>
    match cfg.ixMeta k with
    | some im => if im.hasNext then some (ixNextShim V cfg.instTy k) else none
    | none    => none
  | .rbLast k =>
    match cfg.ixMeta k with
    | some im => if im.rbKeyTy.isSome then some (rbLastShim V cfg.instTy k) else none
    | none    => none
  | .rbPrev k =>
    match cfg.ixMeta k with
    | some im => if im.rbKeyTy.isSome then some (rbPrevShim V cfg.instTy k) else none
    | none    => none
  | .rbFind k =>
    match cfg.ixMeta k with
    | some im => im.rbKeyTy.map (rbFindShim V cfg.instTy k)
    | none    => none
  | .rbFirstGe k =>
    match cfg.ixMeta k with
    | some im => im.rbKeyTy.map (rbFirstGeShim V cfg.instTy k)
    | none    => none
  | .rbLastLt k =>
    match cfg.ixMeta k with
    | some im => im.rbKeyTy.map (rbLastLtShim V cfg.instTy k)
    | none    => none
  | .hashFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.hashKeyTy, im.hashStrKey with
      | some kt, _   => some (hashFindShim V cfg.instTy k kt)
      | none, some kf => some (hashFindStrShim V cfg.instTy k kf)
      | none, none   => none
    | none    => none
  | .ixReserveMaybe k =>
    match cfg.ixMeta k with
    | some im => im.rsvKind.map (fun _ => ixReserveMaybeShim V cfg.instTy k)
    | none    => none
  | .ixRelease k =>
    match cfg.ixMeta k with
    | some im => im.rsvKind.map (fun _ => ixReleaseShim V cfg.instTy k)
    | none    => none

/-- Finite enumeration of all operations in `GOp V cfg`. -/
def allOps : List (GOp V cfg) :=
  (List.finRange V.np).map .poolAllocMaybe ++
  (List.finRange V.np).map .poolDelete ++
  (List.finRange V.np).map .poolReserve ++
  (List.finRange cfg.fields.length).map .fieldGet ++
  (List.finRange cfg.fields.length).map .fieldSet ++
  (List.finRange cfg.strFields.length).map .strClear ++
  (List.finRange cfg.strFields.length).map .strPush ++
  (List.finRange cfg.strFields.length).map .strLen ++
  (List.finRange cfg.strFields.length).map .strGetByte ++
  (List.finRange cfg.strFields.length).map .strEq ++
  (List.finRange V.tarys.length).map .aryReserveMaybe ++
  (List.finRange V.tarys.length).map .aryAllocRoom ++
  (List.finRange V.tarys.length).map .aryN ++
  (List.finRange cfg.aryFields.length).map .aryGetField ++
  (List.finRange cfg.aryFields.length).map .arySetField ++
  (List.finRange V.tarys.length).map .aryRemoveLast ++
  (List.finRange V.tarys.length).map .aryRemoveAll ++
  (List.finRange V.tarys.length).map .aryRelease ++
  (List.finRange V.ni).map .ixInsert ++
  (List.finRange V.ni).map .ixRemove ++
  (List.finRange V.ni).map .ixN ++
  (List.finRange V.ni).map .ixCap ++
  (List.finRange V.ni).map .ixFirst ++
  (List.finRange V.ni).map .ixNext ++
  (List.finRange V.ni).map .rbLast ++
  (List.finRange V.ni).map .rbPrev ++
  (List.finRange V.ni).map .rbFind ++
  (List.finRange V.ni).map .rbFirstGe ++
  (List.finRange V.ni).map .rbLastLt ++
  (List.finRange V.ni).map .hashFind ++
  (List.finRange V.ni).map .ixReserveMaybe ++
  (List.finRange V.ni).map .ixRelease

theorem mem_allOps (op : GOp V cfg) : op ∈ allOps V cfg := by
  cases op <;> simp [allOps]

/-- All enabled calling-convention shims generated for `(V, cfg)`. -/
def allShims : List FunDef :=
  (allOps V cfg).filterMap (GOp.shim? V cfg)

/-- The AMCC program extended with all enabled generic-store shims. -/
def storeProg : Program :=
  withShims p (allShims V cfg)

theorem shim?_name {op : GOp V cfg} {fd : FunDef} (h : op.shim? V cfg = some fd) :
    fd.name = op.shimName V cfg := by
  cases op with
  | poolAllocMaybe t =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | poolDelete t =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | poolReserve t =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | fieldGet i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | fieldSet i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | strClear i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | strPush i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | strLen i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | strGetByte i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | strEq i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases h; rfl
  | aryReserveMaybe ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryAllocRoom ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryN ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryGetField i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | arySetField i =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryRemoveLast ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryRemoveAll ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | aryRelease ai =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    split at h <;> cases h; rfl
  | ixInsert k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp [hm] at h; subst h; rfl
  | ixRemove k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp [hm] at h; subst h; rfl
  | ixN k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp [hm] at h; subst h; rfl
  | ixCap k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hs : im.capSrc with
      | none => simp [hs] at h
      | some src => simp only [hs, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | ixFirst k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp only [hm] at h; split at h <;> cases h; rfl
  | ixNext k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp only [hm] at h; split at h <;> cases h; rfl
  | rbLast k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp only [hm] at h; split at h <;> cases h; rfl
  | rbPrev k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im => simp only [hm] at h; split at h <;> cases h; rfl
  | rbFind k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hk : im.rbKeyTy with
      | none => simp [hk] at h
      | some kt => simp only [hk, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | rbFirstGe k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hk : im.rbKeyTy with
      | none => simp [hk] at h
      | some kt => simp only [hk, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | rbLastLt k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hk : im.rbKeyTy with
      | none => simp [hk] at h
      | some kt => simp only [hk, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | hashFind k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hk : im.hashKeyTy with
      | some kt => simp only [hk, Option.some.injEq] at h; subst h; rfl
      | none =>
        simp only [hk] at h
        cases hs : im.hashStrKey with
        | none => simp [hs] at h
        | some kf => simp only [hs, Option.some.injEq] at h; subst h; rfl
  | ixReserveMaybe k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hr : im.rsvKind with
      | none => simp [hr] at h
      | some rk => simp only [hr, Option.map_some, Option.some.injEq] at h; subst h; rfl
  | ixRelease k =>
    simp only [GOp.shim?, GOp.shimName] at h ⊢
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at h
    | some im =>
      simp only [hm] at h
      cases hr : im.rsvKind with
      | none => simp [hr] at h
      | some rk => simp only [hr, Option.map_some, Option.some.injEq] at h; subst h; rfl

/-- Every generated shim in `allShims V cfg` is `shimC17Ok`. -/
theorem allShims_c17Ok : ∀ fd ∈ allShims V cfg, shimC17Ok fd = true := by
  intro fd hmem
  simp only [allShims, List.mem_filterMap] at hmem
  obtain ⟨op, _, hsh⟩ := hmem
  cases op with
  | poolAllocMaybe t =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact poolAllocMaybeShim_c17Ok V cfg.instTy t
  | poolDelete t =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact poolDeleteShim_c17Ok V cfg.instTy t
  | poolReserve t =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact poolReserveShim_c17Ok V cfg.instTy t
  | fieldGet i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact fieldGetShim_c17Ok V cfg.instTy _ _ _
  | fieldSet i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact fieldSetShim_c17Ok V cfg.instTy _ _ _
  | strClear i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact strClearShim_c17Ok V cfg.instTy _ _
  | strPush i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact strPushShim_c17Ok V cfg.instTy _ _
  | strLen i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact strLenShim_c17Ok V cfg.instTy _ _
  | strGetByte i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact strGetByteShim_c17Ok V cfg.instTy _ _
  | strEq i =>
    simp only [GOp.shim?] at hsh; cases hsh
    exact strEqShim_c17Ok V cfg.instTy _ _
  | aryReserveMaybe ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryReserveMaybeShim_c17Ok V cfg.instTy ai
  | aryAllocRoom ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryAllocRoomShim_c17Ok V cfg.instTy ai
  | aryN ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryNShim_c17Ok V cfg.instTy ai
  | aryGetField i =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryGetFieldShim_c17Ok V cfg.instTy _ _ _
  | arySetField i =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact arySetFieldShim_c17Ok V cfg.instTy _ _ _
  | aryRemoveLast ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryRemoveLastShim_c17Ok V cfg.instTy ai
  | aryRemoveAll ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryRemoveAllShim_c17Ok V cfg.instTy ai
  | aryRelease ai =>
    simp only [GOp.shim?] at hsh; split at hsh <;> cases hsh
    exact aryReleaseShim_c17Ok V cfg.instTy ai
  | ixInsert k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp [hm] at hsh; subst hsh; exact ixInsertShim_c17Ok V cfg.instTy k _ _
  | ixRemove k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp [hm] at hsh; subst hsh; exact ixRemoveShim_c17Ok V cfg.instTy k
  | ixN k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp [hm] at hsh; subst hsh; exact ixNShim_c17Ok V cfg.instTy k _
  | ixCap k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hs : im.capSrc with
      | none => simp [hs] at hsh
      | some src =>
        simp only [hs, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact ixCapShimOfMeta_c17Ok V cfg k src
  | ixFirst k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp only [hm] at hsh; split at hsh <;> cases hsh; exact ixFirstShim_c17Ok V cfg.instTy k
  | ixNext k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp only [hm] at hsh; split at hsh <;> cases hsh; exact ixNextShim_c17Ok V cfg.instTy k
  | rbLast k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp only [hm] at hsh; split at hsh <;> cases hsh; exact rbLastShim_c17Ok V cfg.instTy k
  | rbPrev k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im => simp only [hm] at hsh; split at hsh <;> cases hsh; exact rbPrevShim_c17Ok V cfg.instTy k
  | rbFind k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hk : im.rbKeyTy with
      | none => simp [hk] at hsh
      | some kt =>
        simp only [hk, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact rbFindShim_c17Ok V cfg.instTy k kt
  | rbFirstGe k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hk : im.rbKeyTy with
      | none => simp [hk] at hsh
      | some kt =>
        simp only [hk, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact rbFirstGeShim_c17Ok V cfg.instTy k kt
  | rbLastLt k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hk : im.rbKeyTy with
      | none => simp [hk] at hsh
      | some kt =>
        simp only [hk, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact rbLastLtShim_c17Ok V cfg.instTy k kt
  | hashFind k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hk : im.hashKeyTy with
      | some kt =>
        simp only [hk, Option.some.injEq] at hsh; subst hsh
        exact hashFindShim_c17Ok V cfg.instTy k kt
      | none =>
        simp only [hk] at hsh
        cases hs : im.hashStrKey with
        | none => simp [hs] at hsh
        | some kf =>
          simp only [hs, Option.some.injEq] at hsh; subst hsh
          exact hashFindStrShim_c17Ok V cfg.instTy k kf
  | ixReserveMaybe k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hr : im.rsvKind with
      | none => simp [hr] at hsh
      | some rk =>
        simp only [hr, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact ixReserveMaybeShim_c17Ok V cfg.instTy k
  | ixRelease k =>
    simp only [GOp.shim?] at hsh
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hsh
    | some im =>
      simp only [hm] at hsh
      cases hr : im.rsvKind with
      | none => simp [hr] at hsh
      | some rk =>
        simp only [hr, Option.map_some, Option.some.injEq] at hsh; subst hsh
        exact ixReleaseShim_c17Ok V cfg.instTy k

/-- **Universal `C17Ok` preservation for `storeProg V cfg`**. -/
theorem c17Ok_storeProg (hc : C17Ok p = true) (hwf : (storeProg V cfg).wf = true) :
    C17Ok (storeProg V cfg) = true :=
  c17Ok_withShims hc hwf (allShims_c17Ok V cfg)

/-- Transitivity of `ExtOf`. -/
theorem extOf_trans {p1 p2 p3 : Program} (h1 : ExtOf p1 p2) (h2 : ExtOf p2 p3) : ExtOf p1 p3 :=
  ⟨h2.1.trans h1.1, fun g fd hlk => h2.2 g fd (h1.2 g fd hlk)⟩

/-- Lookup any enabled shim inside any extension `q` of `storeProg V cfg`. -/
theorem lookupFun_shim_of_ext {q : Program}
    (hnd : ((storeProg V cfg).funs.map FunDef.name).Pairwise (· ≠ ·))
    (hE : ExtOf (storeProg V cfg) q) {op : GOp V cfg} {fd : FunDef}
    (hsh : op.shim? V cfg = some fd) :
    lookupFun q (op.shimName V cfg) = .ok fd := by
  have hmem : fd ∈ allShims V cfg :=
    List.mem_filterMap.mpr ⟨op, mem_allOps V cfg op, hsh⟩
  have hlk := lookupFun_withShims_mem (by simpa [storeProg, withShims] using hnd) hmem
  rw [shim?_name V cfg hsh] at hlk
  exact hE.2 _ _ hlk

/-! ## 3. Unified `pre`, `run`, `spec`, `fp`, `law`, and `frame` on `WfState V` -/

/-- Unified computable `Bool` precondition on `View.State V.np V.ni`. -/
def pre (db : View.State V.np V.ni) (op : GOp V cfg) (vs : List (GVal V.np)) : Bool :=
  match op with
  | .poolAllocMaybe t =>
    cfg.poolAllocOk t &&
      match parseOwnArg (V.poolOwn t) vs with
      | some (oa, []) => poolAllocMaybe_pre V t db oa
      | _ => false
  | .poolDelete t =>
    cfg.poolDelOk t &&
      match parseOwnArg (V.poolOwn t) vs with
      | some (oa, [v]) => match parseHandleVal t v with | some mb => poolDelete_pre V t db oa mb | none => false
      | _ => false
  | .poolReserve t =>
    cfg.poolRsvOk t &&
      match parseOwnArg (V.poolOwn t) vs with
      | some (oa, [vn]) => match parseNatVal vn with | some n => poolReserve_pre V t db oa n | none => false
      | _ => false
  | .fieldGet i =>
    let (tgt, f, ft) := cfg.getField i
    match parseOwnArg tgt vs with
    | some (oa, []) => fieldGet_pre V tgt f ft db oa
    | _ => false
  | .fieldSet i =>
    let (tgt, f, ft) := cfg.getField i
    match parseOwnArg tgt vs with
    | some (oa, [gv]) =>
      match gv.toFVal ft with
      | some fv => fieldSet_pre V tgt f ft db oa fv
      | none => false
    | _ => false
  | .strClear i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb] => match parseHandleVal t vb with | some mb => strClear_pre V t f db mb | none => false
    | _ => false
  | .strPush i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb, vc] =>
      match parseHandleVal t vb, parseNatVal vc with
      | some mb, some c => strPush_pre V t f db mb c
      | _, _ => false
    | _ => false
  | .strLen i =>
    let (t, _, _) := cfg.getStrField i
    match vs with
    | [vb] => match parseHandleVal t vb with | some mb => strLen_pre V t db mb | none => false
    | _ => false
  | .strGetByte i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb, vi] =>
      match parseHandleVal t vb, parseNatVal vi with
      | some mb, some idx => strGetByte_pre V t f db mb idx
      | _, _ => false
    | _ => false
  | .strEq i =>
    let (t, _, _) := cfg.getStrField i
    match vs with
    | [va, vb] =>
      match parseHandleVal t va, parseHandleVal t vb with
      | some ma, some mb => strEq_pre V t db ma mb
      | _, _ => false
    | _ => false
  | .aryReserveMaybe ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, [vn]) =>
        match parseNatVal vn with | some n => aryReserveMaybe_pre V ai db oa n | none => false
      | _ => false
  | .aryAllocRoom ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, []) => aryAllocRoom_pre V ai db oa
      | _ => false
  | .aryN ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, []) => aryN_pre V ai db oa
      | _ => false
  | .aryGetField i =>
    let (ai, f, st) := cfg.getAryField i
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, [vi]) =>
        match parseNatVal vi with | some idx => aryGetField_pre V ai f st db oa idx | none => false
      | _ => false
  | .arySetField i =>
    let (ai, f, st) := cfg.getAryField i
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, [vi, gv]) =>
        match parseNatVal vi, gv.toFVal (.scalar st) with
        | some idx, some fv => arySetField_pre V ai f st db oa idx fv
        | _, _ => false
      | _ => false
  | .aryRemoveLast ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, []) => aryRemoveLast_pre V ai db oa
      | _ => false
  | .aryRemoveAll ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, []) => aryRemoveAll_pre V ai db oa
      | _ => false
  | .aryRelease ai =>
    cfg.aryOk ai &&
      match parseOwnArg (taryOwn V ai) vs with
      | some (oa, []) => aryRelease_pre V ai db oa
      | _ => false
  | .ixInsert k =>
    (cfg.ixMeta k).isSome &&
      match parseOwnArg (V.own k) vs with
      | some (oa, [vb]) =>
        match parseHandleVal (V.elem k) vb with | some mb => ixInsert_pre V k db oa mb | none => false
      | _ => false
  | .ixRemove k =>
    (cfg.ixMeta k).isSome &&
      match parseOwnArg (V.own k) vs with
      | some (oa, [vb]) =>
        match parseHandleVal (V.elem k) vb with | some mb => ixRemove_pre V k db oa mb | none => false
      | _ => false
  | .ixN k =>
    (cfg.ixMeta k).isSome &&
      match parseOwnArg (V.own k) vs with
      | some (oa, []) => ixN_pre V k db oa
      | _ => false
  | .ixCap k =>
    match cfg.ixMeta k with
    | some im =>
      im.capSrc.isSome &&
        match parseOwnArg (V.own k) vs with
        | some (oa, []) => ixCap_pre V k db oa
        | _ => false
    | none => false
  | .ixFirst k =>
    match cfg.ixMeta k with
    | some im =>
      im.hasFirst &&
        match parseOwnArg (V.own k) vs with
        | some (oa, []) => ixFirst_pre V k db oa
        | _ => false
    | none => false
  | .ixNext k =>
    match cfg.ixMeta k with
    | some im =>
      im.hasNext &&
        match vs with
        | [vb] => match parseHandleVal (V.elem k) vb with | some mb => ixNext_pre V k db mb | none => false
        | _ => false
    | none => false
  | .rbLast k =>
    match cfg.ixMeta k with
    | some im =>
      im.rbKeyTy.isSome &&
        match parseOwnArg (V.own k) vs with
        | some (oa, []) => rbLast_pre V k db oa
        | _ => false
    | none => false
  | .rbPrev k =>
    match cfg.ixMeta k with
    | some im =>
      im.rbKeyTy.isSome &&
        match vs with
        | [vb] => match parseHandleVal (V.elem k) vb with | some mb => rbPrev_pre V k db mb | none => false
        | _ => false
    | none => false
  | .rbFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rbKeyTy with
      | some kt =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseNatVal vk with | some key => rbFind_pre V k kt db oa key | none => false
        | _ => false
      | none => false
    | none => false
  | .rbFirstGe k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rbKeyTy with
      | some kt =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseNatVal vk with | some key => rbFirstGe_pre V k kt db oa key | none => false
        | _ => false
      | none => false
    | none => false
  | .rbLastLt k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rbKeyTy with
      | some kt =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseNatVal vk with | some key => rbLastLt_pre V k kt db oa key | none => false
        | _ => false
      | none => false
    | none => false
  | .hashFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.hashKeyTy, im.hashStrKey with
      | some kt, _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseNatVal vk with | some key => hashFind_pre V k kt db oa key | none => false
        | _ => false
      | none, some _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseHandleVal (V.elem k) vk with | some mkey => hashFindStr_pre V k db oa mkey | none => false
        | _ => false
      | none, none => false
    | none => false
  | .ixReserveMaybe k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rsvKind with
      | some _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vn]) =>
          match parseNatVal vn with | some n => ixReserveMaybe_pre V k db oa n | none => false
        | _ => false
      | none => false
    | none => false
  | .ixRelease k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rsvKind with
      | some _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, []) => ixRelease_pre V k db oa
        | _ => false
      | none => false
    | none => false

/-- Unified deterministic execution on raw `GState V` (returns new state + optional `GVal`). -/
def runRaw (st : GState V) (op : GOp V cfg) (vs : List (GVal V.np)) :
    GState V × Option (GVal V.np) :=
  match op with
  | .poolAllocMaybe t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, []) => let r := poolAllocMaybe_run V t st oa; (r.1, some (.h t r.2))
    | _ => (st, some (.h t none))
  | .poolDelete t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, [v]) =>
      match parseHandleVal t v with
      | some mb => (poolDelete_run V t st oa mb, none)
      | none    => (st, none)
    | _ => (st, none)
  | .poolReserve t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, [vn]) =>
      match parseNatVal vn with
      | some n => let r := poolReserve_run V t st oa n; (r.1, some (.int (Int.ofNat r.2)))
      | none   => (st, some (.int 0))
    | _ => (st, some (.int 0))
  | .fieldGet i =>
    let (tgt, f, ft) := cfg.getField i
    match parseOwnArg tgt vs with
    | some (oa, []) => (st, some ((fieldGet_run V tgt f ft st oa).toGVal ft))
    | _ => (st, some ft.toGTy.default)
  | .fieldSet i =>
    let (tgt, f, ft) := cfg.getField i
    match parseOwnArg tgt vs with
    | some (oa, [gv]) =>
      match gv.toFVal ft with
      | some fv => (fieldSet_run V tgt f ft st oa fv, none)
      | none    => (st, none)
    | _ => (st, none)
  | .strClear i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb] =>
      match parseHandleVal t vb with
      | some mb => (strClear_run V f st mb, none)
      | none    => (st, none)
    | _ => (st, none)
  | .strPush i =>
    let (t, f, N) := cfg.getStrField i
    match vs with
    | [vb, vc] =>
      match parseHandleVal t vb, parseNatVal vc with
      | some mb, some c => (strPush_run V f N st mb c, none)
      | _, _            => (st, none)
    | _ => (st, none)
  | .strLen i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb] =>
      match parseHandleVal t vb with
      | some mb => (st, some (.int (Int.ofNat (strLen_run V f st mb))))
      | none    => (st, some (.int 0))
    | _ => (st, some (.int 0))
  | .strGetByte i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb, vi] =>
      match parseHandleVal t vb, parseNatVal vi with
      | some mb, some idx => (st, some (.int (Int.ofNat (strGetByte_run V f st mb idx))))
      | _, _              => (st, some (.int 0))
    | _ => (st, some (.int 0))
  | .strEq i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [va, vb] =>
      match parseHandleVal t va, parseHandleVal t vb with
      | some ma, some mb => (st, some (.bool (strEq_run V f st ma mb)))
      | _, _             => (st, some (.bool false))
    | _ => (st, some (.bool false))
  | .aryReserveMaybe ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, [vn]) =>
      match parseNatVal vn with
      | some n => let r := aryReserveMaybe_run V ai st oa n; (r.1, some (.bool r.2))
      | none   => (st, some (.bool false))
    | _ => (st, some (.bool false))
  | .aryAllocRoom ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => let r := aryAllocRoom_run V ai st oa; (r.1, some (.int (Int.ofNat r.2)))
    | _ => (st, some (.int 0))
  | .aryN ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => (st, some (.int (Int.ofNat (aryN_run V ai st oa))))
    | _ => (st, some (.int 0))
  | .aryGetField i =>
    let (ai, f, stT) := cfg.getAryField i
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, [vi]) =>
      match parseNatVal vi with
      | some idx => (st, some ((aryGetField_run V ai f stT st oa idx).toGVal (.scalar stT)))
      | none     => (st, some (FieldTy.scalar (np := V.np) stT).toGTy.default)
    | _ => (st, some (FieldTy.scalar (np := V.np) stT).toGTy.default)
  | .arySetField i =>
    let (ai, f, stT) := cfg.getAryField i
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, [vi, gv]) =>
      match parseNatVal vi, gv.toFVal (.scalar stT) with
      | some idx, some fv => (arySetField_run V ai f stT st oa idx fv, none)
      | _, _ => (st, none)
    | _ => (st, none)
  | .aryRemoveLast ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => (aryRemoveLast_run V ai st oa, none)
    | _ => (st, none)
  | .aryRemoveAll ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => (aryRemoveAll_run V ai st oa, none)
    | _ => (st, none)
  | .aryRelease ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => (aryRelease_run V ai st oa, none)
    | _ => (st, none)
  | .ixInsert k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [vb]) =>
      match parseHandleVal (V.elem k) vb with
      | some mb => (ixInsert_run V k st oa mb, none)
      | none    => (st, none)
    | _ => (st, none)
  | .ixRemove k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [vb]) =>
      match parseHandleVal (V.elem k) vb with
      | some mb => (ixRemove_run V k st oa mb, none)
      | none    => (st, none)
    | _ => (st, none)
  | .ixN k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, []) => (st, some (.int (Int.ofNat (ixN_run V k st oa))))
    | _ => (st, some (.int 0))
  | .ixCap k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, []) => (st, some (.int (Int.ofNat (ixCap_run V k st oa))))
    | _ => (st, some (.int 0))
  | .ixFirst k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, []) => (st, some (.h (V.elem k) (ixFirst_run V k st oa)))
    | _ => (st, some (.h (V.elem k) none))
  | .ixNext k =>
    match vs with
    | [vb] =>
      match parseHandleVal (V.elem k) vb with
      | some mb => (st, some (.h (V.elem k) (ixNext_run V k st mb)))
      | none    => (st, some (.h (V.elem k) none))
    | _ => (st, some (.h (V.elem k) none))
  | .rbLast k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, []) => (st, some (.h (V.elem k) (rbLast_run V k st oa)))
    | _ => (st, some (.h (V.elem k) none))
  | .rbPrev k =>
    match vs with
    | [vb] =>
      match parseHandleVal (V.elem k) vb with
      | some mb => (st, some (.h (V.elem k) (rbPrev_run V k st mb)))
      | none    => (st, some (.h (V.elem k) none))
    | _ => (st, some (.h (V.elem k) none))
  | .rbFind k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [vk]) =>
      match parseNatVal vk with
      | some key => (st, some (.h (V.elem k) (rbFind_run V k st oa key)))
      | none     => (st, some (.h (V.elem k) none))
    | _ => (st, some (.h (V.elem k) none))
  | .rbFirstGe k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [vk]) =>
      match parseNatVal vk with
      | some key => (st, some (.h (V.elem k) (rbFirstGe_run V k st oa key)))
      | none     => (st, some (.h (V.elem k) none))
    | _ => (st, some (.h (V.elem k) none))
  | .rbLastLt k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [vk]) =>
      match parseNatVal vk with
      | some key => (st, some (.h (V.elem k) (rbLastLt_run V k st oa key)))
      | none     => (st, some (.h (V.elem k) none))
    | _ => (st, some (.h (V.elem k) none))
  | .hashFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.hashKeyTy, im.hashStrKey with
      | none, some kf =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseHandleVal (V.elem k) vk with
          | some mkey => (st, some (.h (V.elem k) (hashFindStr_run V k kf st oa mkey)))
          | none      => (st, some (.h (V.elem k) none))
        | _ => (st, some (.h (V.elem k) none))
      | _, _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vk]) =>
          match parseNatVal vk with
          | some key => (st, some (.h (V.elem k) (hashFind_run V k st oa key)))
          | none     => (st, some (.h (V.elem k) none))
        | _ => (st, some (.h (V.elem k) none))
    | none => (st, some (.h (V.elem k) none))
  | .ixReserveMaybe k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rsvKind with
      | some rk =>
        match parseOwnArg (V.own k) vs with
        | some (oa, [vn]) =>
          match parseNatVal vn with
          | some n => let r := ixReserveMaybe_run V k rk st oa n; (r.1, some (.bool r.2))
          | none   => (st, some (.bool false))
        | _ => (st, some (.bool false))
      | none => (st, some (.bool false))
    | none => (st, some (.bool false))
  | .ixRelease k =>
    match cfg.ixMeta k with
    | some im =>
      match im.rsvKind with
      | some _ =>
        match parseOwnArg (V.own k) vs with
        | some (oa, []) => (ixRelease_run V k st oa, none)
        | _ => (st, none)
      | none => (st, none)
    | none => (st, none)

/-- `runRaw` preserves `GWf V` whenever `pre` holds. -/
theorem runRaw_gWf {st : GState V} (hwf : GWf V st) (op : GOp V cfg) (vs : List (GVal V.np))
    (hpre : pre V cfg st.db op vs = true) :
    GWf V (runRaw V cfg st op vs).1 := by
  cases op with
  | poolAllocMaybe t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, hp]
        exact poolAllocMaybe_run_gWf V t hwf hpre.2
  | poolDelete t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons v tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hh : parseHandleVal t v with
          | none => simp [hp, hh] at hpre
          | some mb =>
            simp only [hp, hh] at hpre
            simp only [runRaw, hp, hh]
            exact poolDelete_run_gWf V t hwf hpre.2
  | poolReserve t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre
          | some n =>
            simp only [hp, hn] at hpre
            simp only [runRaw, hp, hn]
            exact poolReserve_run_gWf V t hwf n hpre.2
  | fieldGet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [runRaw, hfld]
    cases parseOwnArg tgt vs with
    | none => exact hwf
    | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact hwf
  | fieldSet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [pre, hfld] at hpre
    cases hp : parseOwnArg tgt vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons gv tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hfv : gv.toFVal ft with
          | none => simp [hp, hfv] at hpre
          | some fv =>
            simp only [runRaw, hfld, hp, hfv]
            exact fieldSet_run_gWf V tgt f ft hwf oa fv
  | strClear i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [runRaw, hsf]
    cases vs with
    | nil => exact hwf
    | cons vb tl =>
      cases tl with
      | cons _ _ => exact hwf
      | nil => dsimp only; cases parseHandleVal t vb with | none => exact hwf | some mb => exact strClear_run_gWf V f hwf mb
  | strPush i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [runRaw, hsf]
    cases vs with
    | nil => exact hwf
    | cons vb tl =>
      cases tl with
      | nil => exact hwf
      | cons vc tl2 =>
        cases tl2 with
        | cons _ _ => exact hwf
        | nil =>
          dsimp only
          cases parseHandleVal t vb with
          | none => exact hwf
          | some mb => cases parseNatVal vc with | none => exact hwf | some c => exact strPush_run_gWf V f N hwf mb c
  | strLen i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [runRaw, hsf]
    cases vs with
    | nil => exact hwf
    | cons vb tl =>
      cases tl with
      | cons _ _ => exact hwf
      | nil => dsimp only; cases parseHandleVal t vb <;> exact hwf
  | strGetByte i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [runRaw, hsf]
    cases vs with
    | nil => exact hwf
    | cons vb tl =>
      cases tl with
      | nil => exact hwf
      | cons vi tl2 =>
        cases tl2 with
        | cons _ _ => exact hwf
        | nil =>
          dsimp only
          cases parseHandleVal t vb <;> cases parseNatVal vi <;> exact hwf
  | strEq i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [runRaw, hsf]
    cases vs with
    | nil => exact hwf
    | cons va tl =>
      cases tl with
      | nil => exact hwf
      | cons vb tl2 =>
        cases tl2 with
        | cons _ _ => exact hwf
        | nil =>
          dsimp only
          cases parseHandleVal t va <;> cases parseHandleVal t vb <;> exact hwf
  | aryReserveMaybe ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre
          | some n =>
            simp only [hp, hn] at hpre
            simp only [runRaw, hp, hn]
            exact aryReserveMaybe_run_gWf V ai hwf hpre.2
  | aryAllocRoom ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, hp]
        exact aryAllocRoom_run_gWf V ai hwf hpre.2
  | aryN ai =>
    simp only [runRaw]
    cases parseOwnArg (taryOwn V ai) vs with
    | none => exact hwf
    | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact hwf
  | aryGetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [runRaw, hfld]
    cases parseOwnArg (taryOwn V ai) vs with
    | none => exact hwf
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => exact hwf
      | cons vi tl =>
        cases tl with
        | cons _ _ => exact hwf
        | nil => dsimp only; cases parseNatVal vi <;> exact hwf
  | arySetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [pre, hfld, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vi tl1 =>
        cases tl1 with
        | nil => simp [hp] at hpre
        | cons gv tl2 =>
          cases tl2 with
          | cons _ _ => simp [hp] at hpre
          | nil =>
            cases hi : parseNatVal vi with
            | none => simp [hp, hi] at hpre
            | some idx =>
              cases hfv : gv.toFVal (.scalar stT) with
              | none => simp [hp, hi, hfv] at hpre
              | some fv =>
                simp only [hp, hi, hfv] at hpre
                simp only [runRaw, hfld, hp, hi, hfv]
                exact arySetField_run_gWf V ai f stT hwf hpre.2
  | aryRemoveLast ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, hp]
        exact aryRemoveLast_run_gWf V ai hwf hpre.2
  | aryRemoveAll ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, hp]
        exact aryRemoveAll_run_gWf V ai hwf hpre.2
  | aryRelease ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, hp]
        exact aryRelease_run_gWf V ai hwf hpre.2
  | ixInsert k =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hp, hb] at hpre
          | some mb =>
            simp only [hp, hb] at hpre
            simp only [runRaw, hp, hb]
            exact ixInsert_run_gWf V k hwf hpre.2
  | ixRemove k =>
    simp only [runRaw]
    cases parseOwnArg (V.own k) vs with
    | none => exact hwf
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => exact hwf
      | cons vb tl =>
        cases tl with
        | cons _ _ => exact hwf
        | nil =>
          dsimp only
          cases parseHandleVal (V.elem k) vb with
          | none => exact hwf
          | some mb => exact ixRemove_run_gWf V k hwf
  | ixN k | ixCap k | ixFirst k | rbLast k =>
    simp only [runRaw]
    cases parseOwnArg (V.own k) vs with
    | none => exact hwf
    | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact hwf
  | ixNext k | rbPrev k =>
    simp only [runRaw]
    cases vs with
    | nil => exact hwf
    | cons vb tl =>
      cases tl with
      | cons _ _ => exact hwf
      | nil => dsimp only; cases parseHandleVal (V.elem k) vb <;> exact hwf
  | rbFind k | rbFirstGe k | rbLastLt k =>
    simp only [runRaw]
    cases parseOwnArg (V.own k) vs with
    | none => exact hwf
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => exact hwf
      | cons vk tl =>
        cases tl with
        | cons _ _ => exact hwf
        | nil => dsimp only; cases parseNatVal vk <;> exact hwf
  | hashFind k =>
    simp only [runRaw]
    cases cfg.ixMeta k with
    | none => exact hwf
    | some im =>
      dsimp only
      cases im.hashKeyTy with
      | some _ =>
        cases parseOwnArg (V.own k) vs with
        | none => exact hwf
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => exact hwf
          | cons vk tl =>
            cases tl with
            | cons _ _ => exact hwf
            | nil => dsimp only; cases parseNatVal vk <;> exact hwf
      | none =>
        cases im.hashStrKey with
        | some _ =>
          cases parseOwnArg (V.own k) vs with
          | none => exact hwf
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => exact hwf
            | cons vk tl =>
              cases tl with
              | cons _ _ => exact hwf
              | nil => dsimp only; cases parseHandleVal (V.elem k) vk <;> exact hwf
        | none =>
          cases parseOwnArg (V.own k) vs with
          | none => exact hwf
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => exact hwf
            | cons vk tl =>
              cases tl with
              | cons _ _ => exact hwf
              | nil => dsimp only; cases parseNatVal vk <;> exact hwf
  | ixReserveMaybe k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vn tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hn : parseNatVal vn with
              | none => simp [hp, hn] at hpre
              | some n =>
                simp only [hp, hn] at hpre
                simp only [runRaw, hm, hr, hp, hn]
                exact ixReserveMaybe_run_gWf V k rk hwf hpre
  | ixRelease k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | cons _ _ => simp [hp] at hpre
          | nil =>
            simp only [hp] at hpre
            simp only [runRaw, hm, hr, hp]
            exact ixRelease_run_gWf V k hwf hpre

/-- Well-formed store transition on `WfState V`: when `pre` holds, runs `runRaw`
and preserves `GWf` by construction; outside `pre`, leaves the state unchanged. -/
def run (s : WfState V) (op : GOp V cfg) (vs : List (GVal V.np)) :
    WfState V × Option (GVal V.np) :=
  if h : pre V cfg s.1.db op vs = true then
    let r := runRaw V cfg s.1 op vs
    (⟨r.1, runRaw_gWf V cfg s.2 op vs h⟩, r.2)
  else
    (s, (op.res V cfg).map GTy.default)

/-- Unified allocator-free relational specification on `View.State V.np V.ni`. -/
def spec (db : View.State V.np V.ni) (op : GOp V cfg) (vs : List (GVal V.np))
    (db' : View.State V.np V.ni) (res : Option (GVal V.np)) : Prop :=
  match op with
  | .poolAllocMaybe t =>
    ∃ oa mb, parseOwnArg (V.poolOwn t) vs = some (oa, []) ∧
      res = some (.h t mb) ∧ poolAllocMaybe_spec V t db db' oa mb
  | .poolDelete t =>
    res = none ∧ ∃ oa v mb, parseOwnArg (V.poolOwn t) vs = some (oa, [v]) ∧
      parseHandleVal t v = some mb ∧ poolDelete_spec V t db db' oa mb
  | .poolReserve t =>
    ∃ oa vn n k, parseOwnArg (V.poolOwn t) vs = some (oa, [vn]) ∧
      parseNatVal vn = some n ∧ res = some (.int (Int.ofNat k)) ∧
      poolReserve_spec V t db db' oa n k
  | .fieldGet i =>
    let (tgt, f, ft) := cfg.getField i
    ∃ oa fv, parseOwnArg tgt vs = some (oa, []) ∧
      res = some (fv.toGVal ft) ∧ fieldGet_spec V tgt f ft db db' oa fv
  | .fieldSet i =>
    let (tgt, f, ft) := cfg.getField i
    res = none ∧ ∃ oa gv fv, parseOwnArg tgt vs = some (oa, [gv]) ∧
      gv.toFVal ft = some fv ∧ fieldSet_spec V tgt f ft db db' oa fv
  | .strClear i =>
    let (t, f, _) := cfg.getStrField i
    res = none ∧ ∃ vb mb, vs = [vb] ∧ parseHandleVal t vb = some mb ∧ strClear_spec V f db db' mb
  | .strPush i =>
    let (t, f, N) := cfg.getStrField i
    res = none ∧ ∃ vb vc mb c, vs = [vb, vc] ∧ parseHandleVal t vb = some mb ∧
      parseNatVal vc = some c ∧ strPush_spec V f N db db' mb c
  | .strLen i =>
    let (t, f, _) := cfg.getStrField i
    ∃ vb mb len, vs = [vb] ∧ parseHandleVal t vb = some mb ∧
      res = some (.int (Int.ofNat len)) ∧ strLen_spec V f db db' mb len
  | .strGetByte i =>
    let (t, f, _) := cfg.getStrField i
    ∃ vb vi mb idx byte, vs = [vb, vi] ∧ parseHandleVal t vb = some mb ∧
      parseNatVal vi = some idx ∧ res = some (.int (Int.ofNat byte)) ∧
      strGetByte_spec V f db db' mb idx byte
  | .strEq i =>
    let (t, f, _) := cfg.getStrField i
    ∃ va vb ma mb b, vs = [va, vb] ∧ parseHandleVal t va = some ma ∧
      parseHandleVal t vb = some mb ∧ res = some (.bool b) ∧ strEq_spec V f db db' ma mb b
  | .aryReserveMaybe ai =>
    ∃ oa vn n b, parseOwnArg (taryOwn V ai) vs = some (oa, [vn]) ∧
      parseNatVal vn = some n ∧ res = some (.bool b) ∧ aryReserveMaybe_spec V ai db db' oa n b
  | .aryAllocRoom ai =>
    ∃ oa idx, parseOwnArg (taryOwn V ai) vs = some (oa, []) ∧
      res = some (.int (Int.ofNat idx)) ∧ aryAllocRoom_spec V ai db db' oa idx
  | .aryN ai =>
    ∃ oa len, parseOwnArg (taryOwn V ai) vs = some (oa, []) ∧
      res = some (.int (Int.ofNat len)) ∧ aryN_spec V ai db db' oa len
  | .aryGetField i =>
    let (ai, f, stT) := cfg.getAryField i
    ∃ oa vi idx fv, parseOwnArg (taryOwn V ai) vs = some (oa, [vi]) ∧
      parseNatVal vi = some idx ∧ res = some (fv.toGVal (.scalar stT)) ∧
      aryGetField_spec V ai f stT db db' oa idx fv
  | .arySetField i =>
    let (ai, f, stT) := cfg.getAryField i
    res = none ∧ ∃ oa vi gv idx fv, parseOwnArg (taryOwn V ai) vs = some (oa, [vi, gv]) ∧
      parseNatVal vi = some idx ∧ gv.toFVal (.scalar stT) = some fv ∧
      arySetField_spec V ai f stT db db' oa idx fv
  | .aryRemoveLast ai =>
    res = none ∧ ∃ oa, parseOwnArg (taryOwn V ai) vs = some (oa, []) ∧
      aryRemoveLast_spec V ai db db' oa
  | .aryRemoveAll ai =>
    res = none ∧ ∃ oa, parseOwnArg (taryOwn V ai) vs = some (oa, []) ∧
      aryRemoveAll_spec V ai db db' oa
  | .aryRelease ai =>
    res = none ∧ ∃ oa, parseOwnArg (taryOwn V ai) vs = some (oa, []) ∧
      aryRelease_spec V ai db db' oa
  | .ixInsert k =>
    res = none ∧ ∃ oa vb mb, parseOwnArg (V.own k) vs = some (oa, [vb]) ∧
      parseHandleVal (V.elem k) vb = some mb ∧ ixInsert_spec V k db db' oa mb
  | .ixRemove k =>
    res = none ∧ ∃ oa vb mb, parseOwnArg (V.own k) vs = some (oa, [vb]) ∧
      parseHandleVal (V.elem k) vb = some mb ∧ ixRemove_spec V k db db' oa mb
  | .ixN k =>
    ∃ oa len, parseOwnArg (V.own k) vs = some (oa, []) ∧
      res = some (.int (Int.ofNat len)) ∧ ixN_spec V k db db' oa len
  | .ixCap k =>
    ∃ oa cap, parseOwnArg (V.own k) vs = some (oa, []) ∧
      res = some (.int (Int.ofNat cap)) ∧ ixCap_spec V k db db' oa cap
  | .ixFirst k =>
    ∃ oa mb, parseOwnArg (V.own k) vs = some (oa, []) ∧
      res = some (.h (V.elem k) mb) ∧ ixFirst_spec V k db db' oa mb
  | .ixNext k =>
    ∃ vb mb r, vs = [vb] ∧ parseHandleVal (V.elem k) vb = some mb ∧
      res = some (.h (V.elem k) r) ∧ ixNext_spec V k db db' mb r
  | .rbLast k =>
    ∃ oa mb, parseOwnArg (V.own k) vs = some (oa, []) ∧
      res = some (.h (V.elem k) mb) ∧ rbLast_spec V k db db' oa mb
  | .rbPrev k =>
    ∃ vb mb r, vs = [vb] ∧ parseHandleVal (V.elem k) vb = some mb ∧
      res = some (.h (V.elem k) r) ∧ rbPrev_spec V k db db' mb r
  | .rbFind k =>
    ∃ oa vk key r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
      parseNatVal vk = some key ∧ res = some (.h (V.elem k) r) ∧ rbFind_spec V k db db' oa key r
  | .rbFirstGe k =>
    ∃ oa vk key r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
      parseNatVal vk = some key ∧ res = some (.h (V.elem k) r) ∧ rbFirstGe_spec V k db db' oa key r
  | .rbLastLt k =>
    ∃ oa vk key r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
      parseNatVal vk = some key ∧ res = some (.h (V.elem k) r) ∧ rbLastLt_spec V k db db' oa key r
  | .hashFind k =>
    match cfg.ixMeta k with
    | some im =>
      match im.hashKeyTy, im.hashStrKey with
      | none, some kf =>
        ∃ oa vk mkey r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
          parseHandleVal (V.elem k) vk = some mkey ∧ res = some (.h (V.elem k) r) ∧
          hashFindStr_spec V k kf db db' oa mkey r
      | _, _ =>
        ∃ oa vk key r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
          parseNatVal vk = some key ∧ res = some (.h (V.elem k) r) ∧ hashFind_spec V k db db' oa key r
    | none =>
      ∃ oa vk key r, parseOwnArg (V.own k) vs = some (oa, [vk]) ∧
        parseNatVal vk = some key ∧ res = some (.h (V.elem k) r) ∧ hashFind_spec V k db db' oa key r
  | .ixReserveMaybe k =>
    ∃ oa vn n b, parseOwnArg (V.own k) vs = some (oa, [vn]) ∧
      parseNatVal vn = some n ∧ res = some (.bool b) ∧ ixReserveMaybe_spec V k db db' oa n b
  | .ixRelease k =>
    res = none ∧ ∃ oa, parseOwnArg (V.own k) vs = some (oa, []) ∧ ixRelease_spec V k db db' oa

/-- **Unconditional `Store.law` on `WfState V`**: for every well-formed store state
`s : WfState V`, every operation `op`, and every runtime argument list `vs` meeting
`pre`, `run s op vs` satisfies `spec` (including freshness of `poolAllocMaybe` and
unique-owner lookup of `ixNext` / `rbPrev`). -/
theorem law (s : WfState V) (op : GOp V cfg) (vs : List (GVal V.np))
    (hpre : pre V cfg s.view op vs = true) :
    spec V cfg s.view op vs (run V cfg s op vs).1.view (run V cfg s op vs).2 := by
  simp only [WfState.view] at hpre ⊢
  simp only [run, hpre, dite_true]
  cases op with
  | poolAllocMaybe t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨oa, (poolAllocMaybe_run V t s.1 oa).2, rfl, rfl,
          poolAllocMaybe_spec_holds V t s.2 hpre.2⟩
  | poolDelete t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons v tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hh : parseHandleVal t v with
          | none => simp [hp, hh] at hpre
          | some mb =>
            simp only [hp, hh] at hpre
            simp only [runRaw, spec, hp, hh]
            exact ⟨trivial, oa, v, mb, rfl, hh, poolDelete_spec_holds V t s.1 hpre.2⟩
  | poolReserve t =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre
          | some n =>
            simp only [hp, hn] at hpre
            simp only [runRaw, spec, hp, hn]
            exact ⟨oa, vn, n, (poolReserve_run V t s.1 oa n).2, rfl, hn, rfl,
              poolReserve_spec_holds V t s.2 n hpre.2⟩
  | fieldGet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [pre, hfld] at hpre
    cases hp : parseOwnArg tgt vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hfld, hp]
        exact ⟨oa, fieldGet_run V tgt f ft s.1 oa, rfl, rfl, fieldGet_spec_holds V tgt f ft s.1 oa hpre⟩
  | fieldSet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [pre, hfld] at hpre
    cases hp : parseOwnArg tgt vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons gv tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hfv : gv.toFVal ft with
          | none => simp [hp, hfv] at hpre
          | some fv =>
            simp only [hp, hfv] at hpre
            simp only [runRaw, spec, hfld, hp, hfv]
            exact ⟨trivial, oa, gv, fv, rfl, hfv, fieldSet_spec_holds V tgt f ft s.1 oa fv hpre⟩
  | strClear i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | cons _ _ => simp at hpre
      | nil =>
        cases hh : parseHandleVal t vb with
        | none => simp [hh] at hpre
        | some mb =>
          simp only [hh] at hpre
          simp only [runRaw, spec, hsf, hh]
          exact ⟨trivial, vb, mb, rfl, hh, strClear_spec_holds V t f s.1 hpre⟩
  | strPush i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | nil => simp at hpre
      | cons vc tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hh : parseHandleVal t vb with
          | none => simp [hh] at hpre
          | some mb =>
            cases hc : parseNatVal vc with
            | none => simp [hh, hc] at hpre
            | some c =>
              simp only [hh, hc] at hpre
              simp only [runRaw, spec, hsf, hh, hc]
              exact ⟨trivial, vb, vc, mb, c, rfl, hh, hc, strPush_spec_holds V t f N s.1 hpre⟩
  | strLen i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | cons _ _ => simp at hpre
      | nil =>
        cases hh : parseHandleVal t vb with
        | none => simp [hh] at hpre
        | some mb =>
          simp only [hh] at hpre
          simp only [runRaw, spec, hsf, hh]
          exact ⟨vb, mb, strLen_run V f s.1 mb, rfl, hh, rfl, strLen_spec_holds V t f s.1 hpre⟩
  | strGetByte i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | nil => simp at hpre
      | cons vi tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hh : parseHandleVal t vb with
          | none => simp [hh] at hpre
          | some mb =>
            cases hi : parseNatVal vi with
            | none => simp [hh, hi] at hpre
            | some idx =>
              simp only [hh, hi] at hpre
              simp only [runRaw, spec, hsf, hh, hi]
              exact ⟨vb, vi, mb, idx, strGetByte_run V f s.1 mb idx, rfl, hh, hi, rfl,
                strGetByte_spec_holds V t f s.1 hpre⟩
  | strEq i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons va tl =>
      cases tl with
      | nil => simp at hpre
      | cons vb tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hha : parseHandleVal t va with
          | none => simp [hha] at hpre
          | some ma =>
            cases hhb : parseHandleVal t vb with
            | none => simp [hha, hhb] at hpre
            | some mb =>
              simp only [hha, hhb] at hpre
              simp only [runRaw, spec, hsf, hha, hhb]
              exact ⟨va, vb, ma, mb, strEq_run V f s.1 ma mb, rfl, hha, hhb, rfl,
                strEq_spec_holds V t f s.1 hpre⟩
  | aryReserveMaybe ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre
          | some n =>
            simp only [hp, hn] at hpre
            simp only [runRaw, spec, hp, hn]
            exact ⟨oa, vn, n, (aryReserveMaybe_run V ai s.1 oa n).2, rfl, hn, rfl,
              aryReserveMaybe_spec_holds V ai s.1 hpre.2⟩
  | aryAllocRoom ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨oa, (aryAllocRoom_run V ai s.1 oa).2, rfl, rfl, aryAllocRoom_spec_holds V ai s.1 hpre.2⟩
  | aryN ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨oa, aryN_run V ai s.1 oa, rfl, rfl, aryN_spec_holds V ai s.1 hpre.2⟩
  | aryGetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [pre, hfld, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vi tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hi : parseNatVal vi with
          | none => simp [hp, hi] at hpre
          | some idx =>
            simp only [hp, hi] at hpre
            simp only [runRaw, spec, hfld, hp, hi]
            exact ⟨oa, vi, idx, aryGetField_run V ai f stT s.1 oa idx, rfl, hi, rfl,
              aryGetField_spec_holds V ai f stT s.1 hpre.2⟩
  | arySetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [pre, hfld, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vi tl1 =>
        cases tl1 with
        | nil => simp [hp] at hpre
        | cons gv tl2 =>
          cases tl2 with
          | cons _ _ => simp [hp] at hpre
          | nil =>
            cases hi : parseNatVal vi with
            | none => simp [hp, hi] at hpre
            | some idx =>
              cases hfv : gv.toFVal (.scalar stT) with
              | none => simp [hp, hi, hfv] at hpre
              | some fv =>
                simp only [hp, hi, hfv] at hpre
                simp only [runRaw, spec, hfld, hp, hi, hfv]
                exact ⟨trivial, oa, vi, gv, idx, fv, rfl, hi, hfv,
                  arySetField_spec_holds V ai f stT s.1 hpre.2⟩
  | aryRemoveLast ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨trivial, oa, rfl, aryRemoveLast_spec_holds V ai s.1 hpre.2⟩
  | aryRemoveAll ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨trivial, oa, rfl, aryRemoveAll_spec_holds V ai s.1 hpre.2⟩
  | aryRelease ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨trivial, oa, rfl, aryRelease_spec_holds V ai s.1 hpre.2⟩
  | ixInsert k =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hp, hb] at hpre
          | some mb =>
            simp only [hp, hb] at hpre
            simp only [runRaw, spec, hp, hb]
            exact ⟨trivial, oa, vb, mb, rfl, hb, ixInsert_spec_holds V k s.1 hpre.2⟩
  | ixRemove k =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hp, hb] at hpre
          | some mb =>
            simp only [hp, hb] at hpre
            simp only [runRaw, spec, hp, hb]
            exact ⟨trivial, oa, vb, mb, rfl, hb, ixRemove_spec_holds V k s.1 hpre.2⟩
  | ixN k =>
    simp only [pre, Bool.and_eq_true] at hpre
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        simp only [runRaw, spec, hp]
        exact ⟨oa, ixN_run V k s.1 oa, rfl, rfl, ixN_spec_holds V k s.1 hpre.2⟩
  | ixCap k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          simp only [hp] at hpre
          simp only [runRaw, spec, hp]
          exact ⟨oa, ixCap_run V k s.1 oa, rfl, rfl, ixCap_spec_holds V k s.1 hpre.2⟩
  | ixFirst k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          simp only [hp] at hpre
          simp only [runRaw, spec, hp]
          exact ⟨oa, ixFirst_run V k s.1 oa, rfl, rfl, ixFirst_spec_holds V k s.1 hpre.2⟩
  | ixNext k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      cases vs with
      | nil => simp at hpre
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp at hpre
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hb] at hpre
          | some mb =>
            simp only [hb] at hpre
            simp only [runRaw, spec, hb]
            exact ⟨vb, mb, ixNext_run V k s.1 mb, rfl, hb, rfl, ixNext_spec_holds V k s.2 hpre.2⟩
  | rbLast k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          simp only [hp] at hpre
          simp only [runRaw, spec, hp]
          exact ⟨oa, rbLast_run V k s.1 oa, rfl, rfl, rbLast_spec_holds V k s.1 hpre.2⟩
  | rbPrev k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      cases vs with
      | nil => simp at hpre
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp at hpre
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hb] at hpre
          | some mb =>
            simp only [hb] at hpre
            simp only [runRaw, spec, hb]
            exact ⟨vb, mb, rbPrev_run V k s.1 mb, rfl, hb, rfl, rbPrev_spec_holds V k s.2 hpre.2⟩
  | rbFind k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                simp only [runRaw, spec, hp, hk]
                exact ⟨oa, vk, key, rbFind_run V k s.1 oa key, rfl, hk, rfl,
                  rbFind_spec_holds V k kt s.1 hpre⟩
  | rbFirstGe k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                simp only [runRaw, spec, hp, hk]
                exact ⟨oa, vk, key, rbFirstGe_run V k s.1 oa key, rfl, hk, rfl,
                  rbFirstGe_spec_holds V k kt s.1 hpre⟩
  | rbLastLt k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                simp only [runRaw, spec, hp, hk]
                exact ⟨oa, vk, key, rbLastLt_run V k s.1 oa key, rfl, hk, rfl,
                  rbLastLt_spec_holds V k kt s.1 hpre⟩
  | hashFind k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.hashKeyTy with
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                simp only [runRaw, spec, hm, hkt, hp, hk]
                exact ⟨oa, vk, key, hashFind_run V k s.1 oa key, rfl, hk, rfl,
                  hashFind_spec_holds V k kt s.1 hpre⟩
      | none =>
        simp only [hkt] at hpre
        cases hsk : im.hashStrKey with
        | none => simp [hsk] at hpre
        | some kf =>
          simp only [hsk] at hpre
          cases hp : parseOwnArg (V.own k) vs with
          | none => simp [hp] at hpre
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => simp [hp] at hpre
            | cons vk tl =>
              cases tl with
              | cons _ _ => simp [hp] at hpre
              | nil =>
                cases hk : parseHandleVal (V.elem k) vk with
                | none => simp [hp, hk] at hpre
                | some mkey =>
                  simp only [hp, hk] at hpre
                  simp only [runRaw, spec, hm, hkt, hsk, hp, hk]
                  exact ⟨oa, vk, mkey, hashFindStr_run V k kf s.1 oa mkey, rfl, hk, rfl,
                    hashFindStr_spec_holds V k kf s.1 hpre⟩
  | ixReserveMaybe k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vn tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hn : parseNatVal vn with
              | none => simp [hp, hn] at hpre
              | some n =>
                simp only [hp, hn] at hpre
                simp only [runRaw, spec, hm, hr, hp, hn]
                exact ⟨oa, vn, n, (ixReserveMaybe_run V k rk s.1 oa n).2, rfl, hn, rfl,
                  ixReserveMaybe_spec_holds V k rk s.1 hpre⟩
  | ixRelease k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | cons _ _ => simp [hp] at hpre
          | nil =>
            simp only [hp] at hpre
            simp only [runRaw, spec, hm, hr, hp]
            exact ⟨trivial, oa, rfl, ixRelease_spec_holds V k s.1 hpre⟩

/-- Unified footprint predicate per operation (in terms of `Slot V`). -/
def fp (st : GState V) (op : GOp V cfg) (vs : List (GVal V.np)) : Slot V → Prop :=
  match op with
  | .poolAllocMaybe t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, []) => poolAllocMaybe_fp V t oa (poolAllocMaybe_run V t st oa).2
    | _ => fun _ => False
  | .poolDelete t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, [_]) => poolDelete_fp V t oa
    | _ => fun _ => False
  | .poolReserve t =>
    match parseOwnArg (V.poolOwn t) vs with
    | some (oa, [_]) => poolReserve_fp V t oa
    | _ => fun _ => False
  | .fieldSet i =>
    let (tgt, f, _) := cfg.getField i
    match parseOwnArg tgt vs with
    | some (oa, [_]) => fieldSet_fp V tgt f oa
    | _ => fun _ => False
  | .strClear i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb] => match parseHandleVal t vb with | some mb => strClear_fp V f mb | none => fun _ => False
    | _ => fun _ => False
  | .strPush i =>
    let (t, f, _) := cfg.getStrField i
    match vs with
    | [vb, _] => match parseHandleVal t vb with | some mb => strPush_fp V f mb | none => fun _ => False
    | _ => fun _ => False
  | .aryReserveMaybe ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, [_]) => aryReserveMaybe_fp V ai oa
    | _ => fun _ => False
  | .aryAllocRoom ai | .aryRemoveLast ai | .aryRemoveAll ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => aryOnly_fp V ai oa
    | _ => fun _ => False
  | .aryRelease ai =>
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, []) => aryRelease_fp V ai oa
    | _ => fun _ => False
  | .arySetField i =>
    let (ai, _, _) := cfg.getAryField i
    match parseOwnArg (taryOwn V ai) vs with
    | some (oa, [_, _]) => aryOnly_fp V ai oa
    | _ => fun _ => False
  | .ixInsert k | .ixRemove k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [_]) => ixOnly_fp V k oa
    | _ => fun _ => False
  | .ixReserveMaybe k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, [_]) => ixReserveMaybe_fp V k oa
    | _ => fun _ => False
  | .ixRelease k =>
    match parseOwnArg (V.own k) vs with
    | some (oa, []) => ixRelease_fp V k oa
    | _ => fun _ => False
  | .fieldGet _ | .strLen _ | .strGetByte _ | .strEq _ | .aryN _ | .aryGetField _ | .ixN _ | .ixCap _
  | .ixFirst _ | .ixNext _ | .rbLast _ | .rbPrev _ | .rbFind _ | .rbFirstGe _ | .rbLastLt _ | .hashFind _ =>
    fun _ => False

/-- **Unified frame law**: every operation preserves every slot outside `fp V cfg s.1 op vs`. -/
theorem frame (s : WfState V) (op : GOp V cfg) (vs : List (GVal V.np)) :
    SameOutside V (fp V cfg s.1 op vs) s.1 (run V cfg s op vs).1.1 := by
  unfold run
  split
  · cases op with
    | poolAllocMaybe t =>
      simp only [runRaw, fp]
      cases parseOwnArg (V.poolOwn t) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => exact SameOutside.refl _ _
        | nil => exact poolAllocMaybe_frame V t s.1 oa
    | poolDelete t =>
      simp only [runRaw, fp]
      cases parseOwnArg (V.poolOwn t) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons v tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseHandleVal t v with
            | none => exact SameOutside.refl _ _
            | some mb => exact poolDelete_frame V t s.1 oa mb
    | poolReserve t =>
      simp only [runRaw, fp]
      cases parseOwnArg (V.poolOwn t) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vn tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseNatVal vn with
            | none => exact SameOutside.refl _ _
            | some n => exact poolReserve_frame V t s.1 oa n
    | fieldGet i =>
      rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
      simp only [runRaw, hfld]
      cases parseOwnArg tgt vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact SameOutside.refl _ _
    | fieldSet i =>
      rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
      simp only [runRaw, fp, hfld]
      cases parseOwnArg tgt vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons gv tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases gv.toFVal ft with
            | none => exact SameOutside.refl _ _
            | some fv => exact fieldSet_frame V tgt f ft s.1 oa fv
    | strClear i =>
      rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
      simp only [runRaw, fp, hsf]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons vb tl =>
        cases tl with
        | cons _ _ => exact SameOutside.refl _ _
        | nil =>
          dsimp only
          cases parseHandleVal t vb with
          | none => exact SameOutside.refl _ _
          | some mb => exact strClear_frame V f s.1 mb
    | strPush i =>
      rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
      simp only [runRaw, fp, hsf]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons vb tl =>
        cases tl with
        | nil => exact SameOutside.refl _ _
        | cons vc tl2 =>
          cases tl2 with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseHandleVal t vb with
            | none => exact SameOutside.refl _ _
            | some mb =>
              cases parseNatVal vc with
              | none => exact SameOutside.refl _ _
              | some c => exact strPush_frame V f N s.1 mb c
    | strLen i =>
      rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
      simp only [runRaw, hsf]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons vb tl =>
        cases tl with
        | cons _ _ => exact SameOutside.refl _ _
        | nil => dsimp only; cases parseHandleVal t vb <;> exact SameOutside.refl _ _
    | strGetByte i =>
      rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
      simp only [runRaw, hsf]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons vb tl =>
        cases tl with
        | nil => exact SameOutside.refl _ _
        | cons vi tl2 =>
          cases tl2 with
          | cons _ _ => exact SameOutside.refl _ _
          | nil => dsimp only; cases parseHandleVal t vb <;> cases parseNatVal vi <;> exact SameOutside.refl _ _
    | strEq i =>
      rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
      simp only [runRaw, hsf]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons va tl =>
        cases tl with
        | nil => exact SameOutside.refl _ _
        | cons vb tl2 =>
          cases tl2 with
          | cons _ _ => exact SameOutside.refl _ _
          | nil => dsimp only; cases parseHandleVal t va <;> cases parseHandleVal t vb <;> exact SameOutside.refl _ _
    | aryReserveMaybe ai =>
      simp only [runRaw, fp]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vn tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseNatVal vn with
            | none => exact SameOutside.refl _ _
            | some n => exact aryReserveMaybe_frame V ai s.1 oa n
    | aryAllocRoom ai =>
      simp only [runRaw, fp]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest with | nil => exact aryAllocRoom_frame V ai s.1 oa | cons _ _ => exact SameOutside.refl _ _
    | aryN ai =>
      simp only [runRaw]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact SameOutside.refl _ _
    | aryGetField i =>
      rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
      simp only [runRaw, hfld]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vi tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil => dsimp only; cases parseNatVal vi <;> exact SameOutside.refl _ _
    | arySetField i =>
      rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
      simp only [runRaw, fp, hfld]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vi tl1 =>
          cases tl1 with
          | nil => exact SameOutside.refl _ _
          | cons gv tl2 =>
            cases tl2 with
            | cons _ _ => exact SameOutside.refl _ _
            | nil =>
              dsimp only
              cases parseNatVal vi with
              | none => exact SameOutside.refl _ _
              | some idx =>
                cases gv.toFVal (.scalar stT) with
                | none => exact SameOutside.refl _ _
                | some fv => exact arySetField_frame V ai f stT s.1 oa idx fv
    | aryRemoveLast ai =>
      simp only [runRaw, fp]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest with | nil => exact aryRemoveLast_frame V ai s.1 oa | cons _ _ => exact SameOutside.refl _ _
    | aryRemoveAll ai =>
      simp only [runRaw, fp]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest with | nil => exact aryRemoveAll_frame V ai s.1 oa | cons _ _ => exact SameOutside.refl _ _
    | aryRelease ai =>
      simp only [runRaw, fp]
      cases parseOwnArg (taryOwn V ai) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest with | nil => exact aryRelease_frame V ai s.1 oa | cons _ _ => exact SameOutside.refl _ _
    | ixInsert k =>
      simp only [runRaw, fp]
      cases parseOwnArg (V.own k) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vb tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseHandleVal (V.elem k) vb with
            | none => exact SameOutside.refl _ _
            | some mb => exact ixInsert_frame V k s.1 oa mb
    | ixRemove k =>
      simp only [runRaw, fp]
      cases parseOwnArg (V.own k) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vb tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil =>
            dsimp only
            cases parseHandleVal (V.elem k) vb with
            | none => exact SameOutside.refl _ _
            | some mb => exact ixRemove_frame V k s.1 oa mb
    | ixN k | ixCap k | ixFirst k | rbLast k =>
      simp only [runRaw]
      cases parseOwnArg (V.own k) vs with
      | none => exact SameOutside.refl _ _
      | some r => obtain ⟨oa, rest⟩ := r; cases rest <;> exact SameOutside.refl _ _
    | ixNext k | rbPrev k =>
      simp only [runRaw]
      cases vs with
      | nil => exact SameOutside.refl _ _
      | cons vb tl =>
        cases tl with
        | cons _ _ => exact SameOutside.refl _ _
        | nil => dsimp only; cases parseHandleVal (V.elem k) vb <;> exact SameOutside.refl _ _
    | rbFind k | rbFirstGe k | rbLastLt k =>
      simp only [runRaw]
      cases parseOwnArg (V.own k) vs with
      | none => exact SameOutside.refl _ _
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | nil => exact SameOutside.refl _ _
        | cons vk tl =>
          cases tl with
          | cons _ _ => exact SameOutside.refl _ _
          | nil => dsimp only; cases parseNatVal vk <;> exact SameOutside.refl _ _
    | hashFind k =>
      simp only [runRaw]
      cases cfg.ixMeta k with
      | none => exact SameOutside.refl _ _
      | some im =>
        dsimp only
        cases im.hashKeyTy with
        | some _ =>
          cases parseOwnArg (V.own k) vs with
          | none => exact SameOutside.refl _ _
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => exact SameOutside.refl _ _
            | cons vk tl =>
              cases tl with
              | cons _ _ => exact SameOutside.refl _ _
              | nil => dsimp only; cases parseNatVal vk <;> exact SameOutside.refl _ _
        | none =>
          cases im.hashStrKey with
          | some _ =>
            cases parseOwnArg (V.own k) vs with
            | none => exact SameOutside.refl _ _
            | some r =>
              obtain ⟨oa, rest⟩ := r
              cases rest with
              | nil => exact SameOutside.refl _ _
              | cons vk tl =>
                cases tl with
                | cons _ _ => exact SameOutside.refl _ _
                | nil => dsimp only; cases parseHandleVal (V.elem k) vk <;> exact SameOutside.refl _ _
          | none =>
            cases parseOwnArg (V.own k) vs with
            | none => exact SameOutside.refl _ _
            | some r =>
              obtain ⟨oa, rest⟩ := r
              cases rest with
              | nil => exact SameOutside.refl _ _
              | cons vk tl =>
                cases tl with
                | cons _ _ => exact SameOutside.refl _ _
                | nil => dsimp only; cases parseNatVal vk <;> exact SameOutside.refl _ _
    | ixReserveMaybe k =>
      simp only [runRaw, fp]
      cases cfg.ixMeta k with
      | none => exact SameOutside.refl _ _
      | some im =>
        dsimp only
        cases im.rsvKind with
        | none => exact SameOutside.refl _ _
        | some rk =>
          dsimp only
          cases parseOwnArg (V.own k) vs with
          | none => exact SameOutside.refl _ _
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => exact SameOutside.refl _ _
            | cons vn tl =>
              cases tl with
              | cons _ _ => exact SameOutside.refl _ _
              | nil =>
                dsimp only
                cases parseNatVal vn with
                | none => exact SameOutside.refl _ _
                | some n => exact ixReserveMaybe_frame V k rk s.1 oa n
    | ixRelease k =>
      simp only [runRaw, fp]
      cases cfg.ixMeta k with
      | none => exact SameOutside.refl _ _
      | some im =>
        dsimp only
        cases im.rsvKind with
        | none => exact SameOutside.refl _ _
        | some _ =>
          dsimp only
          cases parseOwnArg (V.own k) vs with
          | none => exact SameOutside.refl _ _
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | cons _ _ => exact SameOutside.refl _ _
            | nil => exact ixRelease_frame V k s.1 oa
  · exact SameOutside.refl _ _

/-! ## 4. Per-schema proof bundle (`StoreProofs`) and unified `op_shim_callAt` -/

/-- Uniform call-depth budget `K` required by any store shim in `(V, cfg)`. -/
def storeK : Nat :=
  (List.finRange V.ni).foldl
    (fun acc k => max acc (max ((V.ix k).kIns + 1) ((V.ix k).kRem + 1))) 5

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => Nat.le_refl _
  | a :: rest, init =>
    Nat.le_trans (Nat.le_max_left init (f a)) (foldl_max_ge_init f rest (max init (f a)))

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => by cases h
  | a :: rest, init, x, h => by
    simp only [List.foldl]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge_init f rest _)
    · exact foldl_max_ge_mem f rest _ hrest

theorem storeK_ge_5 : 5 ≤ storeK V :=
  foldl_max_ge_init _ (List.finRange V.ni) 5

theorem storeK_ge_kIns (k : Fin V.ni) : (V.ix k).kIns + 1 ≤ storeK V := by
  unfold storeK
  exact Nat.le_trans (Nat.le_max_left _ _)
    (foldl_max_ge_mem (fun k => max ((V.ix k).kIns + 1) ((V.ix k).kRem + 1))
      (List.finRange V.ni) 5 (List.mem_finRange k))

theorem storeK_ge_kRem (k : Fin V.ni) : (V.ix k).kRem + 1 ≤ storeK V := by
  unfold storeK
  exact Nat.le_trans (Nat.le_max_right _ _)
    (foldl_max_ge_mem (fun k => max ((V.ix k).kIns + 1) ((V.ix k).kRem + 1))
      (List.finRange V.ni) 5 (List.mem_finRange k))

/-- Decidable helper for `PoolDelProof.withUnxref`'s `hxs` obligation. -/
theorem xrefs_in_vixs_of_allB {V : VSch p} {t : Fin V.np} {xs : List XrefIx}
    (h : xs.all (fun x => (List.finRange V.ni).any
      (fun k => decide (V.ixc k = x.ix.ctx ∧ V.elem k = t))) = true) :
    ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t := by
  intro x hx
  have h1 := List.all_eq_true.mp h x hx
  simp only [List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨k, _, hk⟩ := h1
  exact ⟨k, hk⟩

/-- Decidable helper for `PoolDelProof.withUnxref`'s `hvs` obligation. -/
theorem via_mem_of_allB {V : VSch p} {t : Fin V.np} {xs : List XrefIx}
    (h : xs.all (fun x => match x.via with
      | none => true | some v => (V.rowVals t).contains v) = true) :
    ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t := by
  intro x hx v hv
  have h1 := List.all_eq_true.mp h x hx
  rw [hv] at h1
  simpa [List.contains_eq_mem] using h1

/-- Proof obligations for `poolDelete` on pool `t` (with or without `Unxref`). -/
inductive PoolDelProof (t : Fin V.np) where
  | withUnxref
      (hflat : V.flatB t = true)
      (hn : Tpool.NextIn (V.pool t) V.structs)
      (hz : Tpool.ZOk (V.pool t) V.structs p)
      (elem : Ident) (xs : List XrefIx)
      (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
      (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
      (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
      (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t)
  | noUnxref
      (hflat : V.flatB t = true)
      (hn : Tpool.NextIn (V.pool t) V.structs)
      (hz : Tpool.ZOk (V.pool t) V.structs p)
      (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) none))

/-- Proof obligations for an enabled `Tary` array `ai`. -/
structure AryProof (ai : Fin V.tarys.length) where
  hgl    : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true
  hz     : Tpool.ZOk (taryCtx V ai) V.structs p
  hlkAM  : lookupFun p ((taryCtx V ai).fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef (taryCtx V ai) V.structs)
  hlkN   : lookupFun p ((taryCtx V ai).fn "N")               = .ok (Tary.nDef (taryCtx V ai))
  hlkA   : lookupFun p ((taryCtx V ai).fn "Alloc")           = .ok (Tary.allocDef (taryCtx V ai) V.structs)
  hlkR   : lookupFun p ((taryCtx V ai).fn "Reserve")         = .ok (Tary.reserveDef (taryCtx V ai))
  hlkAR  : lookupFun p ((taryCtx V ai).fn "AbsReserve")      = .ok (Tary.absReserveDef (taryCtx V ai) V.structs)
  hlkQF  : lookupFun p ((taryCtx V ai).fn "qFind")           = .ok (Tary.qFindDef (taryCtx V ai))
  hlkRL  : lookupFun p ((taryCtx V ai).fn "RemoveLast")      = .ok (Tary.removeLastDef (taryCtx V ai))
  hlkRA  : lookupFun p ((taryCtx V ai).fn "RemoveAll")       = .ok (Tary.removeAllDef (taryCtx V ai))
  hlkRel : lookupFun p ((taryCtx V ai).fn "Release")         = .ok (Tary.releaseDef (taryCtx V ai))

/-- Proof obligations for a registered index `k` matching metadata `im : IxMeta`. -/
structure IxProof (k : Fin V.ni) (im : IxMeta) where
  hgl          : ownGlobOk V (V.ixc k) (V.own k) = true
  ops          : IxOps V k
  hinsOp       : ops.insOp = im.insOp
  hinsRet      : ops.insHasRet = im.insHasRet
  hcntF        : ops.cntField = im.cntField
  capConst     : ∀ c, im.capSrc = some (.const c) → (V.ix k).roomC = some c
  capField     : ∀ f, im.capSrc = some (.field f) →
    ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
      rdP m o f = some (.u32 (UInt32.ofNat ((V.ix k).room m o)))
  capHalfField : ∀ f, im.capSrc = some (.halfField f) →
    ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) →
      ∃ S : UInt32, rdP m o f = some (.u32 S) ∧ (V.ix k).room m o = S.toNat / 2
  first?       : im.hasFirst = true → Σ' (hf : HasFirst V k), hf.dFirst + 1 ≤ storeK V
  next?        : im.hasNext = true → Σ' (hn : HasNext V k), hn.dNext + 1 ≤ storeK V
  rbtree?      : ∀ kt, im.rbKeyTy = some kt → Σ' (rb : IsRbtree V k), rb.t.kt = kt
  hash?        : ∀ kt, im.hashKeyTy = some kt → Σ' (hh : HasHashFind V k), hh.kt = kt
  hashStr?     : ∀ kf, im.hashStrKey = some kf → HasHashFindStr V k kf
  rsv?         : ∀ rk, im.rsvKind = some rk → HasIxReserve V k rk

/-- Per-schema proof bundle connecting `storeProg V cfg` to `V.Abs`. -/
structure StoreProofs where
  hN        : V.NamesOk
  hZ        : V.ZeroOk
  hkn       : ∀ k v, V.keyN k v = natOfV v
  hnd       : ((storeProg V cfg).funs.map FunDef.name).Pairwise (· ≠ ·)
  poolAlloc : ∀ t, cfg.poolAllocOk t = true →
    Tpool.ZOk (V.pool t) V.structs p ∧
    lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs)
  poolDel   : ∀ t, cfg.poolDelOk t = true → PoolDelProof V t
  poolRsv   : ∀ t, cfg.poolRsvOk t = true →
    Tpool.NextIn (V.pool t) V.structs ∧
    Tpool.ZOk (V.pool t) V.structs p ∧
    lookupFun p ((V.pool t).fn "Reserve") = .ok (Tpool.reserveDef (V.pool t))
  str       : ∀ i : Fin cfg.strFields.length,
    let (t, f, N) := cfg.getStrField i
    StrProof V t f N
  ary       : ∀ ai, cfg.aryOk ai = true → AryProof V ai
  ix        : ∀ k im, cfg.ixMeta k = some im → IxProof V k im

private theorem roomC_eq_of_eqRec {p : Program} {c1 c2 : FieldCtx}
    (h : c1 = c2) (x : VIx p c2) : (h ▸ x).roomC = x.roomC := by
  cases h; rfl

/-- Build `IxProof` for any `Rbtree` index with metadata `IxMeta.rbtree rb.t`. -/
def ixProof_rbtree {k : Fin V.ni} (hN : V.NamesOk) (rb : IsRbtree V k)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hkz : RbtreeC.decKey rb.t.kt (some (zval rb.t.kt)) = some 0)
    (hlkII : lookupFun p (rb.t.c.fn "InsertImpl") = .ok (Rbtree.insertImplDef rb.t.c))
    (hlkI : lookupFun p (rb.t.c.fn "Insert") = .ok (Rbtree.insertDef rb.t.c))
    (hlkRI : lookupFun p (rb.t.c.fn "RemoveImpl") = .ok (Rbtree.removeImplDef rb.t.c))
    (hlkR : lookupFun p (rb.t.c.fn "Remove") = .ok (Rbtree.removeDef rb.t.c))
    (hix : V.ix k = rb.hc ▸ rbtreeV rb.t p rb.hv rb.hok hkz hlkII hlkI hlkRI hlkR) :
    IxProof V k (IxMeta.rbtree rb.t) where
  hgl := hgl
  ops := ixOps_rbtree V rb.hc rb.hv rb.hok hkz hlkII hlkI hlkRI hlkR hix
  hinsOp := rfl
  hinsRet := rfl
  hcntF := rfl
  capConst c hc := by
    simp only [IxMeta.rbtree, Option.some.injEq, IxCapCfg.const.injEq] at hc
    subst hc; rw [hix, roomC_eq_of_eqRec rb.hc]; rfl
  capField _ hf := by simp [IxMeta.rbtree] at hf
  capHalfField _ hf := by simp [IxMeta.rbtree] at hf
  first? _ := ⟨rb.hasFirst V hN, Nat.le_trans (by decide : 0 + 1 ≤ 5) (storeK_ge_5 V)⟩
  next? _ := ⟨rb.hasNext V hN, Nat.le_trans (by decide : 0 + 1 ≤ 5) (storeK_ge_5 V)⟩
  rbtree? kt hkt := by
    simp only [IxMeta.rbtree, Option.some.injEq] at hkt
    exact ⟨rb, hkt⟩
  hash? _ hkt := by simp [IxMeta.rbtree] at hkt
  hashStr? _ h := by simp [IxMeta.rbtree] at h
  rsv? _ hr := by simp [IxMeta.rbtree] at hr

/-- Build `IxProof` for any `Llist` index with metadata `IxMeta.llist c`. -/
def ixProof_llist {k : Fin V.ni} {c : FieldCtx} (hN : V.NamesOk) (hc : V.ixc k = c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : Llist.Valid c)
    (hlkI : lookupFun p (c.fn "Insert") = .ok (Llist.insertDef c))
    (hlkR : lookupFun p (c.fn "Remove") = .ok (Llist.removeDef c))
    (hlkF : lookupFun p (c.fn "First") = .ok (Llist.firstDef c))
    (hlkN : lookupFun p (c.fn "Next") = .ok (Llist.nextDef c))
    (hix : V.ix k = hc ▸ llistV c p hv hlkI hlkR) :
    IxProof V k (IxMeta.llist c) :=
  let ops := ixOps_llist V hc hv hlkI hlkR hix
  have hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → Llist.Rep (V.ixc k) m o v := by
    intro key m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
        ix0 = e ▸ llistV c p hv hlkI hlkR →
        (ix0.S key).Rep m o (ix0.tv key v) → Llist.Rep c0 m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hcnt' : (V.ix k).cntF = some ((V.ixc k).pfN "n") :=
    ops.hcnt.trans (congrArg (fun x => some (x.pfN "n")) hc.symm)
  have hlkF' : lookupFun p ((V.ixc k).fn "First") = .ok (Llist.firstDef (V.ixc k)) := by rw [hc]; exact hlkF
  have hlkN' : lookupFun p ((V.ixc k).fn "Next") = .ok (Llist.nextDef (V.ixc k)) := by rw [hc]; exact hlkN
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst cap hcap := by
      simp only [IxMeta.llist, Option.some.injEq, IxCapCfg.const.injEq] at hcap
      subst hcap; rw [hix, roomC_eq_of_eqRec hc]; rfl
    capField _ hf := by simp [IxMeta.llist] at hf
    capHalfField _ hf := by simp [IxMeta.llist] at hf
    first? _ := ⟨hasFirst_llist V hN hR hcnt' hlkF', Nat.le_trans (by decide : 0 + 1 ≤ 5) (storeK_ge_5 V)⟩
    next? _ := ⟨hasNext_llist V hN hR hlkN', Nat.le_trans (by decide : 0 + 1 ≤ 5) (storeK_ge_5 V)⟩
    rbtree? _ hkt := by simp [IxMeta.llist] at hkt
    hash? _ hkt := by simp [IxMeta.llist] at hkt
    hashStr? _ h := by simp [IxMeta.llist] at h
    rsv? _ hr := by simp [IxMeta.llist] at hr }

/-- Build `IxProof` for any `Ohash` index with metadata `IxMeta.ohash t`. -/
def ixProof_ohash {k : Fin V.ni} {t : OhashC.Oh} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : t.Valid) (hsa : t.SlotApart) (hz : t.SlotZero p)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ohash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Ohash.absReserveDef t.c))
    (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Ohash.absReserveMaybeDef t.c))
    (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Ohash.releaseDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Ohash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Ohash.removeDef t.c))
    (hix : V.ix k = hc ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    IxProof V k (IxMeta.ohash t) :=
  let ops := ixOps_ohash V hN hc hv hsa hz hkz hkv hkf hkn hlkI hlkH hlkR hlkA hlkF hlkD hix
  have hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v := by
    intro key m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD →
        (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0 := by
    intro m o
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD →
        ix0.room m o = match rdP m o t.sN with | some (.u32 S) => S.toNat / 2 | _ => 0 := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.ohash] at h
    capField _ h := by simp [IxMeta.ohash] at h
    capHalfField f hf key m o v hr := by
      simp only [IxMeta.ohash, Option.some.injEq, IxCapCfg.halfField.injEq] at hf
      subst hf
      obtain ⟨S, _, hsN, -⟩ := hR key m o v hr
      exact ⟨UInt32.ofNat S, hsN, by rw [hroom, hsN]⟩
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.ohash] at h
    hash? kt hkt := by
      simp only [IxMeta.ohash, Option.some.injEq] at hkt
      exact ⟨hasHashFind_ohash V hN hc hR hkv hkf hkn (kt_ne_bool_of_hkz hkz) ops.hcnt hlkF hlkH, hkt⟩
    hashStr? _ h := by simp [IxMeta.ohash] at h
    rsv? rk hrk := by
      simp only [IxMeta.ohash, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
          ix0 = e ▸ ohashV t p hv hsa hz hkz hlkI hlkH hlkR hlkA hlkF hlkD →
          (∀ key m o v, t.Rep m o v → (ix0.S key).Rep m o (ix0.tv key v)) ∧
          (∀ m o, ix0.blk m o = match rdP m o t.sE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ t.blkW m o w) ∧
          ix0.on = t.parFields ∧ ix0.wn = t.wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hRBack, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .ohash t hc hv hz hlkAM hlkRel ops.hcnt hR hRBack hroom hblk hauxW hon hwn }

/-- Build `IxProof` for any unique chained `Thash` index with metadata `IxMeta.thash t`. -/
def ixProof_thash {k : Fin V.ni} {t : ThashC.Th} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : t.Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hkv : t.key ∈ V.rowVals (V.elem k))
    (hkf : V.keyF k = some t.key)
    (hkn : ∀ v, V.keyN k v = natOfV v)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c))
    (hlkF : lookupFun p (t.c.fn "Find") = .ok (Thash.findDef t.c t.key t.kt))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : V.ix k = hc ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD) :
    IxProof V k (IxMeta.thash t) :=
  let ops := ixOps_thash V hN hc hv hkz hkv hkf hkn hlkI hlkH hlkR hlkA hlkF hlkD hix
  have hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → t.Rep m o v := by
    intro key m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD →
        (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
    intro m o
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD →
        ix0.room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.thash] at h
    capField f hf key m o v hr := by
      simp only [IxMeta.thash, Option.some.injEq, IxCapCfg.field.injEq] at hf
      subst hf
      obtain ⟨nb, _, hbN, -⟩ := hR key m o v hr
      rw [hroom, hbN]; simp only [UInt32.ofNat_toNat]
    capHalfField _ h := by simp [IxMeta.thash] at h
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.thash] at h
    hash? kt hkt := by
      simp only [IxMeta.thash, Option.some.injEq] at hkt
      exact ⟨hasHashFind_thash V hN hc hR hkv hkf hkn (kt_ne_bool_of_hkz hkz) ops.hcnt hlkF hlkH, hkt⟩
    hashStr? _ h := by simp [IxMeta.thash] at h
    rsv? rk hrk := by
      simp only [IxMeta.thash, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
          ix0 = e ▸ thashV t p hv hkz hlkI hlkH hlkR hlkA hlkF hlkD →
          (∀ key m o v, t.Rep m o v → (ix0.S key).Rep m o (ix0.tv key v)) ∧
          (∀ m o, ix0.blk m o = match rdP m o t.bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ t.toG.blkW m o w) ∧
          ix0.on = t.toG.parFields ∧ ix0.wn = t.toG.wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hRBack, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .thash t.toG hc hv hlkAM hlkRel ops.hcnt
        (fun key m o v h => t.rep_iff.mp (hR key m o v h))
        (fun key m o v h => hRBack key m o v (t.rep_iff.mpr h))
        hroom hblk hauxW hon hwn }

/-- Build `IxProof` for any non-unique chained `ThashNu` index with metadata `IxMeta.thashNu t`. -/
def ixProof_thashNu {k : Fin V.ni} {t : ThashC.Th} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : (t.toGU false).Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Thash.reserveDef t.c))
    (hlkA : lookupFun p (t.c.fn "AbsReserve") = .ok (Thash.absReserveDef t.c))
    (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef t.c))
    (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Thash.releaseDef t.c))
    (hlkD : lookupFun p (t.c.fn "Remove") = .ok (Thash.removeDef t.c))
    (hix : V.ix k = hc ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD) :
    IxProof V k (IxMeta.thashNu t) :=
  let ops := ixOps_thashNu V hN hc hv hkz hlkI hlkH hlkR hlkA hlkD hix
  have hR : ∀ key m o v, ((V.ix k).S key).Rep m o ((V.ix k).tv key v) → (t.toGU false).Rep m o v := by
    intro key m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD →
        (ix0.S key).Rep m o (ix0.tv key v) → (t.toGU false).Rep m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hroom : ∀ m o, (V.ix k).room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
    intro m o
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD →
        ix0.room m o = match rdP m o t.bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.thashNu] at h
    capField f hf key m o v hr := by
      simp only [IxMeta.thashNu, Option.some.injEq, IxCapCfg.field.injEq] at hf
      subst hf
      obtain ⟨nb, _, hbN, -⟩ := hR key m o v hr
      change rdP m o t.bN = some (.u32 (UInt32.ofNat nb)) at hbN
      rw [hroom, hbN]; simp only [UInt32.ofNat_toNat]
    capHalfField _ h := by simp [IxMeta.thashNu] at h
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.thashNu] at h
    hash? _ h := by simp [IxMeta.thashNu] at h
    hashStr? _ h := by simp [IxMeta.thashNu] at h
    rsv? rk hrk := by
      simp only [IxMeta.thashNu, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
          ix0 = e ▸ thashNuV t p hv hkz hlkI hlkH hlkR hlkA hlkD →
          (∀ key m o v, (t.toGU false).Rep m o v → (ix0.S key).Rep m o (ix0.tv key v)) ∧
          (∀ m o, ix0.blk m o = match rdP m o (t.toGU false).bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ (t.toGU false).blkW m o w) ∧
          ix0.on = (t.toGU false).parFields ∧ ix0.wn = (t.toGU false).wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hRBack, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .thash (t.toGU false) hc hv hlkAM hlkRel ops.hcnt hR hRBack hroom hblk hauxW hon hwn }

/-- Build `IxProof` for any unique string-keyed chained `Thash` index with metadata
`IxMeta.thashStr (ThashStr.strG c key) key`. -/
def ixProof_thashStr {k : Fin V.ni} {c : FieldCtx} {key : Ident} {N : Nat}
    (hN : V.NamesOk) (hc : V.ixc k = c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : (ThashStr.strG c key).Valid)
    (hsf : (key, N) ∈ V.strFlds (V.elem k))
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkE : lookupFun p "span_eq" = .ok SpanLib.eqDef)
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    (hlkAM : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef c))
    (hlkRel : lookupFun p (c.fn "Release") = .ok (Thash.releaseDef c))
    (hlkF : lookupFun p (c.fn "Find") = .ok (Thash.findStrDef c key))
    (hlkD : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c))
    (hix : V.ix k = hc ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD) :
    IxProof V k (IxMeta.thashStr (ThashStr.strG c key) key) :=
  let ops := ixOps_thashStr V hN hc hv hsf hlkI hlkH hlkE hlkR hlkA hlkF hlkD hix
  have hR : ∀ key' m o v, ((V.ix k).S key').Rep m o ((V.ix k).tv key' v) → (ThashStr.strG c key).Rep m o v := by
    intro key' m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
        ix0 = e ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD →
        (ix0.S key').Rep m o (ix0.tv key' v) → (ThashStr.strG c key).Rep m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hroom : ∀ m o, (V.ix k).room m o = match rdP m o (ThashStr.strG c key).bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
    intro m o
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
        ix0 = e ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD →
        ix0.room m o = match rdP m o (ThashStr.strG c key).bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.thashStr] at h
    capField f hf key' m o v hr := by
      simp only [IxMeta.thashStr, Option.some.injEq, IxCapCfg.field.injEq] at hf
      subst hf
      obtain ⟨nb, _, hbN, -⟩ := hR key' m o v hr
      rw [hroom, hbN]; simp only [UInt32.ofNat_toNat]
    capHalfField _ h := by simp [IxMeta.thashStr] at h
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.thashStr] at h
    hash? _ h := by simp [IxMeta.thashStr] at h
    hashStr? kf hkf := by
      simp only [IxMeta.thashStr, Option.some.injEq] at hkf
      subst hkf
      exact hasHashFindStr_of_thashStr V hN hc hv hsf hlkI hlkH hlkE hlkR hlkA hlkF hlkD hix
    rsv? rk hrk := by
      simp only [IxMeta.thashStr, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
          ix0 = e ▸ thashStrV c key N p hv hlkI hlkH hlkE hlkR hlkA hlkF hlkD →
          (∀ key' m o v, (ThashStr.strG c key).Rep m o v → (ix0.S key').Rep m o (ix0.tv key' v)) ∧
          (∀ m o, ix0.blk m o = match rdP m o (ThashStr.strG c key).bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ (ThashStr.strG c key).blkW m o w) ∧
          ix0.on = (ThashStr.strG c key).parFields ∧ ix0.wn = (ThashStr.strG c key).wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hRBack, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .thash (ThashStr.strG c key) hc hv hlkAM hlkRel ops.hcnt hR hRBack hroom hblk hauxW hon hwn }

/-- Build `IxProof` for any non-unique string-keyed chained `Thash` index with metadata
`IxMeta.thashStrNu (ThashStr.strG c key false)`. -/
def ixProof_thashStrNu {k : Fin V.ni} {c : FieldCtx} {key : Ident} {N : Nat}
    (hN : V.NamesOk) (hc : V.ixc k = c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : (ThashStr.strG c key false).Valid)
    (hlkI : lookupFun p (c.fn "InsertMaybe") = .ok (Thash.insertMaybeNuStrDef c key))
    (hlkH : lookupFun p (c.fn "Hash") = .ok (Thash.hashStrDef c))
    (hlkR : lookupFun p (c.fn "Reserve") = .ok (Thash.reserveDef c))
    (hlkA : lookupFun p (c.fn "AbsReserve") = .ok (Thash.absReserveDef c))
    (hlkAM : lookupFun p (c.fn "AbsReserveMaybe") = .ok (Thash.absReserveMaybeDef c))
    (hlkRel : lookupFun p (c.fn "Release") = .ok (Thash.releaseDef c))
    (hlkD : lookupFun p (c.fn "Remove") = .ok (Thash.removeDef c))
    (hix : V.ix k = hc ▸ thashStrNuV c key N p hv hlkI hlkH hlkR hlkA hlkD) :
    IxProof V k (IxMeta.thashStrNu (ThashStr.strG c key false)) :=
  let ops := ixOps_thashStrNu V hN hc hv hlkI hlkH hlkR hlkA hlkD hix
  have hR : ∀ key' m o v, ((V.ix k).S key').Rep m o ((V.ix k).tv key' v) → (ThashStr.strG c key false).Rep m o v := by
    intro key' m o v hr
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
        ix0 = e ▸ thashStrNuV c key N p hv hlkI hlkH hlkR hlkA hlkD →
        (ix0.S key').Rep m o (ix0.tv key' v) → (ThashStr.strG c key false).Rep m o v := by
      intro c0 ix0 e hix' hr'; subst e; subst hix'; exact hr'
    exact haux hc hix hr
  have hroom : ∀ m o, (V.ix k).room m o = match rdP m o (ThashStr.strG c key false).bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
    intro m o
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
        ix0 = e ▸ thashStrNuV c key N p hv hlkI hlkH hlkR hlkA hlkD →
        ix0.room m o = match rdP m o (ThashStr.strG c key false).bN with | some (.u32 nb) => nb.toNat | _ => 0 := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.thashStrNu] at h
    capField f hf key' m o v hr := by
      simp only [IxMeta.thashStrNu, Option.some.injEq, IxCapCfg.field.injEq] at hf
      subst hf
      obtain ⟨nb, _, hbN, -⟩ := hR key' m o v hr
      rw [hroom, hbN]; simp only [UInt32.ofNat_toNat]
    capHalfField _ h := by simp [IxMeta.thashStrNu] at h
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.thashStrNu] at h
    hash? _ h := by simp [IxMeta.thashStrNu] at h
    hashStr? _ h := by simp [IxMeta.thashStrNu] at h
    rsv? rk hrk := by
      simp only [IxMeta.thashStrNu, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = c),
          ix0 = e ▸ thashStrNuV c key N p hv hlkI hlkH hlkR hlkA hlkD →
          (∀ key' m o v, (ThashStr.strG c key false).Rep m o v → (ix0.S key').Rep m o (ix0.tv key' v)) ∧
          (∀ m o, ix0.blk m o = match rdP m o (ThashStr.strG c key false).bE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ (ThashStr.strG c key false).blkW m o w) ∧
          ix0.on = (ThashStr.strG c key false).parFields ∧ ix0.wn = (ThashStr.strG c key false).wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hRBack, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .thash (ThashStr.strG c key false) hc hv hlkAM hlkRel ops.hcnt hR hRBack hroom hblk hauxW hon hwn }

/-- Build `IxProof` for any `Bheap` index with metadata `IxMeta.bheap t`. -/
def ixProof_bheap {k : Fin V.ni} {t : BheapC.Bh} (hN : V.NamesOk) (hc : V.ixc k = t.c)
    (hgl : ownGlobOk V (V.ixc k) (V.own k) = true)
    (hv : t.Valid)
    (hkz : RbtreeC.decKey t.kt (some (zval t.kt)) = some 0)
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkAM : lookupFun p (t.c.fn "AbsReserveMaybe") = .ok (Bheap.absReserveMaybeDef t.c))
    (hlkRel : lookupFun p (t.c.fn "Release") = .ok (Bheap.releaseDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    (hlkD : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    (hlkM : lookupFun p (t.c.fn "Remove") = .ok (Bheap.removeDef t.c))
    (hix : V.ix k = hc ▸ bheapV t p hv hkz hlkI hlkR hlkU hlkD hlkM) :
    IxProof V k (IxMeta.bheap t) :=
  let ops := ixOps_bheap V hN hc hv hkz hlkI hlkR hlkU hlkD hlkM hix
  have hrf : (V.ix k).roomF = some t.mX := by
    have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
        ix0 = e ▸ bheapV t p hv hkz hlkI hlkR hlkU hlkD hlkM → ix0.roomF = some t.mX := by
      intro c0 ix0 e hix'; subst e; subst hix'; rfl
    exact haux hc hix
  { hgl := hgl
    ops := ops
    hinsOp := rfl
    hinsRet := rfl
    hcntF := rfl
    capConst _ h := by simp [IxMeta.bheap] at h
    capField f hf key m o v hr := by
      simp only [IxMeta.bheap, Option.some.injEq, IxCapCfg.field.injEq] at hf
      subst hf
      exact (V.ix k).roomRead key m o v t.mX hrf hr
    capHalfField _ h := by simp [IxMeta.bheap] at h
    first? h := by cases h
    next? h := by cases h
    rbtree? _ h := by simp [IxMeta.bheap] at h
    hash? _ h := by simp [IxMeta.bheap] at h
    hashStr? _ h := by simp [IxMeta.bheap] at h
    rsv? rk hrk := by
      simp only [IxMeta.bheap, Option.some.injEq] at hrk
      subst hrk
      have haux : ∀ {c0 : FieldCtx} {ix0 : VIx p c0} (e : c0 = t.c),
          ix0 = e ▸ bheapV t p hv hkz hlkI hlkR hlkU hlkD hlkM →
          (∀ key m o v, (ix0.S key).Rep m o (ix0.tv key v) → t.Rep m o v) ∧
          (∀ key m o v, t.Rep m o v → (ix0.S key).Rep m o (ix0.tv key v)) ∧
          (∀ m o, ix0.room m o = match rdP m o t.mX with | some (.u32 mx) => mx.toNat | _ => 0) ∧
          (∀ m o, ix0.blk m o = match rdP m o t.eE with | some (.ptr ⟨.blk b, []⟩) => some b | _ => none) ∧
          (∀ m o w, ix0.aux m o w ↔ t.blkW m o w) ∧
          ix0.on = t.parFields ∧ ix0.wn = t.wFields := by
        intro c0 ix0 e hix'; subst e; subst hix'
        exact ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl, rfl, rfl⟩
      obtain ⟨hR, hRBack, hroom, hblk, hauxW, hon, hwn⟩ := haux hc hix
      exact .bheap t hc hv hlkAM hlkRel ops.hcnt hR hRBack hroom hblk hauxW hon hwn }

/-- **Unified trap-free `Iface` theorem for all 25 operations of the generic store**,
lifted along any `ExtOf (storeProg V cfg) q` (so compiled VLang/app code can be
linked on top of `storeProg V cfg`). Directly supplies the `Or.inl` (trap-free)
branch of `VLang.Compile.Iface.opSpec`. -/
theorem op_shim_callAt {q : Program} (pr : StoreProofs V cfg)
    (hE : ExtOf (storeProg V cfg) q) (instV : Value)
    (op : GOp V cfg) (vs : List (GVal V.np)) (s : WfState V) (m : Mem) (d : Nat)
    (hA : GAbs V m s.1)
    (hpre : pre V cfg s.view op vs = true) :
    ∃ m', callAt q (d + storeK V) m (op.shimName V cfg) (instV :: vs.map GVal.toAbi) =
        .ok (m', (run V cfg s op vs).2.map GVal.toAbi) ∧
      GAbs V m' (run V cfg s op vs).1.1 ∧
      gResOk (op.res V cfg) (run V cfg s op vs).2 := by
  have hE0 : ExtOf p q := extOf_trans (extOf_withShims p (allShims V cfg)) hE
  have hK5 : 5 ≤ storeK V := storeK_ge_5 V
  simp only [WfState.view] at hpre
  simp only [run, hpre, dite_true]
  cases op with
  | poolAllocMaybe t =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        obtain ⟨hz, hlkM⟩ := pr.poolAlloc t hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .poolAllocMaybe t)
          (by simp [GOp.shim?, hok]; rfl)
        obtain ⟨m', hc, hA'⟩ := poolAllocMaybe_shim_callAt V hE0 pr.hN pr.hZ hA hlkM hlkS hz
          hpre1 (instV := instV) (d + (storeK V - 1))
        rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
        simp only [runRaw, hp, hAbi, List.map_nil, List.append_nil, Option.map_some,
          GVal.toAbi, GOp.res, gResOk]
        exact ⟨m', hc, hA', rfl, trivial⟩
  | poolDelete t =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons v tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hh : parseHandleVal t v with
          | none => simp [hp, hh] at hpre1
          | some mb =>
            simp only [hp, hh] at hpre1
            have hAbi := parseOwnArg_toAbi V hp
            have hvAbi := parseHandleVal_toAbi hh
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .poolDelete t)
              (by simp [GOp.shim?, hok]; rfl)
            simp only [runRaw, hp, hh, hAbi, List.map_cons, List.map_nil, hvAbi, Option.map_none,
              GOp.res, gResOk]
            cases hpd : pr.poolDel t hok with
            | withUnxref hflat hn hz elem xs hlkU hlkD hxs hvs =>
              obtain ⟨m', hc, hA'⟩ := poolDelete_shim_callAt V hE0 pr.hN pr.hZ hA hflat hn hz
                hlkU hlkD hlkS hxs hvs hpre1 (d + (storeK V - 2))
              rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
              exact ⟨m', hc, hA', trivial⟩
            | noUnxref hflat hn hz hlkD =>
              obtain ⟨m', hc, hA'⟩ := poolDelete_noUnxref_shim_callAt V hE0 pr.hN pr.hZ hA hflat hn hz
                hlkD hlkS hpre1 (d + (storeK V - 1))
              rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
              exact ⟨m', hc, hA', trivial⟩
  | poolReserve t =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (V.poolOwn t) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre1
          | some n =>
            simp only [hp, hn] at hpre1
            have hAbi := parseOwnArg_toAbi V hp
            have hvn := parseNatVal_toAbi hn
            obtain ⟨hnx, hz, hlkR⟩ := pr.poolRsv t hok
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .poolReserve t)
              (by simp [GOp.shim?, hok]; rfl)
            obtain ⟨m', hc, hA'⟩ := poolReserve_shim_callAt V hE0 pr.hN pr.hZ hA hnx hz hlkR hlkS
              hpre1 (instV := instV) (d + (storeK V - 1))
            rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
            have hlt64 : (poolReserve_run V t s.1 oa n).2 < 2 ^ 64 := by
              unfold poolReserve_pre at hpre1
              cases hpo : ownObj V (V.poolOwn t) oa with
              | none => simp [hpo] at hpre1
              | some po =>
                simp only [hpo, Bool.and_eq_true, decide_eq_true_eq] at hpre1
                simp only [poolReserve_run, hpo]
                have hle := poolReserveSim_le s.1.al (V.pool t).elem n s.1.ah s.1.next
                omega
            simp only [hAbi, List.map_cons, List.map_nil, hvn]
            simp only [runRaw, hp, hn, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m', hc, hA', rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | fieldGet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [pre, hfld] at hpre
    cases hp : parseOwnArg tgt vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre
      | nil =>
        simp only [hp] at hpre
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .fieldGet i) (by simp [GOp.shim?, hfld]; rfl)
        simp only [GOp.shimName, hfld] at hlkS ⊢
        have hc := fieldGet_shim_callAt V hA hlkS hpre (instV := instV) (d + storeK V)
        have hspec := fieldGet_spec_holds V tgt f ft s.1 oa hpre
        obtain ⟨_, o, _, hdec⟩ := hspec
        obtain ⟨hFvAbi, hFvTy, hFvOk⟩ := decFieldVal_toGVal hdec
        simp only [runRaw, hfld, hp, Option.map_some, hAbi, hFvAbi, GOp.res, gResOk]
        exact ⟨m, hc, hA, hFvTy, hFvOk⟩
  | fieldSet i =>
    rcases hfld : cfg.getField i with ⟨tgt, f, ft⟩
    simp only [pre, hfld] at hpre
    cases hp : parseOwnArg tgt vs with
    | none => simp [hp] at hpre
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre
      | cons gv tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre
        | nil =>
          cases hfv : gv.toFVal ft with
          | none => simp [hp, hfv] at hpre
          | some fv =>
            simp only [hp, hfv] at hpre
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_cons, List.map_nil, gVal_toFVal_toAbi hfv] at hAbi
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .fieldSet i) (by simp [GOp.shim?, hfld]; rfl)
            simp only [GOp.shimName, hfld] at hlkS ⊢
            obtain ⟨m', hc, hA'⟩ := fieldSet_shim_callAt V pr.hN pr.hkn hA hlkS hpre
              (instV := instV) (d + storeK V)
            simp only [runRaw, hfld, hp, hfv, hAbi, Option.map_none, GOp.res, gResOk]
            exact ⟨m', hc, hA', trivial⟩
  | strClear i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | cons _ _ => simp at hpre
      | nil =>
        cases hh : parseHandleVal t vb with
        | none => simp [hh] at hpre
        | some mb =>
          simp only [hh] at hpre
          have hsp : StrProof V t f N := by have h0 := pr.str i; rw [hsf] at h0; exact h0
          have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .strClear i) (by simp [GOp.shim?, hsf]; rfl)
          simp only [GOp.shimName, hsf] at hlkS ⊢
          obtain ⟨m', hc, hA'⟩ := strClear_shim_callAt V hsp hE0 pr.hN hA hlkS hpre
            (instV := instV) (d + (storeK V - 1))
          rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
          simp only [runRaw, hsf, hh, List.map_cons, List.map_nil, parseHandleVal_toAbi hh,
            Option.map_none, GOp.res, gResOk]
          exact ⟨m', hc, hA', trivial⟩
  | strPush i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | nil => simp at hpre
      | cons vc tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hh : parseHandleVal t vb with
          | none => simp [hh] at hpre
          | some mb =>
            cases hc0 : parseNatVal vc with
            | none => simp [hh, hc0] at hpre
            | some c =>
              simp only [hh, hc0] at hpre
              have hsp : StrProof V t f N := by have h0 := pr.str i; rw [hsf] at h0; exact h0
              have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .strPush i) (by simp [GOp.shim?, hsf]; rfl)
              simp only [GOp.shimName, hsf] at hlkS ⊢
              obtain ⟨m', hc, hA'⟩ := strPush_shim_callAt V hsp hE0 pr.hN hA hlkS hpre
                (instV := instV) (d + (storeK V - 1))
              rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
              simp only [runRaw, hsf, hh, hc0, List.map_cons, List.map_nil, parseHandleVal_toAbi hh,
                parseNatVal_toAbi hc0, Option.map_none, GOp.res, gResOk]
              exact ⟨m', hc, hA', trivial⟩
  | strLen i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | cons _ _ => simp at hpre
      | nil =>
        cases hh : parseHandleVal t vb with
        | none => simp [hh] at hpre
        | some mb =>
          simp only [hh] at hpre
          have hsp : StrProof V t f N := by have h0 := pr.str i; rw [hsf] at h0; exact h0
          have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .strLen i) (by simp [GOp.shim?, hsf]; rfl)
          simp only [GOp.shimName, hsf] at hlkS ⊢
          have hc := strLen_shim_callAt V hsp hA hlkS hpre (instV := instV) (d + storeK V)
          have hlt64 : strLen_run V f s.1 mb < 2 ^ 64 := by
            cases mb with
            | none => simp [strLen_pre] at hpre
            | some b =>
              simp only [strLen_pre, List.contains_eq_mem, decide_eq_true_eq] at hpre
              have ⟨_, hle⟩ := str_cnt_read hA.1 hpre hsp.hsf
              simp only [strLen_run]; have := hsp.hN256; omega
          simp only [List.map_cons, List.map_nil, parseHandleVal_toAbi hh]
          simp only [runRaw, hsf, hh, Option.map_some, GVal.toAbi, GOp.res, gResOk]
          exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | strGetByte i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons vb tl =>
      cases tl with
      | nil => simp at hpre
      | cons vi tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hh : parseHandleVal t vb with
          | none => simp [hh] at hpre
          | some mb =>
            cases hi : parseNatVal vi with
            | none => simp [hh, hi] at hpre
            | some idx =>
              simp only [hh, hi] at hpre
              have hsp : StrProof V t f N := by have h0 := pr.str i; rw [hsf] at h0; exact h0
              have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .strGetByte i) (by simp [GOp.shim?, hsf]; rfl)
              simp only [GOp.shimName, hsf] at hlkS ⊢
              have hc := strGetByte_shim_callAt V hsp hA hlkS hpre (instV := instV) (d + storeK V)
              have hlt64 : strGetByte_run V f s.1 mb idx < 2 ^ 64 := by
                cases mb with
                | none => simp [strGetByte_run]
                | some b =>
                  simp only [strGetByte_run]
                  have := ((s.1.db.sval (.row b) f).getD idx 0).toNat_lt; omega
              simp only [List.map_cons, List.map_nil, parseHandleVal_toAbi hh, parseNatVal_toAbi hi]
              simp only [runRaw, hsf, hh, hi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
              exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | strEq i =>
    rcases hsf : cfg.getStrField i with ⟨t, f, N⟩
    simp only [pre, hsf] at hpre
    cases vs with
    | nil => simp at hpre
    | cons va tl =>
      cases tl with
      | nil => simp at hpre
      | cons vb tl2 =>
        cases tl2 with
        | cons _ _ => simp at hpre
        | nil =>
          cases hha : parseHandleVal t va with
          | none => simp [hha] at hpre
          | some ma =>
            cases hhb : parseHandleVal t vb with
            | none => simp [hha, hhb] at hpre
            | some mb =>
              simp only [hha, hhb] at hpre
              have hsp : StrProof V t f N := by have h0 := pr.str i; rw [hsf] at h0; exact h0
              have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .strEq i) (by simp [GOp.shim?, hsf]; rfl)
              simp only [GOp.shimName, hsf] at hlkS ⊢
              have hc := strEq_shim_callAt V hsp hA hlkS hpre (instV := instV) (d + storeK V)
              simp only [List.map_cons, List.map_nil, parseHandleVal_toAbi hha, parseHandleVal_toAbi hhb]
              simp only [runRaw, hsf, hha, hhb, Option.map_some, GVal.toAbi, GOp.res, gResOk]
              exact ⟨m, hc, hA, rfl, trivial⟩
  | aryReserveMaybe ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vn tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hn : parseNatVal vn with
          | none => simp [hp, hn] at hpre1
          | some n =>
            simp only [hp, hn] at hpre1
            have hvn := parseNatVal_toAbi hn
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_cons, List.map_nil, hvn] at hAbi
            have ap := pr.ary ai hok
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryReserveMaybe ai)
              (by simp [GOp.shim?, hok]; rfl)
            obtain ⟨m', hc, hA'⟩ := aryReserveMaybe_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkAM hlkS
              ap.hz hpre1 (instV := instV) (d + (storeK V - 1))
            rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
            simp only [runRaw, hp, hn, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m', hc, hA', rfl, trivial⟩
  | aryAllocRoom ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ap := pr.ary ai hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryAllocRoom ai)
          (by simp [GOp.shim?, hok]; rfl)
        obtain ⟨m', hc, hA'⟩ := aryAllocRoom_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkN ap.hlkA
          ap.hlkR ap.hlkAR hlkS ap.hz hpre1 (instV := instV) (d + (storeK V - 3))
        rw [show d + (storeK V - 3) + 3 = d + storeK V by omega] at hc
        have hlt64 : (aryAllocRoom_run V ai s.1 oa).2 < 2 ^ 64 := by
          unfold aryAllocRoom_pre at hpre1
          unfold aryAllocRoom_run
          cases ho : ownObj V (taryOwn V ai) oa with
          | none => simp [ho] at hpre1
          | some o =>
            simp only [ho, Bool.and_eq_true, decide_eq_true_eq] at hpre1
            dsimp only; omega
        simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
        exact ⟨m', hc, hA', rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | aryN ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ap := pr.ary ai hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryN ai)
          (by simp [GOp.shim?, hok]; rfl)
        have hc := aryN_shim_callAt V hE0 hA ap.hgl ap.hlkN hlkS hpre1
          (instV := instV) (d + (storeK V - 1))
        rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
        have hlt64 : aryN_run V ai s.1 oa < 2 ^ 64 := by
          unfold aryN_pre at hpre1; unfold aryN_run
          cases ho : ownObj V (taryOwn V ai) oa with
          | none => simp [ho] at hpre1
          | some o =>
            simp only [ho, isOwnerB_iff] at hpre1
            obtain ⟨⟨F, hAF⟩, -, -, -, -⟩ := hA
            have hRep := hAF.ary (taryCtx V ai) (taryOwn V ai) (tary_mem V ai) o hpre1
            have := hRep.le; have := hRep.bound; dsimp only; omega
        simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
        exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | aryGetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [pre, hfld, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vi tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hi : parseNatVal vi with
          | none => simp [hp, hi] at hpre1
          | some idx =>
            simp only [hp, hi] at hpre1
            have hvi := parseNatVal_toAbi hi
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_cons, List.map_nil, hvi] at hAbi
            have ap := pr.ary ai hok
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryGetField i)
              (by simp [GOp.shim?, hfld, hok]; rfl)
            simp only [GOp.shimName, hfld] at hlkS ⊢
            have hc := aryGetField_shim_callAt V hE0 hA ap.hgl ap.hlkQF hlkS hpre1
              (instV := instV) (d + (storeK V - 1))
            rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
            have hspec := aryGetField_spec_holds V ai f stT s.1 hpre1
            obtain ⟨_, _, _, _, _, _, _, hdec⟩ := hspec
            obtain ⟨hFvAbi, hFvTy, hFvOk⟩ := decFieldVal_toGVal hdec
            simp only [runRaw, hfld, hp, hi, hAbi, Option.map_some, hFvAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, hFvTy, hFvOk⟩
  | arySetField i =>
    rcases hfld : cfg.getAryField i with ⟨ai, f, stT⟩
    simp only [pre, hfld, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vi tl1 =>
        cases tl1 with
        | nil => simp [hp] at hpre1
        | cons gv tl2 =>
          cases tl2 with
          | cons _ _ => simp [hp] at hpre1
          | nil =>
            cases hi : parseNatVal vi with
            | none => simp [hp, hi] at hpre1
            | some idx =>
              cases hfv : gv.toFVal (.scalar stT) with
              | none => simp [hp, hi, hfv] at hpre1
              | some fv =>
                simp only [hp, hi, hfv] at hpre1
                have hvi := parseNatVal_toAbi hi
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvi, gVal_toFVal_toAbi hfv] at hAbi
                have ap := pr.ary ai hok
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .arySetField i)
                  (by simp [GOp.shim?, hfld, hok]; rfl)
                simp only [GOp.shimName, hfld] at hlkS ⊢
                obtain ⟨m', hc, hA'⟩ := arySetField_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkQF hlkS
                  ap.hz hpre1 (instV := instV) (d + (storeK V - 1))
                rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
                simp only [runRaw, hfld, hp, hi, hfv, hAbi, Option.map_none, GOp.res, gResOk]
                exact ⟨m', hc, hA', trivial⟩
  | aryRemoveLast ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ap := pr.ary ai hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryRemoveLast ai)
          (by simp [GOp.shim?, hok]; rfl)
        obtain ⟨m', hc, hA'⟩ := aryRemoveLast_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkRL hlkS
          hpre1 (instV := instV) (d + (storeK V - 1))
        rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
        simp only [runRaw, hp, hAbi, Option.map_none, GOp.res, gResOk]
        exact ⟨m', hc, hA', trivial⟩
  | aryRemoveAll ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ap := pr.ary ai hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryRemoveAll ai)
          (by simp [GOp.shim?, hok]; rfl)
        obtain ⟨m', hc, hA'⟩ := aryRemoveAll_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkRA hlkS
          hpre1 (instV := instV) (d + (storeK V - 1))
        rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
        simp only [runRaw, hp, hAbi, Option.map_none, GOp.res, gResOk]
        exact ⟨m', hc, hA', trivial⟩
  | aryRelease ai =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hok, hpre1⟩ := hpre
    cases hp : parseOwnArg (taryOwn V ai) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ap := pr.ary ai hok
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .aryRelease ai)
          (by simp [GOp.shim?, hok]; rfl)
        obtain ⟨m', hc, hA'⟩ := aryRelease_shim_callAt V hE0 pr.hN hA ap.hgl ap.hlkRel hlkS
          hpre1 (instV := instV) (d + (storeK V - 1))
        rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
        simp only [runRaw, hp, hAbi, Option.map_none, GOp.res, gResOk]
        exact ⟨m', hc, hA', trivial⟩
  | ixInsert k =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hmSome, hpre1⟩ := hpre
    obtain ⟨im, hm⟩ := Option.isSome_iff_exists.mp hmSome
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hp, hb] at hpre1
          | some mb =>
            simp only [hp, hb] at hpre1
            have hvb := parseHandleVal_toAbi hb
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_cons, List.map_nil, hvb] at hAbi
            have ip := pr.ix k im hm
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixInsert k)
              (by simp [GOp.shim?, hm]; rfl)
            rw [← ip.hinsOp, ← ip.hinsRet] at hlkS
            have hKins := storeK_ge_kIns V k
            obtain ⟨m', hc, hA'⟩ := ixInsert_shim_callAt V ip.ops hE0 pr.hN hA ip.hgl hlkS hpre1
              (instV := instV) (d + (storeK V - ((V.ix k).kIns + 1)))
            rw [show d + (storeK V - ((V.ix k).kIns + 1)) + (V.ix k).kIns + 1 = d + storeK V by omega] at hc
            simp only [runRaw, hp, hb, hAbi, Option.map_none, GOp.res, gResOk]
            exact ⟨m', hc, hA', trivial⟩
  | ixRemove k =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hmSome, hpre1⟩ := hpre
    obtain ⟨im, hm⟩ := Option.isSome_iff_exists.mp hmSome
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | nil => simp [hp] at hpre1
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hp, hb] at hpre1
          | some mb =>
            simp only [hp, hb] at hpre1
            have hvb := parseHandleVal_toAbi hb
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_cons, List.map_nil, hvb] at hAbi
            have ip := pr.ix k im hm
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixRemove k)
              (by simp [GOp.shim?, hm]; rfl)
            have hKrem := storeK_ge_kRem V k
            obtain ⟨m', hc, hA'⟩ := ixRemove_shim_callAt V ip.ops hE0 pr.hN hA ip.hgl hlkS hpre1
              (instV := instV) (d + (storeK V - ((V.ix k).kRem + 1)))
            rw [show d + (storeK V - ((V.ix k).kRem + 1)) + (V.ix k).kRem + 1 = d + storeK V by omega] at hc
            simp only [runRaw, hp, hb, hAbi, Option.map_none, GOp.res, gResOk]
            exact ⟨m', hc, hA', trivial⟩
  | ixN k =>
    simp only [pre, Bool.and_eq_true] at hpre
    obtain ⟨hmSome, hpre1⟩ := hpre
    obtain ⟨im, hm⟩ := Option.isSome_iff_exists.mp hmSome
    cases hp : parseOwnArg (V.own k) vs with
    | none => simp [hp] at hpre1
    | some r =>
      obtain ⟨oa, rest⟩ := r
      cases rest with
      | cons _ _ => simp [hp] at hpre1
      | nil =>
        simp only [hp] at hpre1
        have hAbi := parseOwnArg_toAbi V hp
        simp only [List.map_nil, List.append_nil] at hAbi
        have ip := pr.ix k im hm
        have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixN k)
          (by simp [GOp.shim?, hm]; rfl)
        rw [← ip.hcntF] at hlkS
        have hc := ixN_shim_callAt V hA ip.ops.hcnt hlkS hpre1 (instV := instV) (d + storeK V)
        have hlt64 : ixN_run V k s.1 oa < 2 ^ 64 := by
          unfold ixN_pre at hpre1; unfold ixN_run
          cases ho : ownObj V (V.own k) oa with
          | none => simp [ho] at hpre1
          | some o => simp only [ho, Bool.and_eq_true, decide_eq_true_eq] at hpre1; dsimp only; omega
        simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
        exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | ixCap k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      obtain ⟨hcapSome, hpre1⟩ := hpre
      obtain ⟨srcMeta, hsrc⟩ := Option.isSome_iff_exists.mp hcapSome
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre1
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          simp only [hp] at hpre1
          have hAbi := parseOwnArg_toAbi V hp
          simp only [List.map_nil, List.append_nil] at hAbi
          have ip := pr.ix k im hm
          have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixCap k)
            (by simp [GOp.shim?, hm, hsrc]; rfl)
          have hlt64 : ixCap_run V k s.1 oa < 2 ^ 64 := by
            unfold ixCap_pre at hpre1; unfold ixCap_run
            cases ho : ownObj V (V.own k) oa with
            | none => simp [ho] at hpre1
            | some o => simp only [ho, Bool.and_eq_true, decide_eq_true_eq] at hpre1; dsimp only; omega
          cases srcMeta with
          | const c =>
            rw [ixCapShimOfMeta_eq_const V cfg k c (ip.capConst c hsrc)] at hlkS
            have hc := ixCap_shim_callAt V (.const c (ip.capConst c hsrc)) hA hlkS hpre1
              (instV := instV) (d + storeK V)
            simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
          | field f =>
            rw [ixCapShimOfMeta_eq_field V cfg k f (ip.capField f hsrc)] at hlkS
            have hc := ixCap_shim_callAt V (.field f (ip.capField f hsrc)) hA hlkS hpre1
              (instV := instV) (d + storeK V)
            simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
          | halfField f =>
            rw [ixCapShimOfMeta_eq_halfField V cfg k f (ip.capHalfField f hsrc)] at hlkS
            have hc := ixCap_shim_callAt V (.halfField f (ip.capHalfField f hsrc)) hA hlkS hpre1
              (instV := instV) (d + storeK V)
            simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, rfl, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt64⟩
  | ixFirst k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      obtain ⟨hfirst, hpre1⟩ := hpre
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre1
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          simp only [hp] at hpre1
          have hAbi := parseOwnArg_toAbi V hp
          simp only [List.map_nil, List.append_nil] at hAbi
          have ip := pr.ix k im hm
          obtain ⟨hf, hdk⟩ := ip.first? hfirst
          have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixFirst k)
            (by simp [GOp.shim?, hm, hfirst]; rfl)
          have hc := ixFirst_shim_callAt V hf hE0 hA ip.hgl hlkS hpre1
            (instV := instV) (d + (storeK V - (hf.dFirst + 1)))
          rw [show d + (storeK V - (hf.dFirst + 1)) + hf.dFirst + 1 = d + storeK V by omega] at hc
          simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
          exact ⟨m, hc, hA, rfl, trivial⟩
  | ixNext k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      obtain ⟨hnext, hpre1⟩ := hpre
      cases vs with
      | nil => simp at hpre1
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp at hpre1
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hb] at hpre1
          | some mb =>
            simp only [hb] at hpre1
            have hvb := parseHandleVal_toAbi hb
            have ip := pr.ix k im hm
            obtain ⟨hn, hdk⟩ := ip.next? hnext
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixNext k)
              (by simp [GOp.shim?, hm, hnext]; rfl)
            have hc := ixNext_shim_callAt V hn hE0 hA hlkS hpre1
              (instV := instV) (d + (storeK V - (hn.dNext + 1)))
            rw [show d + (storeK V - (hn.dNext + 1)) + hn.dNext + 1 = d + storeK V by omega] at hc
            simp only [List.map_cons, List.map_nil, hvb]
            simp only [runRaw, hb, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, rfl, trivial⟩
  | rbLast k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      obtain ⟨hrbSome, hpre1⟩ := hpre
      obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp hrbSome
      cases hp : parseOwnArg (V.own k) vs with
      | none => simp [hp] at hpre1
      | some r =>
        obtain ⟨oa, rest⟩ := r
        cases rest with
        | cons _ _ => simp [hp] at hpre1
        | nil =>
          simp only [hp] at hpre1
          have hAbi := parseOwnArg_toAbi V hp
          simp only [List.map_nil, List.append_nil] at hAbi
          have ip := pr.ix k im hm
          obtain ⟨rb, _⟩ := ip.rbtree? kt hkt
          have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .rbLast k)
            (by simp [GOp.shim?, hm, hrbSome]; rfl)
          have hc := rbLast_shim_callAt V rb hE0 pr.hN hA ip.hgl hlkS hpre1
            (instV := instV) (d + (storeK V - 1))
          rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
          simp only [runRaw, hp, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
          exact ⟨m, hc, hA, rfl, trivial⟩
  | rbPrev k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm, Bool.and_eq_true] at hpre
      obtain ⟨hrbSome, hpre1⟩ := hpre
      obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp hrbSome
      cases vs with
      | nil => simp at hpre1
      | cons vb tl =>
        cases tl with
        | cons _ _ => simp at hpre1
        | nil =>
          cases hb : parseHandleVal (V.elem k) vb with
          | none => simp [hb] at hpre1
          | some mb =>
            simp only [hb] at hpre1
            have hvb := parseHandleVal_toAbi hb
            have ip := pr.ix k im hm
            obtain ⟨rb, _⟩ := ip.rbtree? kt hkt
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .rbPrev k)
              (by simp [GOp.shim?, hm, hrbSome]; rfl)
            have hc := rbPrev_shim_callAt V rb hE0 pr.hN hA hlkS hpre1
              (instV := instV) (d + (storeK V - 1))
            rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
            simp only [List.map_cons, List.map_nil, hvb]
            simp only [runRaw, hb, Option.map_some, GVal.toAbi, GOp.res, gResOk]
            exact ⟨m, hc, hA, rfl, trivial⟩
  | rbFind k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                have hvk := parseNatVal_toAbi hk
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvk] at hAbi
                have ip := pr.ix k im hm
                obtain ⟨rb, hktEq⟩ := ip.rbtree? kt hkt
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .rbFind k)
                  (by simp [GOp.shim?, hm, hkt]; rfl)
                rw [← hktEq] at hlkS hpre
                have hc := rbFind_shim_callAt V rb hE0 pr.hN hA ip.hgl hlkS hpre
                  (instV := instV) (d + (storeK V - 2))
                rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
                simp only [runRaw, hp, hk, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                exact ⟨m, hc, hA, rfl, trivial⟩
  | rbFirstGe k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                have hvk := parseNatVal_toAbi hk
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvk] at hAbi
                have ip := pr.ix k im hm
                obtain ⟨rb, hktEq⟩ := ip.rbtree? kt hkt
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .rbFirstGe k)
                  (by simp [GOp.shim?, hm, hkt]; rfl)
                rw [← hktEq] at hlkS hpre
                have hc := rbFirstGe_shim_callAt V rb hE0 pr.hN hA ip.hgl hlkS hpre
                  (instV := instV) (d + (storeK V - 2))
                rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
                simp only [runRaw, hp, hk, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                exact ⟨m, hc, hA, rfl, trivial⟩
  | rbLastLt k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.rbKeyTy with
      | none => simp [hkt] at hpre
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                have hvk := parseNatVal_toAbi hk
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvk] at hAbi
                have ip := pr.ix k im hm
                obtain ⟨rb, hktEq⟩ := ip.rbtree? kt hkt
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .rbLastLt k)
                  (by simp [GOp.shim?, hm, hkt]; rfl)
                rw [← hktEq] at hlkS hpre
                have hc := rbLastLt_shim_callAt V rb hE0 pr.hN hA ip.hgl hlkS hpre
                  (instV := instV) (d + (storeK V - 2))
                rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
                simp only [runRaw, hp, hk, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                exact ⟨m, hc, hA, rfl, trivial⟩
  | hashFind k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hkt : im.hashKeyTy with
      | some kt =>
        simp only [hkt] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vk tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hk : parseNatVal vk with
              | none => simp [hp, hk] at hpre
              | some key =>
                simp only [hp, hk] at hpre
                have hvk := parseNatVal_toAbi hk
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvk] at hAbi
                have ip := pr.ix k im hm
                obtain ⟨hh, hktEq⟩ := ip.hash? kt hkt
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .hashFind k)
                  (by simp [GOp.shim?, hm, hkt]; rfl)
                rw [← hktEq] at hlkS hpre
                have hc := hashFind_shim_callAt V hh hE0 hA ip.hgl hlkS hpre
                  (instV := instV) (d + (storeK V - 2))
                rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
                simp only [runRaw, hm, hkt, hp, hk, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                exact ⟨m, hc, hA, rfl, trivial⟩
      | none =>
        simp only [hkt] at hpre
        cases hsk : im.hashStrKey with
        | none => simp [hsk] at hpre
        | some kf =>
          simp only [hsk] at hpre
          cases hp : parseOwnArg (V.own k) vs with
          | none => simp [hp] at hpre
          | some r =>
            obtain ⟨oa, rest⟩ := r
            cases rest with
            | nil => simp [hp] at hpre
            | cons vk tl =>
              cases tl with
              | cons _ _ => simp [hp] at hpre
              | nil =>
                cases hk : parseHandleVal (V.elem k) vk with
                | none => simp [hp, hk] at hpre
                | some mkey =>
                  simp only [hp, hk] at hpre
                  have hvk := parseHandleVal_toAbi hk
                  have hAbi := parseOwnArg_toAbi V hp
                  simp only [List.map_cons, List.map_nil, hvk] at hAbi
                  have ip := pr.ix k im hm
                  have hh := ip.hashStr? kf hsk
                  have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .hashFind k)
                    (by simp [GOp.shim?, hm, hkt, hsk]; rfl)
                  have hc := hashFindStr_shim_callAt V hh hE0 hA ip.hgl hlkS hpre
                    (instV := instV) (d + (storeK V - 2))
                  rw [show d + (storeK V - 2) + 2 = d + storeK V by omega] at hc
                  simp only [runRaw, hm, hkt, hsk, hp, hk, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                  exact ⟨m, hc, hA, rfl, trivial⟩
  | ixReserveMaybe k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | nil => simp [hp] at hpre
          | cons vn tl =>
            cases tl with
            | cons _ _ => simp [hp] at hpre
            | nil =>
              cases hn : parseNatVal vn with
              | none => simp [hp, hn] at hpre
              | some n =>
                simp only [hp, hn] at hpre
                have hvn := parseNatVal_toAbi hn
                have hAbi := parseOwnArg_toAbi V hp
                simp only [List.map_cons, List.map_nil, hvn] at hAbi
                have ip := pr.ix k im hm
                have hrsv := ip.rsv? rk hr
                have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixReserveMaybe k)
                  (by simp [GOp.shim?, hm, hr]; rfl)
                obtain ⟨m', hc, hA'⟩ := ixReserveMaybe_shim_callAt V hrsv hE0 pr.hN hA ip.hgl hlkS hpre
                  (instV := instV) (d + (storeK V - 1))
                have hsk5 := storeK_ge_5 V
                rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
                simp only [runRaw, hm, hr, hp, hn, hAbi, Option.map_some, GVal.toAbi, GOp.res, gResOk]
                exact ⟨m', hc, hA', rfl, trivial⟩
  | ixRelease k =>
    simp only [pre] at hpre
    cases hm : cfg.ixMeta k with
    | none => simp [hm] at hpre
    | some im =>
      simp only [hm] at hpre
      cases hr : im.rsvKind with
      | none => simp [hr] at hpre
      | some rk =>
        simp only [hr] at hpre
        cases hp : parseOwnArg (V.own k) vs with
        | none => simp [hp] at hpre
        | some r =>
          obtain ⟨oa, rest⟩ := r
          cases rest with
          | cons _ _ => simp [hp] at hpre
          | nil =>
            simp only [hp] at hpre
            have hAbi := parseOwnArg_toAbi V hp
            simp only [List.map_nil, List.append_nil] at hAbi
            have ip := pr.ix k im hm
            have hrsv := ip.rsv? rk hr
            have hlkS := lookupFun_shim_of_ext V cfg pr.hnd hE (op := .ixRelease k)
              (by simp [GOp.shim?, hm, hr]; rfl)
            obtain ⟨m', hc, hA'⟩ := ixRelease_shim_callAt V hrsv hE0 pr.hN hA ip.hgl hlkS hpre
              (instV := instV) (d + (storeK V - 1))
            have hsk5 := storeK_ge_5 V
            rw [show d + (storeK V - 1) + 1 = d + storeK V by omega] at hc
            simp only [runRaw, hm, hr, hp, hAbi, Option.map_none, GOp.res, gResOk]
            exact ⟨m', hc, hA', trivial⟩

end StoreDefs

/-! ## 12. Kernel-checked store coverage (`storeCoverageOk`) -/

/-- Exposed pool names (`Owner.fld`) in `storeCfg` (`poolAllocOk = true`). -/
def exposedPools {p : Program} (V : VSch p) (cfg : StoreCfg V) : List String :=
  (List.finRange V.np).filterMap fun t =>
    if cfg.poolAllocOk t then some ((V.pool t).owner ++ "." ++ (V.pool t).fld) else none

/-- Exposed index names (`Owner.fld`) in `storeCfg` (`ixMeta.isSome`). -/
def exposedIxs {p : Program} (V : VSch p) (cfg : StoreCfg V) : List String :=
  (List.finRange V.ni).filterMap fun k =>
    if (cfg.ixMeta k).isSome then some ((V.ixc k).owner ++ "." ++ (V.ixc k).fld) else none

/-- Exposed `Tary` names (`Owner.fld`) in `storeCfg` (`aryOk = true`). -/
def exposedTarys {p : Program} (V : VSch p) (cfg : StoreCfg V) : List String :=
  (List.finRange V.tarys.length).filterMap fun ai =>
    if cfg.aryOk ai then some ((V.tarys[ai].1).owner ++ "." ++ (V.tarys[ai].1).fld) else none

private def tyAtSteps (ss : List StructDef) : Ty → List PathStep → Option Ty
  | ty, [] => some ty
  | .strct sn, .fld f :: rest =>
    match ss.find? (·.name == sn) with
    | some sd =>
      match sd.fields.find? (·.1 == f) with
      | some (_, ft) => tyAtSteps ss ft rest
      | none => none
    | none => none
  | .arr elemTy _, .idx _ :: rest => tyAtSteps ss elemTy rest
  | _, _ => none

/-- C struct name of the object addressed by `w : Own V.np`, read directly from
`p.globals` and `p.structs`. -/
def ownCtypeName {p : Program} (V : VSch p) : Own V.np → Option Ident
  | .root =>
    match p.globals.find? (·.name == V.g) with
    | some gd => match gd.ty with | .strct sn => some sn | _ => none
    | none => none
  | .rootInl a _ =>
    match p.globals.find? (·.name == V.g) with
    | some gd =>
      match tyAtSteps p.structs gd.ty [.fld a, .idx 0] with
      | some (.strct sn) => some sn
      | _ => none
    | none => none
  | .rootSub a fs =>
    match p.globals.find? (·.name == V.g) with
    | some gd =>
      match tyAtSteps p.structs gd.ty ((a :: fs).map PathStep.fld) with
      | some (.strct sn) => some sn
      | _ => none
    | none => none
  | .rows t => some (V.pool t).elem
  | .inl t a _ =>
    match tyAtSteps p.structs (.strct (V.pool t).elem) [.fld a, .idx 0] with
    | some (.strct sn) => some sn
    | _ => none
  | .sub t a fs =>
    match tyAtSteps p.structs (.strct (V.pool t).elem) ((a :: fs).map PathStep.fld) with
    | some (.strct sn) => some sn
    | _ => none

/-- Exposed non-container field names (`Ctype.fld`) in `storeCfg` and `view`:
1. `cfg.fields` (scalar and pool-row pointer fields across all `Own` targets),
2. `cfg.aryFields` (scalar leaf fields of exposed `Tary` elements),
3. `cfg.strFields` (`rpascal` `Smallstr` fields on pool rows),
4. structural sub-object container fields (`V.rootInls`, `V.rootSubs`, `V.inls`, `V.subs`)
   whose members are addressed through `Own`. -/
def exposedFields {p : Program} (V : VSch p) (cfg : StoreCfg V) : List String :=
  let flds := cfg.fields.filterMap fun (tgt, f, _) =>
    (ownCtypeName V tgt).map fun cn => cn ++ "." ++ f
  let aflds := cfg.aryFields.filterMap fun (ai, f, _) =>
    if cfg.aryOk ai then some ((V.tarys[ai].1).elem ++ "." ++ f) else none
  let sflds := cfg.strFields.map fun (t, f, _) =>
    (V.pool t).elem ++ "." ++ f
  let rInls := match ownCtypeName V .root with
    | some rn => V.rootInls.map fun (a, _) => rn ++ "." ++ a
    | none => []
  let rSubs := V.rootSubs.filterMap fun path =>
    match path.reverse with
    | [] => none
    | [f1] => (ownCtypeName V .root).map fun rn => rn ++ "." ++ f1
    | last :: prefRev =>
      match prefRev.reverse with
      | [] => none
      | a :: fs => (ownCtypeName V (.rootSub a fs)).map fun cn => cn ++ "." ++ last
  let pInls := (List.finRange V.np).flatMap fun t =>
    (V.inls t).map fun (a, _) => (V.pool t).elem ++ "." ++ a
  let pSubs := (List.finRange V.np).flatMap fun t =>
    (V.subs t).filterMap fun path =>
      match path.reverse with
      | [] => none
      | [f1] => some ((V.pool t).elem ++ "." ++ f1)
      | last :: prefRev =>
        match prefRev.reverse with
        | [] => none
        | a :: fs => (ownCtypeName V (.sub t a fs)).map fun cn => cn ++ "." ++ last
  flds ++ aflds ++ sflds ++ rInls ++ rSubs ++ pInls ++ pSubs

private def hasOwnerPrefix (owner nm : String) : Bool :=
  (owner ++ ".").toList.isPrefixOf nm.toList

private def noDupPairs : List (String × String) → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupPairs xs

/-- Decidable check that every declared pool, index, `Tary`, and non-container field is
either exposed in `storeCfg`/`view` or listed in `excl` (`(kind, name, reason)`) with a
non-empty reason (with `"ctype"` covering all fields of a never-stored ctype in one entry),
and that `excl` lists only valid, non-exposed items with no duplicates or double exclusions. -/
def storeCoverageOk {p : Program} (V : VSch p) (cfg : StoreCfg V)
    (declPools declIxs declTarys declFields : List String)
    (excl : List (String × String × String)) : Bool :=
  let ep := exposedPools V cfg
  let ei := exposedIxs V cfg
  let et := exposedTarys V cfg
  let ef := exposedFields V cfg
  let isExcl (cat nm : String) : Bool :=
    excl.any fun (c, n, r) => c == cat && n == nm && !r.isEmpty
  let isCtypeExclFor (nm : String) : Bool :=
    excl.any fun (c, n, r) => c == "ctype" && !r.isEmpty && hasOwnerPrefix n nm
  let covered (cat : String) (decl exp : List String) : Bool :=
    decl.all fun nm => exp.contains nm || isExcl cat nm
  let fieldsCovered : Bool :=
    declFields.all fun nm =>
      ef.contains nm || isExcl "field" nm || isCtypeExclFor nm
  let exclValid : Bool :=
    excl.all fun (c, n, r) =>
      !r.isEmpty &&
      match c with
      | "pool"  => declPools.contains n && !ep.contains n
      | "ix"    => declIxs.contains n && !ei.contains n
      | "tary"  => declTarys.contains n && !et.contains n
      | "field" =>
        declFields.contains n && !ef.contains n && !isCtypeExclFor n
      | "ctype" =>
        declFields.any (fun nm => hasOwnerPrefix n nm) &&
        !(declFields.any fun nm => hasOwnerPrefix n nm && ef.contains nm)
      | _       => false
  covered "pool" declPools ep &&
  covered "ix"   declIxs   ei &&
  covered "tary" declTarys et &&
  fieldsCovered &&
  exclValid &&
  noDupPairs (excl.map fun (c, n, _) => (c, n))

end Amcc.View.GStore
