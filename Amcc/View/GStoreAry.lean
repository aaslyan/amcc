import Amcc.View.GStoreBase

/-!
# Generic Store — Owner Plumbing & `Tary` Array Operations (`Amcc.View.GStoreAry`)

Provides:
1. Shared owner-argument plumbing (`OwnArg`, `ownObj`, `ownParams`, `ownLocals`,
   `ownCallExprs`, `ownArgVals`, `ownGlobOk`, `eval_ownCallExprs_gen`) supporting
   root-owned, row-owned, and inline-array-owned containers uniformly (reused
   by `Amcc.View.GStoreIx`).
2. All seven Phase-1 `Tary` operations for any `ai : Fin V.tarys.length`:
   - `aryReserveMaybe`
   - `aryAllocRoom`
   - `aryN`
   - `aryGetField`
   - `arySetField`
   - `aryRemoveLast`
   - `aryRemoveAll`

For each operation: computable `pre` (`Bool` on `View.State`), deterministic
`run` on `GState V`, `GWf` preservation, allocator-free `spec` + `spec_holds`,
`SameOutside` footprint frame law, run-level exact progress laws (for
`aryReserveMaybe`), VLang-ABI shim + `shimC17Ok = true`, and `ExtOf`-lifted
trap-free `callAt` soundness.
-/

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc
open Amcc.Gen.Tpool (rowP encR ZOk Zw)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Shared owner-argument plumbing (`OwnArg`) -/

/-- Runtime owner argument matching `w : Own np`:
* `.root`      ↦ `.root` (0 runtime args)
* `.rows t`    ↦ `.row mb` (1 runtime arg: row handle)
* `.inl t f n` ↦ `.inl mb j` (2 runtime args: row handle and inline index `j`) -/
inductive OwnArg where
  | root
  | row (mb : Option Nat)
  | inl (mb : Option Nat) (j : Nat)
  deriving DecidableEq

section OwnPlumbing

variable {p : Program} (V : VSch p)

/-- Resolve an owner argument to its `Obj` (checking `j < n` and `j < 2^32` for `.inl`). -/
def ownObj : Own V.np → OwnArg → Option Obj
  | .root,      .root         => some (.glob V.g)
  | .rows _,    .row (some b) => some (.row b)
  | .inl _ f n, .inl (some b) j =>
    if j < n ∧ j < 2 ^ 32 then some (.inl (.blk b) f j) else none
  | _,          _             => none

/-- C-subset parameters after `_inst` for an owner of kind `w`. -/
def ownParams : Own V.np → List (Ident × ValTy)
  | .root       => []
  | .rows t     => [("own", .ptr (.strct (V.pool t).elem))]
  | .inl t _ _  => [("own", .ptr (.strct (V.pool t).elem)), ("oidx", .scalar .u64)]

/-- Local variables needed by shims to narrow an `.inl` index `oidx : u64` to `_oi : u32`. -/
def ownLocals : Own V.np → List LocalDef
  | .inl _ _ _ => [{ name := "_oi", ty := .scalar .u32, init := .cast .u32 (rv "oidx") }]
  | _          => []

/-- Runtime ABI values after `instV` for an owner of kind `w`. -/
def ownArgVals : Own V.np → OwnArg → List Value
  | .root,      .root     => []
  | .rows _,    .row mb   => [encR mb]
  | .inl _ _ _, .inl mb j => [encR mb, .u64 (UInt64.ofNat j)]
  | _,          _         => []

/-- Argument expressions passed to AMCC's generated `<Owner>_<fld>_*` function. -/
def ownCallExprs : Own V.np → List Expr
  | .root      => []
  | .rows _    => [rv "own"]
  | .inl _ f _ => [.addr (.idx (.fld (.deref "own") f) (.var "_oi"))]

/-- Static check that `c.glob` agrees with owner kind `w` (`some V.g` for `.root`, `none` otherwise). -/
def ownGlobOk (c : FieldCtx) : Own V.np → Bool
  | .root      => c.glob == some V.g
  | .rows _    => c.glob.isNone
  | .inl _ _ _ => c.glob.isNone

theorem ownGlobOk_ownerAt {c : FieldCtx} {w : Own V.np} {oa : OwnArg} {o : Obj}
    (hg : ownGlobOk V c w = true) (ho : ownObj V w oa = some o) :
    OwnerAt c o.path := by
  unfold OwnerAt
  cases w with
  | root =>
    cases oa <;> simp [ownObj] at ho
    subst ho
    simp only [ownGlobOk, beq_iff_eq] at hg
    rw [hg]; rfl
  | rows t =>
    simp only [ownGlobOk, Option.isNone_iff_eq_none] at hg
    rw [hg]; trivial
  | inl t f n =>
    simp only [ownGlobOk, Option.isNone_iff_eq_none] at hg
    rw [hg]; trivial

theorem ownGlobOk_argsV {c : FieldCtx} {w : Own V.np} {o : Obj}
    (hg : ownGlobOk V c w = true) :
    argsV c o.path = match w with | .root => [] | _ => [.ptr o.path] := by
  unfold argsV
  cases w with
  | root =>
    simp only [ownGlobOk, beq_iff_eq] at hg
    rw [hg]
  | rows t =>
    simp only [ownGlobOk, Option.isNone_iff_eq_none] at hg
    rw [hg]
  | inl t f n =>
    simp only [ownGlobOk, Option.isNone_iff_eq_none] at hg
    rw [hg]

theorem u32_ofNat_eq_toUInt32_u64 (j : Nat) :
    (UInt64.ofNat j).toUInt32 = UInt32.ofNat j := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt32, BitVec.toNat_setWidth]
  change (j % 2 ^ 64) % 2 ^ 32 = j % 2 ^ 32
  exact Nat.mod_mod_of_dvd j (by decide)

theorem u32_toNat_ofNat_lt {j : Nat} (hj : j < 2 ^ 32) :
    (UInt32.ofNat j).toNat = j := by
  change j % 2 ^ 32 = j
  exact Nat.mod_eq_of_lt hj

theorem u32_toUInt64_ofNat (x : UInt32) :
    x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth]
  rfl

theorem u8_toUInt64_ofNat (x : UInt8) :
    x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toBitVec_toUInt64, BitVec.toNat_setWidth]
  rfl

theorem u8_ofNat_eq_toUInt8_u64 (n : Nat) :
    (UInt64.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt8, BitVec.toNat_setWidth]
  change (n % 2 ^ 64) % 2 ^ 8 = n % 2 ^ 8
  exact Nat.mod_mod_of_dvd n (by decide)

/-- Helper: if some field of `.inl (.blk b) f j` is readable in `m`, then
`.addr (.idx (.fld (.deref "own") f) (.var "_oi"))` evaluates to `.ptr ⟨.blk b, [.fld f, .idx j]⟩`. -/
theorem eval_inl_addr {m : Mem} {loc : Env} {b j : Nat} {f g : Ident}
    (hown : loc.get? "own" = some (.ptr (rowP b)))
    (hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)))
    (hj : j < 2 ^ 32)
    (hrd : (rdP m (Obj.inl (.blk b) f j).path g).isSome = true) :
    evalExpr (m.toStore loc) (.addr (.idx (.fld (.deref "own") f) (.var "_oi"))) =
      .ok (.ptr (Obj.inl (.blk b) f j).path) := by
  have hmem : ((m.toStore []).readPath ⟨.blk b, [.fld f, .idx j, .fld g]⟩).isSome = true := by
    simpa [rdP, readMem, fldPath, Obj.path] using hrd
  simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
  cases hhp : m.hp.get? b with
  | none => simp [hhp] at hmem
  | some rv =>
    simp only [hhp] at hmem
    simp only [Value.getPath] at hmem
    cases hf1 : rv.getStep (.fld f) with
    | none => simp [hf1] at hmem
    | some rv1 =>
      simp only [hf1] at hmem
      cases rv1 with
      | arr vs =>
        simp only [Value.getStep] at hmem
        split at hmem
        · rename_i hlt
          have hjlt : j < vs.length := (List.getElem?_eq_some_iff.mp hlt).1
          have hjN : (UInt32.ofNat j).toNat = j := u32_toNat_ofNat_lt hj
          have hresDeref : resolve (m.toStore loc) (.deref "own") = .ok (.glb (rowP b)) := by
            simp [resolve, Store.getLocal, Mem.toStore, hown, rowP, Store.rootVal, hhp]
          have hreadF : (m.toStore loc).readPath ⟨.blk b, [.fld f]⟩ = some (.arr vs) := by
            simp [Store.readPath, Store.rootVal, Mem.toStore, hhp, Value.getPath, hf1]
          have hresFld : resolve (m.toStore loc) (.fld (.deref "own") f) =
              .ok (.glb ⟨.blk b, [.fld f]⟩) := by
            unfold resolve
            rw [hresDeref]
            simp [rowP, hreadF, bind, Except.bind]
          have hevIdx : evalIndex (m.toStore loc) (.var "_oi") = .ok j := by
            simp [evalIndex, Store.getLocal, Mem.toStore, hoi, hjN]
          simp only [evalExpr, Obj.path]
          have hresIdx : resolve (m.toStore loc) (.idx (.fld (.deref "own") f) (.var "_oi")) =
              .ok (.glb ⟨.blk b, [.fld f, .idx j]⟩) := by
            unfold resolve
            rw [hevIdx, hresFld]
            simp [hreadF, hjlt, bind, Except.bind]
          rw [hresIdx]
          rfl
        · simp at hmem
      | u8 _ | u32 _ | u64 _ | bool _ | null | ptr _ | strct _ | span _ _ _ =>
        simp [Value.getStep] at hmem

/-- Owner parameter bindings produced for any `w` and valid `oa`. -/
def ownEnv (w : Own V.np) (oa : OwnArg) : Env :=
  match w, oa with
  | .root,      .root     => []
  | .rows _,    .row mb   => [("own", encR mb)]
  | .inl _ _ _, .inl mb j => [("own", encR mb), ("oidx", .u64 (UInt64.ofNat j))]
  | _,          _         => []

/-- Owner local bindings produced by `ownLocals` for any `w` and `oa`. -/
def ownLocEnv (w : Own V.np) (oa : OwnArg) : Env :=
  match w, oa with
  | .inl _ _ _, .inl _ j => [("_oi", .u32 (UInt32.ofNat j))]
  | _,          _        => []

theorem env_get?_append_left {e1 e2 : Env} {x : Ident} {v : Value}
    (h : e1.get? x = some v) : (e1 ++ e2).get? x = some v := by
  induction e1 with
  | nil => cases h
  | cons p rest ih =>
    simp only [List.cons_append, Env.get?] at h ⊢
    by_cases heq : p.fst = x
    · simp only [heq, if_true] at h ⊢; exact h
    · simp only [heq, if_false] at h ⊢; exact ih h

theorem env_get?_append_right {e1 e2 : Env} {x : Ident}
    (h : e1.get? x = none) : (e1 ++ e2).get? x = e2.get? x := by
  induction e1 with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, Env.get?] at h ⊢
    by_cases heq : p.fst = x
    · simp only [heq, if_true] at h; cases h
    · simp only [heq, if_false] at h ⊢; exact ih h

theorem bindParams_own (instTy : Ty) (w : Own V.np) (oa : OwnArg) (o : Obj)
    (ho : ownObj V w oa = some o) (instV : Value)
    (extraP : List (Ident × ValTy)) (extraV : List Value) (extraE : Env)
    (hex : bindParams extraP extraV = .ok extraE) :
    bindParams (("_inst", .ptr instTy) :: ownParams V w ++ extraP)
      (instV :: ownArgVals V w oa ++ extraV) =
      .ok (("_inst", instV) :: ownEnv V w oa ++ extraE) := by
  cases w with
  | root =>
    cases oa <;> simp [ownObj] at ho
    simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
  | rows t =>
    cases oa with
    | row mb =>
      cases mb <;> simp [ownObj] at ho
      simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
    | root | inl _ _ => simp [ownObj] at ho
  | inl t f n =>
    cases oa with
    | inl mb j =>
      cases mb <;> simp [ownObj] at ho
      simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
    | root | row _ => simp [ownObj] at ho

theorem foldl_ownLocals (m : Mem) (w : Own V.np) (oa : OwnArg) (o : Obj)
    (ho : ownObj V w oa = some o) (instV : Value) (extraE : Env) :
    (ownLocals V w).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)]))
      (("_inst", instV) :: ownEnv V w oa ++ extraE) =
      .ok (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa) := by
  cases w with
  | root =>
    cases oa <;> simp [ownObj] at ho
    simp [ownLocals, ownLocEnv, pure, Except.pure]
  | rows t =>
    cases oa <;> simp [ownObj] at ho
    simp [ownLocals, ownLocEnv, pure, Except.pure]
  | inl t f n =>
    cases oa with
    | inl mb j =>
      cases mb with
      | none => simp [ownObj] at ho
      | some b =>
        simp only [ownLocals, ownEnv, ownLocEnv, List.foldlM_cons, List.foldlM_nil]
        let e0 : Env := ("_inst", instV) :: [("own", encR (some b)), ("oidx", .u64 (UInt64.ofNat j))] ++ extraE
        have hget : e0.get? "oidx" = some (.u64 (UInt64.ofNat j)) := by
          simp [e0, Env.get?]
        have hev : evalExpr (m.toStore e0) (.cast .u32 (rv "oidx")) = .ok (.u32 (UInt32.ofNat j)) := by
          have hv : evalExpr (m.toStore e0) (rv "oidx") = .ok (.u64 (UInt64.ofNat j)) := ev_var hget
          change (evalExpr _ (rv "oidx") >>= evalCast .u32) = _
          rw [hv]; simp [bind, Except.bind, evalCast]
        change (do let v ← evalExpr (m.toStore e0) (.cast .u32 (rv "oidx")); .ok (e0 ++ [("_oi", v)])) = _
        rw [hev]; rfl
    | root | row _ => simp [ownObj] at ho

/-- Build a shim frame with owner params/locals plus optional extra params and constant-init locals. -/
theorem buildFrame_own_shim {m : Mem} {instTy : Ty} {w : Own V.np} {oa : OwnArg} {o : Obj}
    (ho : ownObj V w oa = some o) (instV : Value)
    {nm : Ident} {ret : Option ValTy} {body : Stmt}
    {extraP : List (Ident × ValTy)} {extraV : List Value} {extraE : Env}
    (hexP : bindParams extraP extraV = .ok extraE)
    {extraL : List LocalDef} {extraInit : Env}
    (hexL : extraL.foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)]))
      (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa) =
      .ok (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit)) :
    buildFrame m
      { name   := nm
        params := ("_inst", .ptr instTy) :: ownParams V w ++ extraP
        ret    := ret
        locals := ownLocals V w ++ extraL
        body   := body }
      (instV :: ownArgVals V w oa ++ extraV) =
      .ok (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit) := by
  unfold buildFrame
  rw [bindParams_own V instTy w oa o ho instV extraP extraV extraE hexP]
  change (ownLocals V w ++ extraL).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)]))
      (("_inst", instV) :: ownEnv V w oa ++ extraE) = _
  rw [List.foldlM_append, foldl_ownLocals V m w oa o ho instV extraE]
  exact hexL

/-- Evaluate `ownCallExprs V w` to `argsV c o.path` in any shim frame containing `ownEnv` + `ownLocEnv`. -/
theorem eval_ownCallExprs_gen {c : FieldCtx} {w : Own V.np} {oa : OwnArg} {o : Obj}
    {m : Mem} {instV : Value} {extraE extraInit : Env}
    (hg : ownGlobOk V c w = true) (ho : ownObj V w oa = some o)
    (hnoOi : extraE.get? "_oi" = none)
    (hrd : ∀ t f n b j, w = .inl t f n → oa = .inl (some b) j →
      ∃ g, (rdP m (Obj.inl (.blk b) f j).path g).isSome = true) :
    (ownCallExprs V w).mapM
      (evalExpr (m.toStore (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit))) =
      .ok (argsV c o.path) := by
  rw [ownGlobOk_argsV V hg]
  cases w with
  | root => rfl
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
        exact mapM_evalExpr_cons (ev_var hown) rfl
    | root | inl _ _ => simp [ownObj] at ho
  | inl t f n =>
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
          let loc : Env := ("_inst", instV) :: ownEnv V (.inl t f n) (.inl (some b) j) ++ extraE ++
              ownLocEnv V (.inl t f n) (.inl (some b) j) ++ extraInit
          have hown : loc.get? "own" = some (.ptr (rowP b)) := by
            simp [loc, ownEnv, Env.get?, encR]
          have hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)) := by
            have hpre : Env.get? (("_inst", instV) :: ownEnv V (.inl t f n) (.inl (some b) j) ++ extraE) "_oi" = none := by
              simp only [ownEnv, List.cons_append, Env.get?]
              simpa using hnoOi
            show Env.get? ((("_inst", instV) :: ownEnv V (.inl t f n) (.inl (some b) j) ++ extraE) ++
                ownLocEnv V (.inl t f n) (.inl (some b) j) ++ extraInit) "_oi" = _
            rw [List.append_assoc, env_get?_append_right hpre]
            simp [ownLocEnv, Env.get?]
          obtain ⟨g, hrg⟩ := hrd t f n b j rfl rfl
          exact mapM_evalExpr_cons (eval_inl_addr hown hoi hjn.2 hrg) rfl
        · cases ho
    | root | row _ => simp [ownObj] at ho

theorem ownEnv_get?_ne_own_oidx {w : Own V.np} {oa : OwnArg} {x : Ident}
    (h1 : x ≠ "own") (h2 : x ≠ "oidx") :
    (ownEnv V w oa).get? x = none := by
  cases w <;> cases oa <;> simp [ownEnv, Env.get?, h1.symm, h2.symm]

theorem ownLocEnv_get?_ne_oi {w : Own V.np} {oa : OwnArg} {x : Ident} (h : x ≠ "_oi") :
    (ownLocEnv V w oa).get? x = none := by
  cases w <;> cases oa <;> simp [ownLocEnv, Env.get?, h.symm]

theorem ownParams_noSpan (w : Own V.np) :
    (ownParams V w).any (fun p => p.2 == .span) = false := by
  cases w <;> rfl

theorem ownLocals_noSpan (w : Own V.np) :
    (ownLocals V w).any (fun l => l.ty == .span) = false := by
  cases w <;> rfl

theorem ownLocals_idxOk (w : Own V.np) :
    (ownLocals V w).all (fun l => exprIdxOk l.init) = true := by
  cases w <;> rfl

theorem ownCallExprs_idxOk (w : Own V.np) :
    (ownCallExprs V w).all exprIdxOk = true := by
  cases w <;> rfl

theorem ownEnv_set_last {e : Env} {x : Ident} {v0 v : Value}
    (hno : e.get? x = none) :
    (e ++ [(x, v0)]).set x v = e ++ [(x, v)] := by
  induction e with
  | nil => simp [Env.set]
  | cons p rest ih =>
    simp only [Env.get?] at hno
    split at hno
    · cases hno
    · rename_i hne
      simp only [List.cons_append, Env.set, hne, if_false, ih hno]

end OwnPlumbing

/-! ## 2. Common `Tary` helpers -/

section TaryCommon

variable {p : Program} (V : VSch p)

/-- `FieldCtx` of array `ai : Fin V.tarys.length`. -/
abbrev taryCtx (ai : Fin V.tarys.length) : FieldCtx := (V.tarys[ai.1]).1

/-- Owner kind of array `ai : Fin V.tarys.length`. -/
abbrev taryOwn (ai : Fin V.tarys.length) : Own V.np := (V.tarys[ai.1]).2

theorem tary_mem (ai : Fin V.tarys.length) : (taryCtx V ai, taryOwn V ai) ∈ V.tarys :=
  List.getElem_mem ai.2

/-- Static check that `f` is a top-level leaf `[.fld f]` of `Tary` element struct `c.elem`. -/
def hasTaryLeafB (c : FieldCtx) (f : Ident) : Bool :=
  (Zw V.structs c.elem).any fun w => decide (w.1 = [.fld f])

theorem hasTaryLeafB_sound {c : FieldCtx} {f : Ident} (h : hasTaryLeafB V c f = true) :
    ∃ e v0, ([.fld f], e, v0) ∈ Zw V.structs c.elem := by
  simp only [hasTaryLeafB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨steps, e, v0⟩, hmem, hst⟩ := h
  subst hst
  exact ⟨e, v0, hmem⟩

private theorem tary_inl_readable {ai : Fin V.tarys.length} {oa : OwnArg} {o : Obj}
    {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) (ho : ownObj V (taryOwn V ai) oa = some o)
    (hok : V.OwnerK db (taryOwn V ai) o) :
    ∀ t f n b j, taryOwn V ai = .inl t f n → oa = .inl (some b) j →
      ∃ g, (rdP m (Obj.inl (.blk b) f j).path g).isSome = true := by
  obtain ⟨F, hAF⟩ := hA
  have hRep := hAF.ary (taryCtx V ai) (taryOwn V ai) (tary_mem V ai) o hok
  intro t f n b j hw hoa
  rw [hw, hoa] at ho
  simp only [ownObj] at ho
  split at ho
  · simp only [Option.some.injEq] at ho
    subst ho
    exact ⟨Tary.nF (taryCtx V ai), by rw [hRep.n]; rfl⟩
  · cases ho

/-- Footprint helper for any `Tary` write at `(ai, oa)`. -/
def aryOnly_fp (ai : Fin V.tarys.length) (oa : OwnArg) (sl : Slot V) : Prop :=
  match ownObj V (taryOwn V ai) oa with
  | some o => sl = .ary (taryCtx V ai) o
  | none   => False

private theorem tupd_sameOutside {c : FieldCtx} {o : Obj} {st : GState V}
    (es : List Tary.Row) (B : Option Nat) (mx : Nat) :
    SameOutside V (fun sl => sl = .ary c o) st
      { st with db := V.tupd st.db c o es B mx } := by
  intro sl hnot
  cases sl with
  | ary c' o' =>
    have hne : ¬ (c' = c ∧ o' = o) := fun ⟨e1, e2⟩ => hnot (by rw [e1, e2])
    simp [read, VSch.tupd, hne]
  | pool _ | val _ _ | ix _ _ | alloc | oracle => rfl

private theorem tset_sameOutside {c : FieldCtx} {o : Obj} {st : GState V}
    (i : Nat) (f : Ident) (v : Value) :
    SameOutside V (fun sl => sl = .ary c o) st
      { st with db := V.tset st.db c o i f v } := by
  intro sl hnot
  cases sl with
  | ary c' o' =>
    have hne : ¬ (c' = c ∧ o' = o) := fun ⟨e1, e2⟩ => hnot (by rw [e1, e2])
    simp [read, VSch.tset, hne]
  | pool _ | val _ _ | ix _ _ | alloc | oracle => rfl

end TaryCommon

/-! ## 3. Operation 5: `aryReserveMaybe` -/

section AryReserveMaybe

variable {p : Program} (V : VSch p)

def aryReserveMaybeShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "AbsReserveMaybe"}"

def aryReserveMaybeShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryReserveMaybeShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("n", .scalar .u64)]
    ret    := some (.scalar .bool)
    locals := ownLocals V w ++ [{ name := "_ok", ty := .scalar .bool, init := .lit (.bool false) }]
    body   := Stmt.block [
      .call (some "_ok") (c.fn "AbsReserveMaybe") (ownCallExprs V w ++ [.cast .u32 (rv "n")]),
      .ret (some (rv "_ok"))
    ] }

theorem aryReserveMaybeShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryReserveMaybeShim V instTy ai) = true := by
  simp only [shimC17Ok, aryReserveMaybeShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

/-- Computable precondition for `aryReserveMaybe`: valid live owner and `n ≤ 2^29`. -/
def aryReserveMaybe_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni)
    (oa : OwnArg) (n : Nat) : Bool :=
  match ownObj V (taryOwn V ai) oa with
  | some o => isOwnerB V db (taryOwn V ai) o && decide (n ≤ 2 ^ 29)
  | none   => false

/-- Deterministic state transition for `aryReserveMaybe` on `GState V`. -/
def aryReserveMaybe_run (ai : Fin V.tarys.length) (st : GState V)
    (oa : OwnArg) (n : Nat) : GState V × Bool :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | none => (st, false)
  | some o =>
    if n ≤ st.db.amax c o then
      (st, true)
    else
      let nm := taryGrowthCap (st.db.amax c o) n
      let req : AllocReq := ⟨.strct c.elem, some nm⟩
      if st.al.grant st.ah req then
        ({ db   := V.tupd st.db c o (st.db.ary c o) (some st.next) nm
           al   := st.al
           ah   := taryGrowthAh c (st.db.ablk c o) nm st.next st.ah
           next := st.next + 1 },
         true)
      else
        ({ st with ah := .refuse req :: st.ah }, false)

/-- Allocator-free relational specification of `aryReserveMaybe`. -/
def aryReserveMaybe_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (n : Nat) (res : Bool) : Prop :=
  let c := taryCtx V ai
  ∃ o, ownObj V (taryOwn V ai) oa = some o ∧
    ((res = true ∧ ∃ B' mx', db' = V.tupd db c o (db.ary c o) B' mx' ∧ n ≤ mx' ∧ db.amax c o ≤ mx') ∨
     (res = false ∧ db' = db ∧ db.amax c o < n))

/-- Footprint of `aryReserveMaybe`: `{ary c o, alloc}`. -/
def aryReserveMaybe_fp (ai : Fin V.tarys.length) (oa : OwnArg) (sl : Slot V) : Prop :=
  aryOnly_fp V ai oa sl ∨ sl = .alloc

theorem aryReserveMaybe_spec_holds (ai : Fin V.tarys.length) (st : GState V)
    {oa : OwnArg} {n : Nat} (hpre : aryReserveMaybe_pre V ai st.db oa n = true) :
    aryReserveMaybe_spec V ai st.db (aryReserveMaybe_run V ai st oa n).1.db oa n
      (aryReserveMaybe_run V ai st oa n).2 := by
  unfold aryReserveMaybe_pre at hpre
  unfold aryReserveMaybe_run aryReserveMaybe_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    refine ⟨o, rfl, ?_⟩
    dsimp only
    split
    · rename_i hle
      left
      refine ⟨rfl, st.db.ablk (taryCtx V ai) o, st.db.amax (taryCtx V ai) o, ?_, hle, Nat.le_refl _⟩
      cases hdb : st.db
      simp only [VSch.tupd, State.mk.injEq, true_and]
      refine ⟨funext fun c' => funext fun o' => by split <;> simp_all,
              funext fun c' => funext fun o' => by split <;> simp_all,
              funext fun c' => funext fun o' => by split <;> simp_all⟩
    · rename_i hgt
      split
      · left
        refine ⟨rfl, some st.next, taryGrowthCap (st.db.amax (taryCtx V ai) o) n, rfl, ?_, ?_⟩ <;>
          (unfold taryGrowthCap; omega)
      · right
        exact ⟨rfl, rfl, by omega⟩

/-- `GWf` preservation for `aryReserveMaybe_run`. -/
theorem aryReserveMaybe_run_gWf (ai : Fin V.tarys.length) {st : GState V}
    {oa : OwnArg} {n : Nat} (hwf : GWf V st)
    (hpre : aryReserveMaybe_pre V ai st.db oa n = true) :
    GWf V (aryReserveMaybe_run V ai st oa n).1 := by
  unfold aryReserveMaybe_pre at hpre
  unfold aryReserveMaybe_run
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    dsimp only
    split
    · exact hwf
    · rename_i hgt
      split
      · refine ⟨dbInv_tupd V hwf.dbInv (tary_mem V ai) hpre.1
            (fun h => by cases h)
            (fun _ _ => by unfold taryGrowthCap; omega)
            (by have := hwf.dbInv.aryLe _ _ (tary_mem V ai) o hpre.1; unfold taryGrowthCap; omega),
          fun t r hr => Nat.lt_trans (hwf.ltNext t r hr) (Nat.lt_succ_self _)⟩
      · exact ⟨hwf.dbInv, hwf.ltNext⟩

/-- Frame law for `aryReserveMaybe`: only `{ary c o, alloc}` can change. -/
theorem aryReserveMaybe_frame (ai : Fin V.tarys.length) (st : GState V)
    (oa : OwnArg) (n : Nat) :
    SameOutside V (aryReserveMaybe_fp V ai oa) st (aryReserveMaybe_run V ai st oa n).1 := by
  unfold aryReserveMaybe_run aryReserveMaybe_fp aryOnly_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    dsimp only
    split
    · exact SameOutside.refl _ _
    · split
      · intro sl hnot
        cases sl with
        | ary c' o' =>
          have hne : ¬ (c' = taryCtx V ai ∧ o' = o) := fun ⟨e1, e2⟩ => hnot (Or.inl (by rw [e1, e2]))
          simp [read, VSch.tupd, hne]
        | alloc => exact absurd (Or.inr rfl) hnot
        | pool _ | val _ _ | ix _ _ | oracle => rfl
      · intro sl hnot
        cases sl with
        | alloc => exact absurd (Or.inr rfl) hnot
        | pool _ | val _ _ | ix _ _ | ary _ _ | oracle => rfl

/-! ### Run-level exact progress laws for `aryReserveMaybe` -/

theorem aryReserveMaybe_run_room (ai : Fin V.tarys.length) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (taryOwn V ai) oa = some o) (hroom : n ≤ st.db.amax (taryCtx V ai) o) :
    aryReserveMaybe_run V ai st oa n = (st, true) := by
  simp [aryReserveMaybe_run, ho, hroom]

theorem aryReserveMaybe_run_grow_grant (ai : Fin V.tarys.length) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (taryOwn V ai) oa = some o) (hgrow : st.db.amax (taryCtx V ai) o < n)
    (hg : st.al.grant st.ah ⟨.strct (taryCtx V ai).elem, some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ = true) :
    let nm := taryGrowthCap (st.db.amax (taryCtx V ai) o) n
    aryReserveMaybe_run V ai st oa n =
      ({ db   := V.tupd st.db (taryCtx V ai) o (st.db.ary (taryCtx V ai) o) (some st.next) nm
         al   := st.al
         ah   := taryGrowthAh (taryCtx V ai) (st.db.ablk (taryCtx V ai) o) nm st.next st.ah
         next := st.next + 1 },
       true) := by
  have hng : ¬ (n ≤ st.db.amax (taryCtx V ai) o) := by omega
  simp [aryReserveMaybe_run, ho, hng, hg]

theorem aryReserveMaybe_run_grow_refuse (ai : Fin V.tarys.length) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat}
    (ho : ownObj V (taryOwn V ai) oa = some o) (hgrow : st.db.amax (taryCtx V ai) o < n)
    (hg : st.al.grant st.ah ⟨.strct (taryCtx V ai).elem, some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ = false) :
    aryReserveMaybe_run V ai st oa n =
      ({ st with ah := .refuse ⟨.strct (taryCtx V ai).elem,
          some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ :: st.ah },
       false) := by
  have hng : ¬ (n ≤ st.db.amax (taryCtx V ai) o) := by omega
  simp [aryReserveMaybe_run, ho, hng, hg]

theorem aryReserveMaybe_granted_iff (ai : Fin V.tarys.length) (st : GState V)
    {oa : OwnArg} {o : Obj} {n : Nat} (ho : ownObj V (taryOwn V ai) oa = some o) :
    (aryReserveMaybe_run V ai st oa n).2 = true ↔
      n ≤ st.db.amax (taryCtx V ai) o ∨
      st.al.grant st.ah ⟨.strct (taryCtx V ai).elem, some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ = true := by
  unfold aryReserveMaybe_run
  simp only [ho]
  by_cases hle : n ≤ st.db.amax (taryCtx V ai) o
  · simp [hle]
  · simp only [hle, if_false]
    cases st.al.grant st.ah ⟨.strct (taryCtx V ai).elem, some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ <;> simp

/-- **`Iface`-shaped theorem for `aryReserveMaybe`**:
never traps, exact post-state on room / grant / refusal, lifted along `ExtOf p q`. -/
theorem aryReserveMaybe_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {n : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkA : lookupFun p ((taryCtx V ai).fn "AbsReserveMaybe") = .ok (Tary.absReserveMaybeDef (taryCtx V ai) V.structs))
    (hlkS : lookupFun q (aryReserveMaybeShimName V ai) = .ok (aryReserveMaybeShim V instTy ai))
    (hz : ZOk (taryCtx V ai) V.structs p)
    (hpre : aryReserveMaybe_pre V ai st.db oa n = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (aryReserveMaybeShimName V ai)
        (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (m', some (.bool (aryReserveMaybe_run V ai st oa n).2)) ∧
      GAbs V m' (aryReserveMaybe_run V ai st oa n).1 := by
  unfold aryReserveMaybe_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨hok, hn29⟩ := hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hownAt := ownGlobOk_ownerAt V hgl ho
    have hn32 : n < 2 ^ 32 := by omega
    have hnU : (UInt32.ofNat n).toNat = n := u32_toNat_ofNat_lt hn32
    have hinner : ∃ m', callAt p d m ((taryCtx V ai).fn "AbsReserveMaybe")
        (argsV (taryCtx V ai) o.path ++ [.u32 (UInt32.ofNat n)]) =
        .ok (m', some (.bool (aryReserveMaybe_run V ai st oa n).2)) ∧
        GAbs V m' (aryReserveMaybe_run V ai st oa n).1 := by
      by_cases hroom : n ≤ st.db.amax (taryCtx V ai) o
      · rw [aryReserveMaybe_run_room V ai st ho hroom]
        have hc := ary_absReserveMaybe_room_exact hAbs (tary_mem V ai) hok hownAt hlkA hz
          (UInt32.ofNat n) (by rw [hnU]; exact hn29) (by rw [hnU]; exact hroom) d
        exact ⟨m, hc, hAbs, hal, hah, hnx, hae⟩
      · have hgrow : st.db.amax (taryCtx V ai) o < n := by omega
        cases hg : st.al.grant st.ah ⟨.strct (taryCtx V ai).elem, some (taryGrowthCap (st.db.amax (taryCtx V ai) o) n)⟩ with
        | true =>
          rw [aryReserveMaybe_run_grow_grant V ai st ho hgrow hg]
          have hgm : m.al.grant m.ah ⟨.strct (taryCtx V ai).elem,
              some (taryGrowthCap (st.db.amax (taryCtx V ai) o) (UInt32.ofNat n).toNat)⟩ = true := by
            rw [hal, hah, hnU]; exact hg
          obtain ⟨m', hc, hA', hal', hah', hnx'⟩ :=
            ary_absReserveMaybe_grant_exact hN hAbs (tary_mem V ai) hok hownAt hlkA hz
              (UInt32.ofNat n) (by rw [hnU]; exact hn29) (by rw [hnU]; exact hgrow) hgm d
          rw [hnU] at hA' hah'
          rw [hnx] at hA' hah' hnx'
          exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx',
            aryEmpty_tupd V (tary_mem V ai) hok hae _ _ _⟩
        | false =>
          rw [aryReserveMaybe_run_grow_refuse V ai st ho hgrow hg]
          have hgm : m.al.grant m.ah ⟨.strct (taryCtx V ai).elem,
              some (taryGrowthCap (st.db.amax (taryCtx V ai) o) (UInt32.ofNat n).toNat)⟩ = false := by
            rw [hal, hah, hnU]; exact hg
          obtain ⟨m', hc, hA', hal', hah', hnx'⟩ :=
            ary_absReserveMaybe_refuse_exact hAbs (tary_mem V ai) hok hownAt hlkA hz
              (UInt32.ofNat n) (by rw [hnU]; exact hn29) (by rw [hnU]; exact hgrow) hgm d
          rw [hnU] at hah'
          exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx'.trans hnx, hae⟩
    obtain ⟨m', hcP, hG'⟩ := hinner
    have hcQ := callAt_extOf hE hcP
    -- Step through the 2-line shim
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("n", .u64 (UInt64.ofNat n))] ++
      ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryReserveMaybeShim V instTy ai)
        (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (baseLoc ++ [("_ok", .bool false)]) :=
      buildFrame_own_shim V ho instV
        (extraP := [("n", .scalar .u64)]) (extraV := [.u64 (UInt64.ofNat n)])
        (extraE := [("n", .u64 (UInt64.ofNat n))]) (by rfl)
        (extraL := [{ name := "_ok", ty := .scalar .bool, init := .lit (.bool false) }])
        (extraInit := [("_ok", .bool false)])
        (by simp [evalExpr, bind, Except.bind, pure, Except.pure])
    have hownArgs := eval_ownCallExprs_gen V (instV := instV)
      (extraE := [("n", .u64 (UInt64.ofNat n))]) (extraInit := [("_ok", .bool false)])
      hgl ho (by rfl) (tary_inl_readable V hAbs ho hok)
    let loc0 : Env := baseLoc ++ [("_ok", .bool false)]
    have hnGet : loc0.get? "n" = some (.u64 (UInt64.ofNat n)) := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "n" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("n", .u64 (UInt64.ofNat n))]) "n" =
          some (.u64 (UInt64.ofNat n)) := by
        rw [env_get?_append_right h1]; simp [Env.get?]
      exact env_get?_append_left (env_get?_append_left h2)
    have hnEv : evalExpr (m.toStore loc0) (.cast .u32 (rv "n")) =
        .ok (.u32 (UInt32.ofNat n)) := by
      have hv := ev_var (m := m) hnGet
      change (evalExpr _ (.rd (.var "n")) >>= evalCast .u32) = _
      rw [hv]; simp [bind, Except.bind, evalCast]
    have hargs : (ownCallExprs V (taryOwn V ai) ++ [Expr.cast .u32 (rv "n")]).mapM
        (evalExpr (m.toStore loc0)) =
        .ok (argsV (taryCtx V ai) o.path ++ [Value.u32 (UInt32.ofNat n)]) := by
      rw [List.mapM_append, hownArgs]
      simp [hnEv, bind, Except.bind, pure, Except.pure]
    have hokNone : baseLoc.get? "_ok" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_ok" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("n", .u64 (UInt64.ofNat n))]) "_ok" = none := by
        rw [env_get?_append_right h1]; simp [Env.get?]
      rw [env_get?_append_right h2]
      exact ownLocEnv_get?_ne_oi V (by decide)
    have hokGet : loc0.get? "_ok" = some (.bool false) := by
      rw [env_get?_append_right hokNone]; simp [Env.get?]
    refine ⟨m', ?_, hG'⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryReserveMaybeShim V instTy ai).body =
        .seq (.call (some "_ok") ((taryCtx V ai).fn "AbsReserveMaybe")
              (ownCallExprs V (taryOwn V ai) ++ [.cast .u32 (rv "n")]))
             (.ret (some (rv "_ok"))) := rfl
    rw [hbody, execStmt, execAt_seq']
    rw [x_call_some hokGet hargs hcQ, ownEnv_set_last hokNone]
    have hokGet' : Env.get? (baseLoc ++ [("_ok", Value.bool (aryReserveMaybe_run V ai st oa n).2)]) "_ok" =
        some (.bool (aryReserveMaybe_run V ai st oa n).2) := by
      rw [env_get?_append_right hokNone]; simp [Env.get?]
    simp only [bind, Except.bind, execAt, rv, ev_var hokGet']
    rfl

end AryReserveMaybe

/-! ## 4. Operation 6: `aryAllocRoom` -/

section AryAllocRoom

variable {p : Program} (V : VSch p)

def aryAllocRoomShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "AllocRoom"}"

def aryAllocRoomShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryAllocRoomShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.scalar .u64)
    locals := ownLocals V w ++ [u32L "_idx", ptrL "_e" c.elem]
    body   := Stmt.block [
      .call (some "_idx") (c.fn "N") (ownCallExprs V w),
      .call (some "_e") (c.fn "Alloc") (ownCallExprs V w),
      .ret (some (.cast .u64 (rv "_idx")))
    ] }

theorem aryAllocRoomShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryAllocRoomShim V instTy ai) = true := by
  simp only [shimC17Ok, aryAllocRoomShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    u32L, ptrL, nul, Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk, exprIdxOk]
  rfl

/-- Computable precondition for `aryAllocRoom`: live owner, `len < 2^29`, and `len < amax`. -/
def aryAllocRoom_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o =>
    isOwnerB V db (taryOwn V ai) o &&
    decide ((db.ary c o).length < 2 ^ 29) &&
    decide ((db.ary c o).length < db.amax c o)
  | none => false

/-- Deterministic state transition for `aryAllocRoom` on `GState V`. -/
def aryAllocRoom_run (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) : GState V × Nat :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o =>
    ({ st with db := V.tupd st.db c o (st.db.ary c o ++ [Tary.zrow c V.structs])
                       (st.db.ablk c o) (st.db.amax c o) },
     (st.db.ary c o).length)
  | none => (st, 0)

def aryAllocRoom_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (res : Nat) : Prop :=
  let c := taryCtx V ai
  ∃ o, ownObj V (taryOwn V ai) oa = some o ∧
    res = (db.ary c o).length ∧
    db' = V.tupd db c o (db.ary c o ++ [Tary.zrow c V.structs]) (db.ablk c o) (db.amax c o)

theorem aryAllocRoom_spec_holds (ai : Fin V.tarys.length) (st : GState V) {oa : OwnArg}
    (hpre : aryAllocRoom_pre V ai st.db oa = true) :
    aryAllocRoom_spec V ai st.db (aryAllocRoom_run V ai st oa).1.db oa
      (aryAllocRoom_run V ai st oa).2 := by
  unfold aryAllocRoom_pre at hpre
  unfold aryAllocRoom_run aryAllocRoom_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨o, rfl, rfl, rfl⟩

/-- `GWf` preservation for `aryAllocRoom_run`. -/
theorem aryAllocRoom_run_gWf (ai : Fin V.tarys.length) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : aryAllocRoom_pre V ai st.db oa = true) :
    GWf V (aryAllocRoom_run V ai st oa).1 := by
  unfold aryAllocRoom_pre at hpre
  unfold aryAllocRoom_run
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨⟨hok, _⟩, hroom⟩ := hpre
    refine ⟨dbInv_tupd V hwf.dbInv (tary_mem V ai) hok
      (fun hnone => by
        have ⟨_, hmx0⟩ := hwf.dbInv.aryNoBlk _ _ (tary_mem V ai) o hok hnone
        omega)
      (fun b hb => hwf.dbInv.aryPos _ _ (tary_mem V ai) o b hok hb)
      (by simp only [List.length_append, List.length_singleton]; omega), hwf.ltNext⟩

theorem aryAllocRoom_frame (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) :
    SameOutside V (aryOnly_fp V ai oa) st (aryAllocRoom_run V ai st oa).1 := by
  unfold aryAllocRoom_run aryOnly_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => exact SameOutside.refl _ _
  | some o => exact tupd_sameOutside V _ _ _

/-- **`Iface`-shaped theorem for `aryAllocRoom`**:
uses reserved room, never allocates or traps, returns old index as `u64`, preserves `GAbs`. -/
theorem aryAllocRoom_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkN : lookupFun p ((taryCtx V ai).fn "N") = .ok (Tary.nDef (taryCtx V ai)))
    (hlkA : lookupFun p ((taryCtx V ai).fn "Alloc") = .ok (Tary.allocDef (taryCtx V ai) V.structs))
    (hlkR : lookupFun p ((taryCtx V ai).fn "Reserve") = .ok (Tary.reserveDef (taryCtx V ai)))
    (hlkAR : lookupFun p ((taryCtx V ai).fn "AbsReserve") = .ok (Tary.absReserveDef (taryCtx V ai) V.structs))
    (hlkS : lookupFun q (aryAllocRoomShimName V ai) = .ok (aryAllocRoomShim V instTy ai))
    (hz : ZOk (taryCtx V ai) V.structs p)
    (hpre : aryAllocRoom_pre V ai st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 3) m (aryAllocRoomShimName V ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (m', some (.u64 (UInt64.ofNat (aryAllocRoom_run V ai st oa).2))) ∧
      GAbs V m' (aryAllocRoom_run V ai st oa).1 := by
  unfold aryAllocRoom_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨⟨hok, hlen⟩, hroom⟩ := hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hownAt := ownGlobOk_ownerAt V hgl ho
    have hcN : callAt q (d + 2) m ((taryCtx V ai).fn "N") (argsV (taryCtx V ai) o.path) =
        .ok (m, some (.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length))) :=
      callAt_extOf hE (tary_n_callAt hAbs (tary_mem V ai) hok hownAt hlkN (d + 2))
    obtain ⟨m', hcAP, hAbs', hal', hah', hnx'⟩ :=
      ary_alloc_room_exact hN hAbs (tary_mem V ai) hok hownAt hlkA hlkR hlkAR hz hlen hroom d
    have hcAQ := callAt_extOf hE hcAP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryAllocRoomShim V instTy ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (baseLoc ++ [("_idx", .u32 0), ("_e", .null)]) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := aryAllocRoomShimName V ai) (ret := some (.scalar .u64))
        (body := (aryAllocRoomShim V instTy ai).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := [u32L "_idx", ptrL "_e" (taryCtx V ai).elem])
        (extraInit := [("_idx", .u32 0), ("_e", .null)])
        (by
          simp only [List.foldlM_cons, List.foldlM_nil]
          change Except.ok (((("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++
              ownLocEnv V (taryOwn V ai) oa) ++ [("_idx", .u32 0)]) ++ [("_e", .null)]) = _
          simp [List.append_assoc])
      simpa [aryAllocRoomShim, baseLoc] using h
    have hidxNone : baseLoc.get? "_idx" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_idx" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ []) "_idx" = none := by
        simpa using h1
      rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
    have heNone : baseLoc.get? "_e" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_e" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ []) "_e" = none := by
        simpa using h1
      rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
    have hargs1 := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [("_idx", .u32 0), ("_e", .null)])
      hgl ho rfl (tary_inl_readable V hAbs ho hok)
    let loc0 : Env := baseLoc ++ [("_idx", .u32 0), ("_e", .null)]
    let loc1 : Env := baseLoc ++ [("_idx", .u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)), ("_e", .null)]
    let loc2 : Env := baseLoc ++ [("_idx", .u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)),
                    ("_e", Tary.atV (st.db.ablk (taryCtx V ai) o) (st.db.ary (taryCtx V ai) o).length)]
    have hidxGet : loc0.get? "_idx" = some (.u32 0) := by
      rw [env_get?_append_right hidxNone]; simp [Env.get?]
    have hset1 : loc0.set "_idx" (.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)) = loc1 := by
      have hgen : ∀ (e : Env), e.get? "_idx" = none →
          Env.set (e ++ [("_idx", Value.u32 0), ("_e", Value.null)]) "_idx"
            (.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)) =
          e ++ [("_idx", .u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)), ("_e", .null)] := by
        intro e he
        induction e with
        | nil => simp [Env.set]
        | cons hd tl ih =>
          simp only [Env.get?] at he
          by_cases h : hd.fst = "_idx"
          · simp [h] at he
          · simp only [h, if_false] at he
            simp only [List.cons_append, Env.set, h, if_false, ih he]
      exact hgen baseLoc hidxNone
    have hargs2 := eval_ownCallExprs_gen V (instV := instV) (extraE := [])
      (extraInit := [("_idx", .u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)), ("_e", .null)])
      hgl ho rfl (tary_inl_readable V hAbs ho hok)
    have heGet : loc1.get? "_e" = some .null := by
      rw [env_get?_append_right heNone]; simp [Env.get?]
    have hset2 : loc1.set "_e"
        (Tary.atV (st.db.ablk (taryCtx V ai) o) (st.db.ary (taryCtx V ai) o).length) = loc2 := by
      have hno2 : Env.get? (baseLoc ++ [("_idx", Value.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length))]) "_e" = none := by
        rw [env_get?_append_right heNone]; simp [Env.get?]
      simpa [loc1, loc2, List.append_assoc] using ownEnv_set_last hno2
    have hidxGet' : loc2.get? "_idx" =
        some (.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)) := by
      rw [env_get?_append_right hidxNone]; simp [Env.get?]
    have hretEv : evalExpr (m'.toStore loc2) (.cast .u64 (rv "_idx")) =
        .ok (.u64 (UInt64.ofNat (st.db.ary (taryCtx V ai) o).length)) := by
      have hv := ev_var (m := m') hidxGet'
      change (evalExpr _ (.rd (.var "_idx")) >>= evalCast .u64) = _
      rw [hv]
      simp only [bind, Except.bind, evalCast, u32_toUInt64_ofNat, u32_toNat_ofNat_lt (by omega : (st.db.ary (taryCtx V ai) o).length < 2 ^ 32)]
    simp only [aryAllocRoom_run, ho]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
      aryEmpty_tupd V (tary_mem V ai) hok hae _ _ _⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryAllocRoomShim V instTy ai).body =
        .seq (.call (some "_idx") ((taryCtx V ai).fn "N") (ownCallExprs V (taryOwn V ai)))
          (.seq (.call (some "_e") ((taryCtx V ai).fn "Alloc") (ownCallExprs V (taryOwn V ai)))
                (.ret (some (.cast .u64 (rv "_idx"))))) := rfl
    rw [hbody, execStmt, execAt_seq', x_call_some hidxGet hargs1 hcN, hset1]
    simp only [bind, Except.bind]
    rw [execAt_seq', x_call_some heGet hargs2 hcAQ, hset2]
    simp only [bind, Except.bind, execAt, hretEv]
    rfl

end AryAllocRoom

/-! ## 5. Operation 7: `aryN` -/

section AryN

variable {p : Program} (V : VSch p)

def aryNShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "N"}"

def aryNShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryNShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.scalar .u64)
    locals := ownLocals V w ++ [u32L "_n"]
    body   := Stmt.block [
      .call (some "_n") (c.fn "N") (ownCallExprs V w),
      .ret (some (.cast .u64 (rv "_n")))
    ] }

theorem aryNShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryNShim V instTy ai) = true := by
  simp only [shimC17Ok, aryNShim, funHasSpan, List.any_cons, List.any_append,
    ownParams_noSpan, ownLocals_noSpan, List.all_append, ownLocals_idxOk,
    u32L, Stmt.block, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk, exprIdxOk]
  rfl

def aryN_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (taryOwn V ai) oa with
  | some o => isOwnerB V db (taryOwn V ai) o
  | none   => false

def aryN_run (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) : Nat :=
  match ownObj V (taryOwn V ai) oa with
  | some o => (st.db.ary (taryCtx V ai) o).length
  | none   => 0

def aryN_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni) (oa : OwnArg) (res : Nat) : Prop :=
  db' = db ∧ ∃ o, ownObj V (taryOwn V ai) oa = some o ∧ res = (db.ary (taryCtx V ai) o).length

def aryN_fp : Slot V → Prop := fun _ => False

theorem aryN_spec_holds (ai : Fin V.tarys.length) (st : GState V) {oa : OwnArg}
    (hpre : aryN_pre V ai st.db oa = true) :
    aryN_spec V ai st.db st.db oa (aryN_run V ai st oa) := by
  unfold aryN_pre at hpre; unfold aryN_run aryN_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨rfl, o, rfl, rfl⟩

theorem aryN_frame (st : GState V) : SameOutside V (aryN_fp V) st st := SameOutside.refl _ _

/-- **`Iface`-shaped theorem for `aryN`**: pure read, returns `(db.ary c o).length` as `u64`. -/
theorem aryN_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkN : lookupFun p ((taryCtx V ai).fn "N") = .ok (Tary.nDef (taryCtx V ai)))
    (hlkS : lookupFun q (aryNShimName V ai) = .ok (aryNShim V instTy ai))
    (hpre : aryN_pre V ai st.db oa = true) (d : Nat) :
    callAt q (d + 1) m (aryNShimName V ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
      .ok (m, some (.u64 (UInt64.ofNat (aryN_run V ai st oa)))) := by
  unfold aryN_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    obtain ⟨hAbs, -, -, -, -⟩ := hA
    obtain ⟨F, hAF⟩ := hAbs
    have hRep := hAF.ary (taryCtx V ai) (taryOwn V ai) (tary_mem V ai) o hpre
    have hlen32 : (st.db.ary (taryCtx V ai) o).length < 2 ^ 32 := by
      have := hRep.le; have := hRep.bound; omega
    have hownAt := ownGlobOk_ownerAt V hgl ho
    have hcQ := callAt_extOf hE (tary_n_callAt ⟨F, hAF⟩ (tary_mem V ai) hpre hownAt hlkN d)
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryNShim V instTy ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (baseLoc ++ [("_n", .u32 0)]) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := aryNShimName V ai) (ret := some (.scalar .u64)) (body := (aryNShim V instTy ai).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := [u32L "_n"]) (extraInit := [("_n", .u32 0)])
        (by rfl)
      simpa [aryNShim, baseLoc] using h
    have hnNone : baseLoc.get? "_n" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_n" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ []) "_n" = none := by simpa using h1
      rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
    have hnGet : Env.get? (baseLoc ++ [("_n", Value.u32 0)]) "_n" = some (.u32 0) := by
      rw [env_get?_append_right hnNone]; simp [Env.get?]
    have hargs := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [("_n", .u32 0)])
      hgl ho rfl (tary_inl_readable V ⟨F, hAF⟩ ho hpre)
    simp only [aryN_run, ho, callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryNShim V instTy ai).body =
        .seq (.call (some "_n") ((taryCtx V ai).fn "N") (ownCallExprs V (taryOwn V ai)))
             (.ret (some (.cast .u64 (rv "_n")))) := rfl
    rw [hbody, execStmt, execAt_seq', x_call_some hnGet hargs hcQ, ownEnv_set_last hnNone]
    have hnGet' : Env.get? (baseLoc ++ [("_n", Value.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length))]) "_n" =
        some (.u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length)) := by
      rw [env_get?_append_right hnNone]; simp [Env.get?]
    have hev : evalExpr (m.toStore (baseLoc ++ [("_n", .u32 (UInt32.ofNat (st.db.ary (taryCtx V ai) o).length))]))
        (.cast .u64 (rv "_n")) = .ok (.u64 (UInt64.ofNat (st.db.ary (taryCtx V ai) o).length)) := by
      have hv := ev_var (m := m) hnGet'
      change (evalExpr _ (.rd (.var "_n")) >>= evalCast .u64) = _
      rw [hv]; simp only [bind, Except.bind, evalCast]; rw [u32_toUInt64_ofNat, u32_toNat_ofNat_lt hlen32]
    simp only [bind, Except.bind, execAt, hev]
    rfl

end AryN

/-! ## 6. Operation 8: `aryGetField` -/

section AryGetField

variable {p : Program} (V : VSch p)

def aryGetFieldShimName (ai : Fin V.tarys.length) (f : Ident) : Ident :=
  s!"gs_aget_{(taryCtx V ai).fn f}"

def aryGetFieldExpr (st : ScalarTy) (f : Ident) : Expr :=
  let rd := Expr.rd (.fld (.deref "_e") f)
  match st with
  | .u8  => .cast .u64 rd
  | .u32 => .cast .u64 rd
  | _    => rd

def aryGetFieldShim (instTy : Ty) (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryGetFieldShimName V ai f
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("i", .scalar .u64)]
    ret    := some ((FieldTy.scalar st).abiTy V)
    locals := ownLocals V w ++ [ptrL "_e" c.elem]
    body   := Stmt.block [
      .call (some "_e") (c.fn "qFind") (ownCallExprs V w ++ [.cast .u32 (rv "i")]),
      .ret (some (aryGetFieldExpr st f))
    ] }

theorem aryGetFieldShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy) :
    shimC17Ok (aryGetFieldShim V instTy ai f st) = true := by
  cases st <;>
    (simp only [shimC17Ok, aryGetFieldShim, aryGetFieldExpr, FieldTy.abiTy, funHasSpan,
      List.any_cons, List.any_append, ownParams_noSpan, ownLocals_noSpan,
      List.all_append, ownLocals_idxOk, ptrL, nul, Stmt.block, stmtLoopOk, stmtIdxOk,
      ownCallExprs_idxOk, exprIdxOk, lvalIdxOk]; rfl)

def aryGetField_pre (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (db : View.State V.np V.ni) (oa : OwnArg) (i : Nat) : Bool :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o =>
    isOwnerB V db (taryOwn V ai) o &&
    decide (i < (db.ary c o).length) &&
      match (db.ary c o)[i]? with
      | some row =>
        match leafOf c V.structs row f with
        | some v => (decFieldVal (np := V.np) (.scalar st) v).isSome
        | none   => false
      | none => false
  | none => false

def aryGetField_run (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (s : GState V) (oa : OwnArg) (i : Nat) : FVal :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o =>
    match (s.db.ary c o)[i]? with
    | some row =>
      match leafOf c V.structs row f with
      | some v => (decFieldVal (np := V.np) (.scalar st) v).getD (FieldTy.scalar (np := V.np) st).defaultFVal
      | none   => (FieldTy.scalar (np := V.np) st).defaultFVal
    | none => (FieldTy.scalar (np := V.np) st).defaultFVal
  | none => (FieldTy.scalar (np := V.np) st).defaultFVal

def aryGetField_spec (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (db db' : View.State V.np V.ni) (oa : OwnArg) (i : Nat) (res : FVal) : Prop :=
  let c := taryCtx V ai
  db' = db ∧
    ∃ o row v, ownObj V (taryOwn V ai) oa = some o ∧
      (db.ary c o)[i]? = some row ∧
      leafOf c V.structs row f = some v ∧
      decFieldVal (np := V.np) (.scalar st) v = some res

def aryGetField_fp : Slot V → Prop := fun _ => False

theorem aryGetField_spec_holds (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (s : GState V) {oa : OwnArg} {i : Nat}
    (hpre : aryGetField_pre V ai f st s.db oa i = true) :
    aryGetField_spec V ai f st s.db s.db oa i (aryGetField_run V ai f st s oa i) := by
  unfold aryGetField_pre at hpre
  unfold aryGetField_run aryGetField_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true] at hpre
    cases hr : (s.db.ary (taryCtx V ai) o)[i]? with
    | none => simp [hr] at hpre
    | some row =>
      simp only [hr] at hpre
      cases hl : leafOf (taryCtx V ai) V.structs row f with
      | none => simp [hl] at hpre
      | some v =>
        simp only [hl] at hpre
        obtain ⟨fv, hfv⟩ := Option.isSome_iff_exists.mp hpre.2
        exact ⟨rfl, o, row, v, rfl, hr, hl, by simp [hr, hl, hfv]⟩

theorem aryGetField_frame (s : GState V) : SameOutside V (aryGetField_fp V) s s := SameOutside.refl _ _

private theorem eval_aryGetFieldExpr {np : Nat} {m : Mem} {loc : Env} {st : ScalarTy} {f : Ident}
    {v : Value} {fv : FVal}
    (hevRd : evalExpr (m.toStore loc) (.rd (.fld (.deref "_e") f)) = .ok v)
    (hfv : decFieldVal (np := np) (.scalar st) v = some fv) :
    evalExpr (m.toStore loc) (aryGetFieldExpr st f) = .ok fv.toAbi := by
  cases st with
  | u8 =>
    cases v <;> simp [decFieldVal] at hfv
    subst hfv
    change (evalExpr (m.toStore loc) (.rd (.fld (.deref "_e") f)) >>= evalCast .u64) = _
    rw [hevRd]; simp only [bind, Except.bind, evalCast, FVal.toAbi]; rw [u8_toUInt64_ofNat]
  | u32 =>
    cases v <;> simp [decFieldVal] at hfv
    subst hfv
    change (evalExpr (m.toStore loc) (.rd (.fld (.deref "_e") f)) >>= evalCast .u64) = _
    rw [hevRd]; simp only [bind, Except.bind, evalCast, FVal.toAbi]; rw [u32_toUInt64_ofNat]
  | u64 =>
    cases v <;> simp [decFieldVal] at hfv
    subst hfv
    simp only [aryGetFieldExpr, hevRd, FVal.toAbi, UInt64.ofNat_toNat]
  | bool =>
    cases v <;> simp [decFieldVal] at hfv
    subst hfv
    simp only [aryGetFieldExpr, hevRd, FVal.toAbi]

/-- **`Iface`-shaped theorem for `aryGetField`**:
pure read through `qFind(i)->f`, widening `u8`/`u32` → `u64`, no escaping element pointer. -/
theorem aryGetField_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {f : Ident} {stT : ScalarTy}
    {m : Mem} {s : GState V} {oa : OwnArg} {i : Nat} {instV : Value}
    (hE : ExtOf p q) (hA : GAbs V m s)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkQF : lookupFun p ((taryCtx V ai).fn "qFind") = .ok (Tary.qFindDef (taryCtx V ai)))
    (hlkS : lookupFun q (aryGetFieldShimName V ai f) = .ok (aryGetFieldShim V instTy ai f stT))
    (hpre : aryGetField_pre V ai f stT s.db oa i = true) (d : Nat) :
    callAt q (d + 1) m (aryGetFieldShimName V ai f)
        (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat i)]) =
      .ok (m, some (aryGetField_run V ai f stT s oa i).toAbi) := by
  unfold aryGetField_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hpre
    obtain ⟨⟨hok, hi⟩, hrowOk⟩ := hpre
    have hget : (s.db.ary (taryCtx V ai) o)[i]? = some (s.db.ary (taryCtx V ai) o)[i] :=
      List.getElem?_eq_getElem hi
    rw [hget] at hrowOk
    dsimp only at hrowOk
    cases hlf : leafOf (taryCtx V ai) V.structs (s.db.ary (taryCtx V ai) o)[i] f with
    | none => simp [hlf] at hrowOk
    | some v =>
      rw [hlf] at hrowOk
      dsimp only at hrowOk
      obtain ⟨fv, hfv⟩ := Option.isSome_iff_exists.mp hrowOk
      have hrun : aryGetField_run V ai f stT s oa i = fv := by
        simp [aryGetField_run, ho, hget, hlf, hfv]
      rw [hrun]
      obtain ⟨⟨F, hAF⟩, -, -, -, -⟩ := hA
      have hRep := hAF.ary (taryCtx V ai) (taryOwn V ai) (tary_mem V ai) o hok
      have hi32 : i < 2 ^ 32 := by have := hRep.le; have := hRep.bound; omega
      have hiU : (UInt32.ofNat i).toNat = i := u32_toNat_ofNat_lt hi32
      obtain ⟨b, hB⟩ := ary_some_of_lt ⟨F, hAF⟩ (tary_mem V ai) hok hi
      have hownAt := ownGlobOk_ownerAt V hgl ho
      have hcQF := callAt_extOf hE (tary_qfind_callAt ⟨F, hAF⟩ (tary_mem V ai) hok hownAt hlkQF
        (UInt32.ofNat i) (by rw [hiU]; exact hi) d)
      rw [hiU, hB] at hcQF
      -- Build shim frame
      let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("i", .u64 (UInt64.ofNat i))] ++
        ownLocEnv V (taryOwn V ai) oa
      have hfr : buildFrame m (aryGetFieldShim V instTy ai f stT)
          (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat i)]) =
          .ok (baseLoc ++ [("_e", .null)]) :=
        buildFrame_own_shim V ho instV
          (extraP := [("i", .scalar .u64)]) (extraV := [.u64 (UInt64.ofNat i)])
          (extraE := [("i", .u64 (UInt64.ofNat i))]) (by rfl)
          (extraL := [ptrL "_e" (taryCtx V ai).elem]) (extraInit := [("_e", .null)])
          (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
      have hownArgs := eval_ownCallExprs_gen V (instV := instV)
        (extraE := [("i", .u64 (UInt64.ofNat i))]) (extraInit := [("_e", .null)])
        hgl ho (by rfl) (tary_inl_readable V ⟨F, hAF⟩ ho hok)
      let loc0 : Env := baseLoc ++ [("_e", .null)]
      have hiGet : loc0.get? "i" = some (.u64 (UInt64.ofNat i)) := by
        have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "i" = none := by
          simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
        have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("i", .u64 (UInt64.ofNat i))]) "i" =
            some (.u64 (UInt64.ofNat i)) := by
          rw [env_get?_append_right h1]; simp [Env.get?]
        exact env_get?_append_left (env_get?_append_left h2)
      have hiEv : evalExpr (m.toStore loc0) (.cast .u32 (rv "i")) =
          .ok (.u32 (UInt32.ofNat i)) := by
        have hv := ev_var (m := m) hiGet
        change (evalExpr _ (.rd (.var "i")) >>= evalCast .u32) = _
        rw [hv]; simp [bind, Except.bind, evalCast]
      have hargs : (ownCallExprs V (taryOwn V ai) ++ [Expr.cast .u32 (rv "i")]).mapM
          (evalExpr (m.toStore loc0)) =
          .ok (argsV (taryCtx V ai) o.path ++ [Value.u32 (UInt32.ofNat i)]) := by
        rw [List.mapM_append, hownArgs]; simp [hiEv, bind, Except.bind, pure, Except.pure]
      have heNone : baseLoc.get? "_e" = none := by
        have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_e" = none := by
          simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
        have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [("i", .u64 (UInt64.ofNat i))]) "_e" = none := by
          rw [env_get?_append_right h1]; simp [Env.get?]
        rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
      have heGet : loc0.get? "_e" = some .null := by
        rw [env_get?_append_right heNone]; simp [Env.get?]
      simp only [callAt, hlkS, hfr, bind, Except.bind]
      have hbody : (aryGetFieldShim V instTy ai f stT).body =
          .seq (.call (some "_e") ((taryCtx V ai).fn "qFind")
                (ownCallExprs V (taryOwn V ai) ++ [.cast .u32 (rv "i")]))
               (.ret (some (aryGetFieldExpr stT f))) := rfl
      rw [hbody, execStmt, execAt_seq', x_call_some heGet hargs hcQF, ownEnv_set_last heNone]
      have heGet' : Env.get? (baseLoc ++ [("_e", Tary.atV (some b) i)]) "_e" = some (.ptr (Tary.elemP b i)) := by
        rw [env_get?_append_right heNone]; simp [Env.get?, Tary.atV]
      rw [hB] at hRep
      have hevRd : evalExpr (m.toStore (baseLoc ++ [("_e", Tary.atV (some b) i)]))
          (.rd (.fld (.deref "_e") f)) = .ok v :=
        ev_pq heGet' (leaf_read hRep hi hlf)
      have hevRet := eval_aryGetFieldExpr hevRd hfv
      simp only [bind, Except.bind, execAt, hevRet]
      rfl

end AryGetField

/-! ## 7. Operation 9: `arySetField` -/

section ArySetField

variable {p : Program} (V : VSch p)

def arySetFieldShimName (ai : Fin V.tarys.length) (f : Ident) : Ident :=
  s!"gs_aset_{(taryCtx V ai).fn f}"

def arySetFieldShim (instTy : Ty) (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := arySetFieldShimName V ai f
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("i", .scalar .u64), ("v", (FieldTy.scalar st).abiTy V)]
    ret    := none
    locals := ownLocals V w ++ [ptrL "_e" c.elem]
    body   := Stmt.block [
      .call (some "_e") (c.fn "qFind") (ownCallExprs V w ++ [.cast .u32 (rv "i")]),
      .assign (.fld (.deref "_e") f) (fieldSetRhs V (.scalar st))
    ] }

theorem arySetFieldShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy) :
    shimC17Ok (arySetFieldShim V instTy ai f st) = true := by
  cases st <;>
    (simp only [shimC17Ok, arySetFieldShim, fieldSetRhs, FieldTy.abiTy, funHasSpan,
      List.any_cons, List.any_append, ownParams_noSpan, ownLocals_noSpan,
      List.all_append, ownLocals_idxOk, ptrL, nul, Stmt.block, stmtLoopOk, stmtIdxOk,
      ownCallExprs_idxOk, exprIdxOk, lvalIdxOk]; rfl)

def arySetField_pre (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (db : View.State V.np V.ni) (oa : OwnArg) (i : Nat) (fv : FVal) : Bool :=
  let c := taryCtx V ai
  hasTaryLeafB V c f && fitsFTB (np := V.np) (.scalar st) fv &&
    match ownObj V (taryOwn V ai) oa with
    | some o => isOwnerB V db (taryOwn V ai) o && decide (i < (db.ary c o).length)
    | none   => false

def arySetField_run (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (s : GState V) (oa : OwnArg) (i : Nat) (fv : FVal) : GState V :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa, encFieldVal (np := V.np) (.scalar st) fv with
  | some o, some v => { s with db := V.tset s.db c o i f v }
  | _,      _      => s

def arySetField_spec (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (db db' : View.State V.np V.ni) (oa : OwnArg) (i : Nat) (fv : FVal) : Prop :=
  let c := taryCtx V ai
  ∃ o v, ownObj V (taryOwn V ai) oa = some o ∧
    encFieldVal (np := V.np) (.scalar st) fv = some v ∧
    db' = V.tset db c o i f v

private theorem encFieldVal_scalar_some {st : ScalarTy} {fv : FVal}
    (h : fitsFTB (np := V.np) (.scalar st) fv = true) :
    (encFieldVal (np := V.np) (.scalar st) fv).isSome = true := by
  cases st <;> cases fv <;> simp [fitsFTB, encFieldVal] at h ⊢

theorem arySetField_spec_holds (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (s : GState V) {oa : OwnArg} {i : Nat} {fv : FVal}
    (hpre : arySetField_pre V ai f st s.db oa i fv = true) :
    arySetField_spec V ai f st s.db (arySetField_run V ai f st s oa i fv).db oa i fv := by
  unfold arySetField_pre at hpre
  simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨_, hfits⟩, hown⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (encFieldVal_scalar_some V hfits)
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hown
  | some o => exact ⟨o, v, ho, hv, by simp [arySetField_run, ho, hv]⟩

/-- `GWf` preservation for `arySetField_run`. -/
theorem arySetField_run_gWf (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    {s : GState V} {oa : OwnArg} {i : Nat} {fv : FVal}
    (hwf : GWf V s) (hpre : arySetField_pre V ai f st s.db oa i fv = true) :
    GWf V (arySetField_run V ai f st s oa i fv) := by
  unfold arySetField_pre at hpre
  simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨_, hfits⟩, hown⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (encFieldVal_scalar_some V hfits)
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hown
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hown
    simp only [arySetField_run, ho, hv]
    exact ⟨dbInv_tset V hwf.dbInv (tary_mem V ai) hown.1 hown.2 f v, hwf.ltNext⟩

theorem arySetField_frame (ai : Fin V.tarys.length) (f : Ident) (st : ScalarTy)
    (s : GState V) (oa : OwnArg) (i : Nat) (fv : FVal) :
    SameOutside V (aryOnly_fp V ai oa) s (arySetField_run V ai f st s oa i fv) := by
  unfold arySetField_run aryOnly_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => exact SameOutside.refl _ _
  | some o =>
    cases encFieldVal (np := V.np) (.scalar st) fv with
    | none => exact SameOutside.refl _ _
    | some v => exact tset_sameOutside V i f v

/-- **`Iface`-shaped theorem for `arySetField`**:
in-place write through `qFind(i)->f = narrow(v)`, no alloc/free, never traps, preserves `GAbs`. -/
theorem arySetField_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {f : Ident} {stT : ScalarTy}
    {m : Mem} {s : GState V} {oa : OwnArg} {i : Nat} {fv : FVal} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m s)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkQF : lookupFun p ((taryCtx V ai).fn "qFind") = .ok (Tary.qFindDef (taryCtx V ai)))
    (hlkS : lookupFun q (arySetFieldShimName V ai f) = .ok (arySetFieldShim V instTy ai f stT))
    (hz : ZOk (taryCtx V ai) V.structs p)
    (hpre : arySetField_pre V ai f stT s.db oa i fv = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (arySetFieldShimName V ai f)
        (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat i), fv.toAbi]) =
        .ok (m', none) ∧
      GAbs V m' (arySetField_run V ai f stT s oa i fv) := by
  unfold arySetField_pre at hpre
  simp only [Bool.and_eq_true] at hpre
  obtain ⟨⟨hleafB, hfits⟩, hown⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (encFieldVal_scalar_some V hfits)
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hown
  | some o =>
    simp only [ho, Bool.and_eq_true, isOwnerB_iff, decide_eq_true_eq] at hown
    obtain ⟨hok, hi⟩ := hown
    obtain ⟨⟨F, hAF⟩, hal, hah, hnx, hae⟩ := hA
    have hRep := hAF.ary (taryCtx V ai) (taryOwn V ai) (tary_mem V ai) o hok
    have hi32 : i < 2 ^ 32 := by have := hRep.le; have := hRep.bound; omega
    have hiU : (UInt32.ofNat i).toNat = i := u32_toNat_ofNat_lt hi32
    obtain ⟨b, hB⟩ := ary_some_of_lt ⟨F, hAF⟩ (tary_mem V ai) hok hi
    have hownAt := ownGlobOk_ownerAt V hgl ho
    have hcQF := callAt_extOf hE (tary_qfind_callAt ⟨F, hAF⟩ (tary_mem V ai) hok hownAt hlkQF
      (UInt32.ofNat i) (by rw [hiU]; exact hi) d)
    rw [hiU, hB] at hcQF
    have hleaf := hasTaryLeafB_sound V hleafB
    have hAF' := ary_write hN hAF (tary_mem V ai) hok hB hi hleaf hz v
    -- Build shim frame
    let extraE : Env := [("i", .u64 (UInt64.ofNat i)), ("v", fv.toAbi)]
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ extraE ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (arySetFieldShim V instTy ai f stT)
        (instV :: ownArgVals V (taryOwn V ai) oa ++ [.u64 (UInt64.ofNat i), fv.toAbi]) =
        .ok (baseLoc ++ [("_e", .null)]) :=
      buildFrame_own_shim V ho instV
        (extraP := [("i", .scalar .u64), ("v", (FieldTy.scalar stT).abiTy V)])
        (extraV := [.u64 (UInt64.ofNat i), fv.toAbi])
        (extraE := extraE) (by rfl)
        (extraL := [ptrL "_e" (taryCtx V ai).elem]) (extraInit := [("_e", .null)])
        (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
    have hownArgs := eval_ownCallExprs_gen V (instV := instV) (extraE := extraE) (extraInit := [("_e", .null)])
      hgl ho (by rfl) (tary_inl_readable V ⟨F, hAF⟩ ho hok)
    let loc0 : Env := baseLoc ++ [("_e", .null)]
    let loc1 : Env := baseLoc ++ [("_e", Tary.atV (some b) i)]
    have hiGet : loc0.get? "i" = some (.u64 (UInt64.ofNat i)) := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "i" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ extraE) "i" =
          some (.u64 (UInt64.ofNat i)) := by
        rw [env_get?_append_right h1]; simp [extraE, Env.get?]
      exact env_get?_append_left (env_get?_append_left h2)
    have hiEv : evalExpr (m.toStore loc0) (.cast .u32 (rv "i")) =
        .ok (.u32 (UInt32.ofNat i)) := by
      have hv1 := ev_var (m := m) hiGet
      change (evalExpr _ (.rd (.var "i")) >>= evalCast .u32) = _
      rw [hv1]; simp [bind, Except.bind, evalCast]
    have hargs : (ownCallExprs V (taryOwn V ai) ++ [Expr.cast .u32 (rv "i")]).mapM
        (evalExpr (m.toStore loc0)) =
        .ok (argsV (taryCtx V ai) o.path ++ [Value.u32 (UInt32.ofNat i)]) := by
      rw [List.mapM_append, hownArgs]; simp [hiEv, bind, Except.bind, pure, Except.pure]
    have heNone : baseLoc.get? "_e" = none := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "_e" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ extraE) "_e" = none := by
        rw [env_get?_append_right h1]; simp [extraE, Env.get?]
      rw [env_get?_append_right h2]; exact ownLocEnv_get?_ne_oi V (by decide)
    have heGet : loc0.get? "_e" = some .null := by
      rw [env_get?_append_right heNone]; simp [Env.get?]
    have hvGet : loc1.get? "v" = some fv.toAbi := by
      have h1 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa) "v" = none := by
        simp only [Env.get?]; exact ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : Env.get? (("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ extraE) "v" = some fv.toAbi := by
        rw [env_get?_append_right h1]; simp [extraE, Env.get?]
      exact env_get?_append_left (env_get?_append_left h2)
    have hevRhs : evalExpr (m.toStore loc1) (fieldSetRhs V (.scalar stT)) = .ok v := by
      have hvVar := ev_var (m := m) hvGet
      cases stT with
      | u8 =>
        cases fv <;> simp [encFieldVal] at hv; subst hv
        change (evalExpr _ (.rd (.var "v")) >>= evalCast .u8) = _
        rw [hvVar]; simp [bind, Except.bind, evalCast, FVal.toAbi]
      | u32 =>
        cases fv <;> simp [encFieldVal] at hv; subst hv
        change (evalExpr _ (.rd (.var "v")) >>= evalCast .u32) = _
        rw [hvVar]; simp [bind, Except.bind, evalCast, FVal.toAbi]
      | u64 => cases fv <;> simp [encFieldVal] at hv; subst hv; exact hvVar
      | bool => cases fv <;> simp [encFieldVal] at hv; subst hv; exact hvVar
    have heGet' : loc1.get? "_e" = some (.ptr (Tary.elemP b i)) := by
      rw [env_get?_append_right heNone]; simp [Env.get?, Tary.atV]
    rw [hB] at hRep
    obtain ⟨e0, v0, hw0⟩ := hleaf
    have hmx : i < s.db.amax (taryCtx V ai) o := Nat.lt_of_lt_of_le hi hRep.le
    obtain ⟨w0, hw0'⟩ := Option.isSome_iff_exists.mp (((hRep.arr b rfl).1 i hmx).2 _ hw0)
    simp only [arySetField_run, ho, hv]
    refine ⟨wrP m (Tary.elemP b i) f v, ?_, ⟨F, hAF'⟩,
      (wrP_al m _ f v).trans hal, (wrP_ah m _ f v).trans hah, (wrP_next m _ f v).trans hnx,
      aryEmpty_tset V (tary_mem V ai) hok hae i f v⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (arySetFieldShim V instTy ai f stT).body =
        .seq (.call (some "_e") ((taryCtx V ai).fn "qFind")
              (ownCallExprs V (taryOwn V ai) ++ [.cast .u32 (rv "i")]))
             (.assign (.fld (.deref "_e") f) (fieldSetRhs V (.scalar stT))) := rfl
    rw [hbody, execStmt, execAt_seq', x_call_some heGet hargs hcQF, ownEnv_set_last heNone]
    simp only [bind, Except.bind]
    rw [x_set_pq heGet' hw0' hevRhs]
    rfl

end ArySetField

/-! ## 8. Operations 10 & 11: `aryRemoveLast` and `aryRemoveAll` -/

section AryRemove

variable {p : Program} (V : VSch p)

def aryRemoveLastShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "RemoveLast"}"

def aryRemoveLastShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryRemoveLastShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := none
    locals := ownLocals V w
    body   := .call none (c.fn "RemoveLast") (ownCallExprs V w) }

theorem aryRemoveLastShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryRemoveLastShim V instTy ai) = true := by
  simp only [shimC17Ok, aryRemoveLastShim, funHasSpan, List.any_cons,
    ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

def aryRemoveLast_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (taryOwn V ai) oa with
  | some o => isOwnerB V db (taryOwn V ai) o
  | none   => false

def aryRemoveLast_run (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) : GState V :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o => { st with db := V.tupd st.db c o (st.db.ary c o).dropLast (st.db.ablk c o) (st.db.amax c o) }
  | none   => st

def aryRemoveLast_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni) (oa : OwnArg) : Prop :=
  let c := taryCtx V ai
  ∃ o, ownObj V (taryOwn V ai) oa = some o ∧
    db' = V.tupd db c o (db.ary c o).dropLast (db.ablk c o) (db.amax c o)

theorem aryRemoveLast_spec_holds (ai : Fin V.tarys.length) (st : GState V) {oa : OwnArg}
    (hpre : aryRemoveLast_pre V ai st.db oa = true) :
    aryRemoveLast_spec V ai st.db (aryRemoveLast_run V ai st oa).db oa := by
  unfold aryRemoveLast_pre at hpre; unfold aryRemoveLast_run aryRemoveLast_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨o, rfl, rfl⟩

theorem aryRemoveLast_run_gWf (ai : Fin V.tarys.length) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : aryRemoveLast_pre V ai st.db oa = true) :
    GWf V (aryRemoveLast_run V ai st oa) := by
  unfold aryRemoveLast_pre at hpre; unfold aryRemoveLast_run
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    refine ⟨dbInv_tupd V hwf.dbInv (tary_mem V ai) hpre
      (fun hn => by have ⟨h0, hmx⟩ := hwf.dbInv.aryNoBlk _ _ (tary_mem V ai) o hpre hn; simp [h0, hmx])
      (fun b hb => hwf.dbInv.aryPos _ _ (tary_mem V ai) o b hpre hb)
      (Nat.le_trans (by simp [List.length_dropLast]) (hwf.dbInv.aryLe _ _ (tary_mem V ai) o hpre)), hwf.ltNext⟩

theorem aryRemoveLast_frame (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) :
    SameOutside V (aryOnly_fp V ai oa) st (aryRemoveLast_run V ai st oa) := by
  unfold aryRemoveLast_run aryOnly_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => exact SameOutside.refl _ _
  | some o => exact tupd_sameOutside V _ _ _

theorem aryRemoveLast_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkRL : lookupFun p ((taryCtx V ai).fn "RemoveLast") = .ok (Tary.removeLastDef (taryCtx V ai)))
    (hlkS : lookupFun q (aryRemoveLastShimName V ai) = .ok (aryRemoveLastShim V instTy ai))
    (hpre : aryRemoveLast_pre V ai st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (aryRemoveLastShimName V ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (m', none) ∧
      GAbs V m' (aryRemoveLast_run V ai st oa) := by
  unfold aryRemoveLast_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hownAt := ownGlobOk_ownerAt V hgl ho
    obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
      ary_removeLast_exact hN hAbs (tary_mem V ai) hpre hownAt hlkRL d
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryRemoveLastShim V instTy ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := aryRemoveLastShimName V ai) (ret := none) (body := (aryRemoveLastShim V instTy ai).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [aryRemoveLastShim, baseLoc] using h
    have hargs := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [])
      hgl ho rfl (tary_inl_readable V hAbs ho hpre)
    simp only [aryRemoveLast_run, ho]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
      aryEmpty_tupd V (tary_mem V ai) hpre hae _ _ _⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryRemoveLastShim V instTy ai).body =
        .call none ((taryCtx V ai).fn "RemoveLast") (ownCallExprs V (taryOwn V ai)) := rfl
    rw [hbody, execStmt, x_call_none hargs hcQ]
    rfl

/-- `aryRemoveAll` -/
def aryRemoveAllShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "RemoveAll"}"

def aryRemoveAllShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryRemoveAllShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := none
    locals := ownLocals V w
    body   := .call none (c.fn "RemoveAll") (ownCallExprs V w) }

theorem aryRemoveAllShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryRemoveAllShim V instTy ai) = true := by
  simp only [shimC17Ok, aryRemoveAllShim, funHasSpan, List.any_cons,
    ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

def aryRemoveAll_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (taryOwn V ai) oa with
  | some o => isOwnerB V db (taryOwn V ai) o
  | none   => false

def aryRemoveAll_run (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) : GState V :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o => { st with db := V.tupd st.db c o [] (st.db.ablk c o) (st.db.amax c o) }
  | none   => st

def aryRemoveAll_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni) (oa : OwnArg) : Prop :=
  let c := taryCtx V ai
  ∃ o, ownObj V (taryOwn V ai) oa = some o ∧
    db' = V.tupd db c o [] (db.ablk c o) (db.amax c o)

theorem aryRemoveAll_spec_holds (ai : Fin V.tarys.length) (st : GState V) {oa : OwnArg}
    (hpre : aryRemoveAll_pre V ai st.db oa = true) :
    aryRemoveAll_spec V ai st.db (aryRemoveAll_run V ai st oa).db oa := by
  unfold aryRemoveAll_pre at hpre; unfold aryRemoveAll_run aryRemoveAll_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨o, rfl, rfl⟩

theorem aryRemoveAll_run_gWf (ai : Fin V.tarys.length) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : aryRemoveAll_pre V ai st.db oa = true) :
    GWf V (aryRemoveAll_run V ai st oa) := by
  unfold aryRemoveAll_pre at hpre; unfold aryRemoveAll_run
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    refine ⟨dbInv_tupd V hwf.dbInv (tary_mem V ai) hpre
      (fun hn => ⟨rfl, (hwf.dbInv.aryNoBlk _ _ (tary_mem V ai) o hpre hn).2⟩)
      (fun b hb => hwf.dbInv.aryPos _ _ (tary_mem V ai) o b hpre hb)
      (Nat.zero_le _), hwf.ltNext⟩

theorem aryRemoveAll_frame (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) :
    SameOutside V (aryOnly_fp V ai oa) st (aryRemoveAll_run V ai st oa) := by
  unfold aryRemoveAll_run aryOnly_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => exact SameOutside.refl _ _
  | some o => exact tupd_sameOutside V _ _ _

theorem aryRemoveAll_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkRA : lookupFun p ((taryCtx V ai).fn "RemoveAll") = .ok (Tary.removeAllDef (taryCtx V ai)))
    (hlkS : lookupFun q (aryRemoveAllShimName V ai) = .ok (aryRemoveAllShim V instTy ai))
    (hpre : aryRemoveAll_pre V ai st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (aryRemoveAllShimName V ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (m', none) ∧
      GAbs V m' (aryRemoveAll_run V ai st oa) := by
  unfold aryRemoveAll_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hownAt := ownGlobOk_ownerAt V hgl ho
    obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
      ary_removeAll_exact hN hAbs (tary_mem V ai) hpre hownAt hlkRA d
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryRemoveAllShim V instTy ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := aryRemoveAllShimName V ai) (ret := none) (body := (aryRemoveAllShim V instTy ai).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [aryRemoveAllShim, baseLoc] using h
    have hargs := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [])
      hgl ho rfl (tary_inl_readable V hAbs ho hpre)
    simp only [aryRemoveAll_run, ho]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
      aryEmpty_tupd V (tary_mem V ai) hpre hae _ _ _⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryRemoveAllShim V instTy ai).body =
        .call none ((taryCtx V ai).fn "RemoveAll") (ownCallExprs V (taryOwn V ai)) := rfl
    rw [hbody, execStmt, x_call_none hargs hcQ]
    rfl

/-! ### `aryRelease` -/

def aryReleaseShimName (ai : Fin V.tarys.length) : Ident :=
  s!"gs_{(taryCtx V ai).fn "Release"}"

def aryReleaseShim (instTy : Ty) (ai : Fin V.tarys.length) : FunDef :=
  let c := taryCtx V ai
  let w := taryOwn V ai
  { name   := aryReleaseShimName V ai
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := none
    locals := ownLocals V w
    body   := .call none (c.fn "Release") (ownCallExprs V w) }

theorem aryReleaseShim_c17Ok (instTy : Ty) (ai : Fin V.tarys.length) :
    shimC17Ok (aryReleaseShim V instTy ai) = true := by
  simp only [shimC17Ok, aryReleaseShim, funHasSpan, List.any_cons,
    ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, stmtLoopOk, stmtIdxOk, ownCallExprs_idxOk]
  rfl

def aryRelease_pre (ai : Fin V.tarys.length) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (taryOwn V ai) oa with
  | some o => isOwnerB V db (taryOwn V ai) o
  | none   => false

def aryRelease_run (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) : GState V :=
  let c := taryCtx V ai
  match ownObj V (taryOwn V ai) oa with
  | some o =>
    { st with
      db := V.tupd st.db c o [] none 0
      ah := (st.db.ablk c o).elim st.ah (fun ob => .free ob :: st.ah) }
  | none => st

def aryRelease_spec (ai : Fin V.tarys.length) (db db' : View.State V.np V.ni) (oa : OwnArg) : Prop :=
  let c := taryCtx V ai
  ∃ o, ownObj V (taryOwn V ai) oa = some o ∧
    db' = V.tupd db c o [] none 0

theorem aryRelease_spec_holds (ai : Fin V.tarys.length) (st : GState V) {oa : OwnArg}
    (hpre : aryRelease_pre V ai st.db oa = true) :
    aryRelease_spec V ai st.db (aryRelease_run V ai st oa).db oa := by
  unfold aryRelease_pre at hpre; unfold aryRelease_run aryRelease_spec
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o => exact ⟨o, rfl, rfl⟩

theorem aryRelease_run_gWf (ai : Fin V.tarys.length) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : aryRelease_pre V ai st.db oa = true) :
    GWf V (aryRelease_run V ai st oa) := by
  unfold aryRelease_pre at hpre; unfold aryRelease_run
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    refine ⟨dbInv_tupd V hwf.dbInv (tary_mem V ai) hpre
      (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases h) (Nat.le_refl 0), hwf.ltNext⟩

/-- Footprint of `aryRelease`: `{.ary (taryCtx V ai) o, .alloc}`. -/
def aryRelease_fp (ai : Fin V.tarys.length) (oa : OwnArg) (sl : Slot V) : Prop :=
  match ownObj V (taryOwn V ai) oa with
  | some o => sl = .ary (taryCtx V ai) o ∨ sl = .alloc
  | none   => sl = .alloc

theorem aryRelease_frame (ai : Fin V.tarys.length) (st : GState V) (oa : OwnArg) :
    SameOutside V (aryRelease_fp V ai oa) st (aryRelease_run V ai st oa) := by
  unfold aryRelease_run aryRelease_fp
  cases ho : ownObj V (taryOwn V ai) oa with
  | none =>
    intro sl hnot
    cases sl with
    | alloc => exact absurd rfl hnot
    | pool _ | val _ _ | ix _ _ | ary _ _ | oracle => rfl
  | some o =>
    intro sl hnot
    cases sl with
    | ary c' o' =>
      have hne : ¬ (c' = taryCtx V ai ∧ o' = o) := by
        rintro ⟨rfl, rfl⟩; exact hnot (Or.inl rfl)
      simp [read, VSch.tupd, hne]
    | alloc => exact absurd (Or.inr rfl) hnot
    | pool _ | val _ _ | ix _ _ | oracle => rfl

theorem aryRelease_shim_callAt {q : Program} {instTy : Ty}
    {ai : Fin V.tarys.length} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hA : GAbs V m st)
    (hgl : ownGlobOk V (taryCtx V ai) (taryOwn V ai) = true)
    (hlkRel : lookupFun p ((taryCtx V ai).fn "Release") = .ok (Tary.releaseDef (taryCtx V ai)))
    (hlkS : lookupFun q (aryReleaseShimName V ai) = .ok (aryReleaseShim V instTy ai))
    (hpre : aryRelease_pre V ai st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (aryReleaseShimName V ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (m', none) ∧
      GAbs V m' (aryRelease_run V ai st oa) := by
  unfold aryRelease_pre at hpre
  cases ho : ownObj V (taryOwn V ai) oa with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho, isOwnerB_iff] at hpre
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hownAt := ownGlobOk_ownerAt V hgl ho
    obtain ⟨m', hcP, hAbs', hal', hnx', hah'⟩ :=
      ary_release_exact hN hAbs (tary_mem V ai) hpre hownAt hlkRel d
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (taryOwn V ai) oa ++ [] ++ ownLocEnv V (taryOwn V ai) oa
    have hfr : buildFrame m (aryReleaseShim V instTy ai) (instV :: ownArgVals V (taryOwn V ai) oa) =
        .ok (baseLoc ++ []) := by
      have h := buildFrame_own_shim V (m := m) (instTy := instTy) ho instV
        (nm := aryReleaseShimName V ai) (ret := none) (body := (aryReleaseShim V instTy ai).body)
        (extraP := []) (extraV := []) (extraE := []) rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
      simpa [aryReleaseShim, baseLoc] using h
    have hargs := eval_ownCallExprs_gen V (instV := instV) (extraE := []) (extraInit := [])
      hgl ho rfl (tary_inl_readable V hAbs ho hpre)
    simp only [aryRelease_run, ho]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah'.trans (by rw [hah]), hnx'.trans hnx,
      aryEmpty_tupd V (tary_mem V ai) hpre hae _ _ _⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (aryReleaseShim V instTy ai).body =
        .call none ((taryCtx V ai).fn "Release") (ownCallExprs V (taryOwn V ai)) := rfl
    rw [hbody, execStmt, x_call_none hargs hcQ]
    rfl

end AryRemove

end Amcc.View.GStore
