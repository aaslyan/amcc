import Amcc.View.Footprint
import Amcc.Logic.ProgExt
import Amcc.Codegen.CCompileProof

/-!
# Generic Store — Pool & Field Operations (`Amcc.View.GStoreBase`)

Implements the first four operations of `Amcc.View.GStore` (pools and scalar /
up-pointer fields) for any AMCC schema view `V : VSch p`:

1. `poolAllocMaybe (t : Fin V.np)`
2. `poolDelete (t : Fin V.np)` (both with `Unxref` and without `Unxref`)
3. `fieldGet (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)`
4. `fieldSet (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)`

For each operation we provide:
* Computable precondition `*_pre` (`Bool` on `View.State V.np V.ni`)
* Deterministic state transition `*_run` on `GState V`
* Allocator-free relational specification `*_spec` on `View.State`
* Footprint `*_fp : Slot V → Prop` and `SameOutside` frame law
* Exact run-level progress laws (for `poolAllocMaybe`)
* VLang-ABI C-subset shim `FunDef` (`_inst` first, `u64` ints, `bool`, row pointers)
* `Iface`-shaped trap-free `callAt` soundness lifted along any `ExtOf p q`
* Universal `C17Ok` preservation (`c17Ok_withShims`) and per-shim `shimC17Ok` proofs.
-/

namespace Amcc.View.GStore

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec Amcc.View Amcc.View.ExactAlloc
open Amcc.Gen.Tpool (rowP encR PoolRep ZOk NextIn)
open Codegen.CRep Codegen.CCompileProof

/-! ## 1. Program extension and universal `C17Ok` preservation for shims -/

/-- Append store shims to an AMCC-generated program. -/
def withShims (p : Program) (shims : List FunDef) : Program :=
  { p with funs := p.funs ++ shims }

/-- `p` extends to `withShims p shims` (in fact for any appended function list,
because `lookupFun` searches left-to-right and finds `p.funs` first). -/
theorem extOf_withShims (p : Program) (shims : List FunDef) :
    ExtOf p (withShims p shims) := by
  refine ⟨rfl, fun g fd hlk => ?_⟩
  simp only [lookupFun, withShims] at hlk ⊢
  cases hf : p.funs.find? (fun f => f.name == g) with
  | none => rw [hf] at hlk; cases hlk
  | some fd0 =>
    rw [hf] at hlk; cases hlk
    rw [List.find?_append, hf]
    rfl

/-- Lookup a shim `fd ∈ shims` in `withShims p shims` when all function names
are distinct (e.g. from `(withShims p shims).wf = true`). -/
theorem lookupFun_withShims_mem {p : Program} {shims : List FunDef} {fd : FunDef}
    (hnd : ((p.funs ++ shims).map FunDef.name).Pairwise (· ≠ ·))
    (hmem : fd ∈ shims) :
    lookupFun (withShims p shims) fd.name = .ok fd := by
  have hfind := pairwise_find?_of_mem (f := FunDef.name) hnd (List.mem_append_right p.funs hmem)
  simp only [lookupFun, withShims, hfind]

/-- Per-shim C17 safety obligations: span-free, all local initializers index-safe,
loop-safe, and body index-safe. -/
def shimC17Ok (fd : FunDef) : Bool :=
  !funHasSpan fd &&
  fd.locals.all (fun l => exprIdxOk l.init) &&
  stmtLoopOk fd.body &&
  stmtIdxOk fd.body

private theorem foldl_freeU8_prefix (u8tbl : List (Ident × Bool)) :
    ∀ (fs : List FunDef) (acc : List (Ident × Bool)),
      ∃ ext, fs.foldl (fun ftbl fd => ftbl ++ [(fd.name, stmtMayFreeU8 u8tbl ftbl fd.body)]) acc =
        acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | fd :: rest, acc => by
    obtain ⟨ext, hext⟩ := foldl_freeU8_prefix u8tbl rest (acc ++ [(fd.name, stmtMayFreeU8 u8tbl acc fd.body)])
    exact ⟨(fd.name, stmtMayFreeU8 u8tbl acc fd.body) :: ext, by simpa [List.foldl, List.append_assoc] using hext⟩

private theorem mem_foldl_freeU8_names (u8tbl : List (Ident × Bool)) :
    ∀ (fs : List FunDef) (acc : List (Ident × Bool)) (fd : FunDef),
      fd ∈ fs →
      ∃ b, (fd.name, b) ∈ fs.foldl (fun ftbl f => ftbl ++ [(f.name, stmtMayFreeU8 u8tbl ftbl f.body)]) acc
  | [], _, _, h => by cases h
  | f :: rest, acc, fd, h => by
    simp only [List.foldl]
    rcases List.mem_cons.mp h with rfl | hrest
    · obtain ⟨ext, hext⟩ := foldl_freeU8_prefix u8tbl rest (acc ++ [(fd.name, stmtMayFreeU8 u8tbl acc fd.body)])
      rw [hext]
      exact ⟨stmtMayFreeU8 u8tbl acc fd.body, by simp⟩
    · exact mem_foldl_freeU8_names u8tbl rest _ fd hrest

/-- **Universal `C17Ok` preservation when appending shims**: any span-free,
loop-safe, index-safe shim list appended to a `C17Ok` program preserves `C17Ok`
(assuming the extended program is well-formed). -/
theorem c17Ok_withShims {p : Program} {shims : List FunDef}
    (hc : C17Ok p = true)
    (hwf : (withShims p shims).wf = true)
    (hsh : ∀ fd ∈ shims, shimC17Ok fd = true) :
    C17Ok (withShims p shims) = true := by
  simp only [C17Ok, Bool.and_eq_true] at hc ⊢
  obtain ⟨⟨_, hfs⟩, hall⟩ := hc
  refine ⟨⟨hwf, ?_⟩, ?_⟩
  · -- `freeSpanSafe (withShims p shims) = true`
    simp only [freeSpanSafe, buildFreeU8Tbl, withShims, List.foldl_append] at hfs ⊢
    obtain ⟨ext, hext⟩ := foldl_freeU8_prefix (buildU8ArrTbl p.structs) shims
      (p.funs.foldl (fun ftbl fd => ftbl ++ [(fd.name, stmtMayFreeU8 (buildU8ArrTbl p.structs) ftbl fd.body)]) [])
    rw [hext]
    rw [List.all_append, Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true] at hfs ⊢
      intro fd hfd
      have ⟨b, hb⟩ := mem_foldl_freeU8_names (buildU8ArrTbl p.structs) p.funs [] fd hfd
      have hne : (p.funs.foldl (fun ftbl f => ftbl ++ [(f.name, stmtMayFreeU8 (buildU8ArrTbl p.structs) ftbl f.body)])
          []).find? (·.1 == fd.name) ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone (fd.name, b) hb
        simp at this
      cases hfind : (p.funs.foldl (fun ftbl f => ftbl ++ [(f.name, stmtMayFreeU8 (buildU8ArrTbl p.structs) ftbl f.body)])
          []).find? (·.1 == fd.name) with
      | none => exact absurd hfind hne
      | some entry =>
        have horig := hfs fd hfd
        rw [List.find?_append, hfind]
        simpa [hfind] using horig
    · rw [List.all_eq_true]
      intro fd hfd
      have hs := hsh fd hfd
      simp only [shimC17Ok, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [hs.1.1.1, Bool.false_and, Bool.not_false]
  · -- per-function loop & index checks
    rw [withShims, List.all_append, Bool.and_eq_true]
    refine ⟨hall, List.all_eq_true.mpr fun fd hfd => ?_⟩
    have hs := hsh fd hfd
    simp only [shimC17Ok, Bool.and_eq_true] at hs
    simp only [Bool.and_eq_true]
    exact ⟨⟨hs.1.1.2, hs.1.2⟩, hs.2⟩

/-! ## 2. Value and target types for field operations -/

/-- Target of a field read/write: either the root global (`V.g`) or a row of pool `t`. -/
inductive FTgt (np : Nat) where
  | root
  | row (t : Fin np)
  deriving DecidableEq

/-- Supported value-field types on root or pool rows. -/
inductive FieldTy (np : Nat) where
  | scalar (st : ScalarTy)
  | upptr  (pt : Fin np)
  deriving DecidableEq

/-- VLang-aligned value universe for field operations (`int` as `Nat`, `bool`, or handle `Option Nat`). -/
inductive FVal where
  | nat  (n : Nat)
  | bool (b : Bool)
  | ptr  (b : Option Nat)
  deriving DecidableEq

/-- VLang/shim ABI C-subset parameter/return type for a `FieldTy`. -/
def FieldTy.abiTy {p : Program} (V : VSch p) : FieldTy V.np → ValTy
  | .scalar .bool => .scalar .bool
  | .scalar _     => .scalar .u64
  | .upptr pt     => .ptr (.strct (V.pool pt).elem)

/-- Default fallback `FVal` of a `FieldTy` (used only outside `pre`). -/
def FieldTy.defaultFVal {np : Nat} : FieldTy np → FVal
  | .scalar .bool => .bool false
  | .scalar _     => .nat 0
  | .upptr _      => .ptr none

/-- Shim ABI encoding of `FVal` (matching `VLang.Compile.encV`: `u64`, `bool`, `encR`). -/
def FVal.toAbi : FVal → Value
  | .nat n  => .u64 (UInt64.ofNat n)
  | .bool b => .bool b
  | .ptr b  => encR b

/-- Encode an `FVal` into the field's in-memory `CSubset.Value` representation. -/
def encFieldVal {np : Nat} : FieldTy np → FVal → Option Value
  | .scalar .u8,   .nat n  => some (.u8 (UInt8.ofNat n))
  | .scalar .u32,  .nat n  => some (.u32 (UInt32.ofNat n))
  | .scalar .u64,  .nat n  => some (.u64 (UInt64.ofNat n))
  | .scalar .bool, .bool b => some (.bool b)
  | .upptr _,      .ptr b  => some (encR b)
  | _,             _       => none

/-- Decode an in-memory `CSubset.Value` of field type `ft` to its `FVal`. -/
def decFieldVal {np : Nat} : FieldTy np → Value → Option FVal
  | .scalar .u8,   .u8 x             => some (.nat x.toNat)
  | .scalar .u32,  .u32 x            => some (.nat x.toNat)
  | .scalar .u64,  .u64 x            => some (.nat x.toNat)
  | .scalar .bool, .bool b           => some (.bool b)
  | .upptr _,      .null             => some (.ptr none)
  | .upptr _,      .ptr ⟨.blk b, []⟩ => some (.ptr (some b))
  | _,             _                 => none

/-- Computable range & tag check that `fv` fits a field of type `ft`. -/
def fitsFTB {np : Nat} : FieldTy np → FVal → Bool
  | .scalar .u8,   .nat n  => decide (n < 2 ^ 8)
  | .scalar .u32,  .nat n  => decide (n < 2 ^ 32)
  | .scalar .u64,  .nat n  => decide (n < 2 ^ 64)
  | .scalar .bool, .bool _ => true
  | .upptr _,      .ptr _  => true
  | _,             _       => false

/-- Cast narrowing/widening arithmetic identities for shim ABI (`u64 ↔ u8/u32`). -/
private theorem toUInt8_ofNat_u64 (n : Nat) :
    (UInt64.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt8, BitVec.toNat_setWidth]
  change (n % 2 ^ 64) % 2 ^ 8 = n % 2 ^ 8
  exact Nat.mod_mod_of_dvd n (by decide)

private theorem toUInt32_ofNat_u64 (n : Nat) :
    (UInt64.ofNat n).toUInt32 = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_toUInt32, BitVec.toNat_setWidth]
  change (n % 2 ^ 64) % 2 ^ 32 = n % 2 ^ 32
  exact Nat.mod_mod_of_dvd n (by decide)

private theorem u8_toUInt64_eq_ofNat (x : UInt8) :
    x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toBitVec_toUInt64, BitVec.toNat_setWidth]
  rfl

private theorem u32_toUInt64_eq_ofNat (x : UInt32) :
    x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth]
  rfl

/-! ## 2B. Shared owner-argument plumbing (`OwnArg`) -/

/-- Runtime owner argument matching `w : Own np`:
* `.root` / `.rootSub f fs` ↦ `.root` (0 runtime args)
* `.rootInl f n`            ↦ `.rootInl j` (1 runtime arg: inline index `j`)
* `.rows t` / `.sub t f fs` ↦ `.row mb` (1 runtime arg: row handle)
* `.inl t f n`              ↦ `.inl mb j` (2 runtime args: row handle and inline index `j`) -/
inductive OwnArg where
  | root
  | rootInl (j : Nat)
  | row (mb : Option Nat)
  | inl (mb : Option Nat) (j : Nat)
  deriving DecidableEq

/-- Build a chain of struct-field projections `base.f₁.f₂...`. -/
def foldFld (base : LVal) (fs : List Ident) : LVal :=
  fs.foldl LVal.fld base

theorem lvalIdxOk_foldFld (base : LVal) (fs : List Ident) (h : lvalIdxOk base = true) :
    lvalIdxOk (foldFld base fs) = true := by
  induction fs generalizing base with
  | nil => exact h
  | cons a rest ih => exact ih (.fld base a) h

private theorem getPath_prefix_isSome : ∀ (v : Value) (s1 s2 : List PathStep),
    (v.getPath (s1 ++ s2)).isSome = true → (v.getPath s1).isSome = true
  | _, [], _, _ => rfl
  | v, st :: s1, s2, h => by
    simp only [List.cons_append, Value.getPath] at h ⊢
    cases hs : v.getStep st with
    | none => simp [hs] at h
    | some v' => simp only [hs] at h ⊢; exact getPath_prefix_isSome v' s1 s2 h

private theorem readPath_prefix_isSome (σ : Store) (r : Root) (s1 s2 : List PathStep)
    (h : (σ.readPath ⟨r, s1 ++ s2⟩).isSome = true) :
    (σ.readPath ⟨r, s1⟩).isSome = true := by
  simp only [Store.readPath] at h ⊢
  cases hr : σ.rootVal r with
  | none => simp [hr] at h
  | some rv => simp only [hr] at h ⊢; exact getPath_prefix_isSome rv s1 s2 h

theorem resolve_foldFld (σ : Store) :
    ∀ (fs : List Ident) (base : LVal) (p0 : Path) (suf : List PathStep),
      resolve σ base = .ok (.glb p0) →
      (σ.readPath ⟨p0.root, p0.steps ++ fs.map PathStep.fld ++ suf⟩).isSome = true →
      resolve σ (foldFld base fs) = .ok (.glb ⟨p0.root, p0.steps ++ fs.map PathStep.fld⟩)
  | [], base, p0, _, hbase, _ => by
    simpa [foldFld] using hbase
  | a :: rest, base, p0, suf, hbase, hrd => by
    have hstep : (σ.readPath ⟨p0.root, p0.steps ++ [.fld a]⟩).isSome = true := by
      have h1 : p0.steps ++ (a :: rest).map PathStep.fld ++ suf =
          (p0.steps ++ [.fld a]) ++ (rest.map PathStep.fld ++ suf) := by
        simp [List.append_assoc]
      rw [h1] at hrd
      exact readPath_prefix_isSome σ p0.root _ _ hrd
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hstep
    have hfld : resolve σ (.fld base a) = .ok (.glb ⟨p0.root, p0.steps ++ [.fld a]⟩) := by
      unfold resolve
      rw [hbase]
      simp [hv1, bind, Except.bind]
    have hrd' : (σ.readPath ⟨p0.root, (p0.steps ++ [.fld a]) ++ rest.map PathStep.fld ++ suf⟩).isSome = true := by
      simpa [List.append_assoc] using hrd
    have ih := resolve_foldFld σ rest (.fld base a) ⟨p0.root, p0.steps ++ [.fld a]⟩ suf hfld hrd'
    simpa [foldFld, List.append_assoc] using ih

section OwnPlumbing

variable {p : Program} (V : VSch p)

/-- Resolve an owner argument to its `Obj` (checking `j < n` and `j < 2^32` for inline arrays). -/
def ownObj : Own V.np → OwnArg → Option Obj
  | .root,         .root         => some (.glob V.g)
  | .rootInl f n,  .rootInl j    =>
    if j < n ∧ j < 2 ^ 32 then some (.inl (.glob V.g) f j) else none
  | .rootSub f fs, .root         => some (.sub (.glob V.g) f fs)
  | .rows _,       .row (some b) => some (.row b)
  | .inl _ f n,    .inl (some b) j =>
    if j < n ∧ j < 2 ^ 32 then some (.inl (.blk b) f j) else none
  | .sub _ f fs,   .row (some b) => some (.sub (.blk b) f fs)
  | _,             _             => none

/-- C-subset parameters after `_inst` for an owner of kind `w`. -/
def ownParams : Own V.np → List (Ident × ValTy)
  | .root | .rootSub _ _  => []
  | .rootInl _ _          => [("oidx", .scalar .u64)]
  | .rows t | .sub t _ _  => [("own", .ptr (.strct (V.pool t).elem))]
  | .inl t _ _            => [("own", .ptr (.strct (V.pool t).elem)), ("oidx", .scalar .u64)]

/-- Local variables needed by shims to narrow an inline index `oidx : u64` to `_oi : u32`. -/
def ownLocals : Own V.np → List LocalDef
  | .rootInl _ _ | .inl _ _ _ => [{ name := "_oi", ty := .scalar .u32, init := .cast .u32 (rv "oidx") }]
  | _                         => []

/-- Runtime ABI values after `instV` for an owner of kind `w`. -/
def ownArgVals : Own V.np → OwnArg → List Value
  | .root,         .root     => []
  | .rootInl _ _,  .rootInl j => [.u64 (UInt64.ofNat j)]
  | .rootSub _ _,  .root     => []
  | .rows _,       .row mb   => [encR mb]
  | .inl _ _ _,    .inl mb j => [encR mb, .u64 (UInt64.ofNat j)]
  | .sub _ _ _,    .row mb   => [encR mb]
  | _,             _         => []

/-- Argument expressions passed to AMCC's generated `<Owner>_<fld>_*` function. -/
def ownCallExprs : Own V.np → List Expr
  | .root         => []
  | .rootInl f _  => [.addr (.idx (.fld (.glob V.g) f) (.var "_oi"))]
  | .rootSub f fs => [.addr (foldFld (.glob V.g) (f :: fs))]
  | .rows _       => [rv "own"]
  | .inl _ f _    => [.addr (.idx (.fld (.deref "own") f) (.var "_oi"))]
  | .sub _ f fs   => [.addr (foldFld (.deref "own") (f :: fs))]

/-- Static check that `c.glob` agrees with owner kind `w` (`some V.g` for `.root`, `none` otherwise). -/
def ownGlobOk (c : FieldCtx) : Own V.np → Bool
  | .root => c.glob == some V.g
  | _     => c.glob.isNone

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
  | rootInl _ _ | rootSub _ _ | rows _ | inl _ _ _ | sub _ _ _ =>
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
  | rootInl _ _ | rootSub _ _ | rows _ | inl _ _ _ | sub _ _ _ =>
    simp only [ownGlobOk, Option.isNone_iff_eq_none] at hg
    rw [hg]

theorem ownGlobOk_pool (hZ : V.ZeroOk) (t : Fin V.np) :
    ownGlobOk V (V.pool t) (V.poolOwn t) = true := by
  have hg := hZ.poolGlob t
  cases hw : V.poolOwn t <;> rw [hw] at hg <;> simp [ownGlobOk, hg]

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

/-- Helper: if some field of `.inl (.glob gl) f j` is readable in `m`, then
`.addr (.idx (.fld (.glob gl) f) (.var "_oi"))` evaluates to `.ptr ⟨.glob gl, [.fld f, .idx j]⟩`. -/
theorem eval_rootInl_addr {m : Mem} {loc : Env} {gl f g : Ident} {j : Nat}
    (hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)))
    (hj : j < 2 ^ 32)
    (hrd : (rdP m (Obj.inl (.glob gl) f j).path g).isSome = true) :
    evalExpr (m.toStore loc) (.addr (.idx (.fld (.glob gl) f) (.var "_oi"))) =
      .ok (.ptr (Obj.inl (.glob gl) f j).path) := by
  have hmem : ((m.toStore []).readPath ⟨.glob gl, [.fld f, .idx j, .fld g]⟩).isSome = true := by
    simpa [rdP, readMem, fldPath, Obj.path] using hrd
  simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
  cases hglb : m.glb.get? gl with
  | none => simp [hglb] at hmem
  | some rv =>
    simp only [hglb] at hmem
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
          have hresGlb : resolve (m.toStore loc) (.glob gl) = .ok (.glb ⟨.glob gl, []⟩) := by
            simp [resolve, Mem.toStore, hglb]
          have hreadF : (m.toStore loc).readPath ⟨.glob gl, [.fld f]⟩ = some (.arr vs) := by
            simp [Store.readPath, Store.rootVal, Mem.toStore, hglb, Value.getPath, hf1]
          have hresFld : resolve (m.toStore loc) (.fld (.glob gl) f) =
              .ok (.glb ⟨.glob gl, [.fld f]⟩) := by
            unfold resolve
            rw [hresGlb]
            simp [hreadF, bind, Except.bind]
          have hevIdx : evalIndex (m.toStore loc) (.var "_oi") = .ok j := by
            simp [evalIndex, Store.getLocal, Mem.toStore, hoi, hjN]
          simp only [evalExpr, Obj.path]
          have hresIdx : resolve (m.toStore loc) (.idx (.fld (.glob gl) f) (.var "_oi")) =
              .ok (.glb ⟨.glob gl, [.fld f, .idx j]⟩) := by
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
  | .root,         .root      => []
  | .rootInl _ _,  .rootInl j => [("oidx", .u64 (UInt64.ofNat j))]
  | .rootSub _ _,  .root      => []
  | .rows _,       .row mb    => [("own", encR mb)]
  | .inl _ _ _,    .inl mb j  => [("own", encR mb), ("oidx", .u64 (UInt64.ofNat j))]
  | .sub _ _ _,    .row mb    => [("own", encR mb)]
  | _,             _          => []

/-- Owner local bindings produced by `ownLocals` for any `w` and `oa`. -/
def ownLocEnv (w : Own V.np) (oa : OwnArg) : Env :=
  match w, oa with
  | .rootInl _ _, .rootInl j => [("_oi", .u32 (UInt32.ofNat j))]
  | .inl _ _ _,   .inl _ j   => [("_oi", .u32 (UInt32.ofNat j))]
  | _,            _          => []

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
  | root | rootSub _ _ =>
    cases oa <;> simp [ownObj] at ho
    simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
  | rootInl f n =>
    cases oa with
    | rootInl j => simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
    | root | row _ | inl _ _ => simp [ownObj] at ho
  | rows t | sub t _ _ =>
    cases oa with
    | row mb =>
      cases mb <;> simp [ownObj] at ho
      simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
    | root | rootInl _ | inl _ _ => simp [ownObj] at ho
  | inl t f n =>
    cases oa with
    | inl mb j =>
      cases mb <;> simp [ownObj] at ho
      simp [bindParams, ownParams, ownArgVals, ownEnv, hex, bind, Except.bind]
    | root | rootInl _ | row _ => simp [ownObj] at ho

theorem foldl_ownLocals (m : Mem) (w : Own V.np) (oa : OwnArg) (o : Obj)
    (ho : ownObj V w oa = some o) (instV : Value) (extraE : Env) :
    (ownLocals V w).foldlM
      (fun acc ld => do let v ← evalExpr (m.toStore acc) ld.init; .ok (acc ++ [(ld.name, v)]))
      (("_inst", instV) :: ownEnv V w oa ++ extraE) =
      .ok (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa) := by
  cases w with
  | root | rootSub _ _ | rows _ | sub _ _ _ =>
    cases oa <;> simp [ownObj] at ho
    all_goals simp [ownLocals, ownLocEnv, pure, Except.pure]
  | rootInl f n =>
    cases oa with
    | rootInl j =>
      simp only [ownLocals, ownEnv, ownLocEnv, List.foldlM_cons, List.foldlM_nil]
      let e0 : Env := ("_inst", instV) :: [("oidx", .u64 (UInt64.ofNat j))] ++ extraE
      have hget : e0.get? "oidx" = some (.u64 (UInt64.ofNat j)) := by simp [e0, Env.get?]
      have hev : evalExpr (m.toStore e0) (.cast .u32 (rv "oidx")) = .ok (.u32 (UInt32.ofNat j)) := by
        have hv : evalExpr (m.toStore e0) (rv "oidx") = .ok (.u64 (UInt64.ofNat j)) := ev_var hget
        change (evalExpr _ (rv "oidx") >>= evalCast .u32) = _
        rw [hv]; simp [bind, Except.bind, evalCast]
      change (do let v ← evalExpr (m.toStore e0) (.cast .u32 (rv "oidx")); .ok (e0 ++ [("_oi", v)])) = _
      rw [hev]; rfl
    | root | row _ | inl _ _ => simp [ownObj] at ho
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
    | root | rootInl _ | row _ => simp [ownObj] at ho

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
    (hrd : ∃ g, (rdP m o.path g).isSome = true) :
    (ownCallExprs V w).mapM
      (evalExpr (m.toStore (("_inst", instV) :: ownEnv V w oa ++ extraE ++ ownLocEnv V w oa ++ extraInit))) =
      .ok (argsV c o.path) := by
  rw [ownGlobOk_argsV V hg]
  cases w with
  | root => rfl
  | rootInl f n =>
    cases oa with
    | rootInl j =>
      simp only [ownObj] at ho
      split at ho
      · rename_i hjn
        simp only [Option.some.injEq] at ho
        subst ho
        let loc : Env := ("_inst", instV) :: ownEnv V (.rootInl f n) (.rootInl j) ++ extraE ++
            ownLocEnv V (.rootInl f n) (.rootInl j) ++ extraInit
        have hoi : loc.get? "_oi" = some (.u32 (UInt32.ofNat j)) := by
          have hpre : Env.get? (("_inst", instV) :: ownEnv V (.rootInl f n) (.rootInl j) ++ extraE) "_oi" = none := by
            simp only [ownEnv, List.cons_append, Env.get?]
            simpa using hnoOi
          show Env.get? ((("_inst", instV) :: ownEnv V (.rootInl f n) (.rootInl j) ++ extraE) ++
              ownLocEnv V (.rootInl f n) (.rootInl j) ++ extraInit) "_oi" = _
          rw [List.append_assoc, env_get?_append_right hpre]
          simp [ownLocEnv, Env.get?]
        obtain ⟨g, hrg⟩ := hrd
        exact mapM_evalExpr_cons (eval_rootInl_addr hoi hjn.2 hrg) rfl
      · cases ho
    | root | row _ | inl _ _ => simp [ownObj] at ho
  | rootSub f fs =>
    cases oa <;> simp [ownObj] at ho
    subst ho
    obtain ⟨g, hrg⟩ := hrd
    let loc : Env := ("_inst", instV) :: ownEnv V (.rootSub f fs) .root ++ extraE ++
        ownLocEnv V (.rootSub f fs) .root ++ extraInit
    have hmem : ((m.toStore loc).readPath ⟨.glob V.g, (f :: fs).map PathStep.fld ++ [.fld g]⟩).isSome = true := by
      simpa [rdP, readMem, fldPath, Obj.path, Store.readPath, Store.rootVal, Mem.toStore] using hrg
    have hglb : (m.glb.get? V.g).isSome = true := by
      have h0 := readPath_prefix_isSome (m.toStore loc) (.glob V.g) [] _ hmem
      simp only [Store.readPath, Store.rootVal, Mem.toStore, Value.getPath] at h0
      cases h : m.glb.get? V.g <;> simp [h] at h0 ⊢
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp hglb
    have hbase : resolve (m.toStore loc) (.glob V.g) = .ok (.glb ⟨.glob V.g, []⟩) := by
      simp [resolve, Mem.toStore, hrv]
    have hres := resolve_foldFld (m.toStore loc) (f :: fs) (.glob V.g) ⟨.glob V.g, []⟩ [.fld g] hbase hmem
    have hev : evalExpr (m.toStore loc) (.addr (foldFld (.glob V.g) (f :: fs))) =
        .ok (.ptr (Obj.sub (.glob V.g) f fs).path) := by
      simp only [evalExpr, hres, Obj.path_sub, List.map_cons, List.nil_append, bind, Except.bind]
    exact mapM_evalExpr_cons hev rfl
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
    | root | rootInl _ | inl _ _ => simp [ownObj] at ho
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
          obtain ⟨g, hrg⟩ := hrd
          exact mapM_evalExpr_cons (eval_inl_addr hown hoi hjn.2 hrg) rfl
        · cases ho
    | root | rootInl _ | row _ => simp [ownObj] at ho
  | sub t f fs =>
    cases oa with
    | row mb =>
      cases mb with
      | none => simp [ownObj] at ho
      | some b =>
        simp only [ownObj, Option.some.injEq] at ho
        subst ho
        obtain ⟨g, hrg⟩ := hrd
        let loc : Env := ("_inst", instV) :: ownEnv V (.sub t f fs) (.row (some b)) ++ extraE ++
            ownLocEnv V (.sub t f fs) (.row (some b)) ++ extraInit
        have hown : loc.get? "own" = some (.ptr (rowP b)) := by
          simp [loc, ownEnv, Env.get?, encR]
        have hmem : ((m.toStore loc).readPath ⟨.blk b, (f :: fs).map PathStep.fld ++ [.fld g]⟩).isSome = true := by
          simpa [rdP, readMem, fldPath, Obj.path, Store.readPath, Store.rootVal, Mem.toStore] using hrg
        have hhp : (m.hp.get? b).isSome = true := by
          have h0 := readPath_prefix_isSome (m.toStore loc) (.blk b) [] _ hmem
          simp only [Store.readPath, Store.rootVal, Mem.toStore, Value.getPath] at h0
          cases h : m.hp.get? b <;> simp [h] at h0 ⊢
        obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp hhp
        have hbase : resolve (m.toStore loc) (.deref "own") = .ok (.glb (rowP b)) := by
          simp [resolve, Store.getLocal, Mem.toStore, hown, rowP, Store.rootVal, hrv]
        have hres := resolve_foldFld (m.toStore loc) (f :: fs) (.deref "own") (rowP b) [.fld g] hbase hmem
        have hev : evalExpr (m.toStore loc) (.addr (foldFld (.deref "own") (f :: fs))) =
            .ok (.ptr (Obj.sub (.blk b) f fs).path) := by
          simp only [evalExpr, hres, Obj.path_sub, rowP, List.map_cons, List.nil_append, bind, Except.bind]
        exact mapM_evalExpr_cons hev rfl
    | root | rootInl _ | inl _ _ => simp [ownObj] at ho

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
  cases w with
  | root | rootInl _ _ | rows _ | inl _ _ _ => rfl
  | rootSub f fs =>
    simp only [ownCallExprs, List.all_cons, List.all_nil, Bool.and_true, exprIdxOk]
    exact lvalIdxOk_foldFld (.glob V.g) (f :: fs) rfl
  | sub _ f fs =>
    simp only [ownCallExprs, List.all_cons, List.all_nil, Bool.and_true, exprIdxOk]
    exact lvalIdxOk_foldFld (.deref "own") (f :: fs) rfl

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

private theorem pool_inl_readable {t : Fin V.np} {po : Obj}
    {m : Mem} {db : View.State V.np V.ni}
    (hA : V.Abs m db) (hok : V.OwnerK db (V.poolOwn t) po) :
    ∃ g, (rdP m po.path g).isSome = true := by
  obtain ⟨F, hAF⟩ := hA
  exact ⟨Tpool.freeF (V.pool t), by rw [(hAF.pool t po hok).head]; rfl⟩

end OwnPlumbing

/-! ## 3. Operation 1: `poolAllocMaybe` -/

section PoolAllocMaybe

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolAllocMaybe t`. -/
def poolAllocMaybeShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "AllocMaybe"}"

/-- Calling-convention shim for `poolAllocMaybe t`: takes `_inst` + owner args,
calls `Tpool.AllocMaybe(own...)`, and returns the row pointer (or `NULL`). -/
def poolAllocMaybeShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  let w := V.poolOwn t
  { name   := poolAllocMaybeShimName V t
    params := ("_inst", .ptr instTy) :: ownParams V w
    ret    := some (.ptr (.strct (V.pool t).elem))
    locals := ownLocals V w ++ [ptrL "_r" (V.pool t).elem]
    body   := Stmt.block [
      .call (some "_r") ((V.pool t).fn "AllocMaybe") (ownCallExprs V w),
      .ret (some (rv "_r"))
    ] }

theorem poolAllocMaybeShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolAllocMaybeShim V instTy t) = true := by
  simp only [shimC17Ok, poolAllocMaybeShim, funHasSpan, List.any_cons, List.any_append,
    List.all_append, ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, ownCallExprs_idxOk,
    Stmt.block, stmtLoopOk, stmtIdxOk, ptrL, nul]
  rfl

/-- Computable precondition for `poolAllocMaybe t`: owner argument resolves to a live owner. -/
def poolAllocMaybe_pre (t : Fin V.np) (db : View.State V.np V.ni) (oa : OwnArg) : Bool :=
  match ownObj V (V.poolOwn t) oa with
  | some po => isOwnerB V db (V.poolOwn t) po
  | none    => false

/-- Deterministic state transition for `poolAllocMaybe t` on `GState V`. -/
def poolAllocMaybe_run (t : Fin V.np) (st : GState V) (oa : OwnArg) : GState V × Option Nat :=
  match ownObj V (V.poolOwn t) oa with
  | none => (st, none)
  | some po =>
    match st.db.free t po with
    | b :: _ =>
      ({ st with db := V.allocAt st.db t po b }, some b)
    | [] =>
      let req : AllocReq := ⟨.strct (V.pool t).elem, none⟩
      if st.al.grant st.ah req then
        ({ db   := V.allocAt st.db t po st.next
           al   := st.al
           ah   := .alloc req st.next :: st.ah
           next := st.next + 1 },
         some st.next)
      else
        ({ st with ah := .refuse req :: st.ah }, none)

/-- Allocator-free relational specification of `poolAllocMaybe t` on `View.State`. -/
def poolAllocMaybe_spec (t : Fin V.np) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (res : Option Nat) : Prop :=
  ∃ po, ownObj V (V.poolOwn t) oa = some po ∧
    match res with
    | some b => (∀ t', b ∉ V.allLive db t') ∧ db' = V.allocAt db t po b
    | none   => db' = db ∧ db.free t po = []

/-- Footprint of `poolAllocMaybe t` given its owner argument `oa` and result handle `res`.
Excludes `.oracle`, and touches only `pool t po`, slots owned by the freshly
allocated row `b` (`OfRow b o`), and `.alloc`. -/
def poolAllocMaybe_fp (t : Fin V.np) (oa : OwnArg) (res : Option Nat) (sl : Slot V) : Prop :=
  match ownObj V (V.poolOwn t) oa, res with
  | some po, some b =>
    sl = .pool t po ∨
    (∃ o f, sl = .val o f ∧ OfRow b o) ∨
    (∃ o f, sl = .sval o f ∧ OfRow b o) ∨
    (∃ k o, sl = .ix k o ∧ OfRow b o) ∨
    (∃ c o, sl = .ary c o ∧ OfRow b o) ∨
    sl = .alloc
  | some _, none =>
    sl = .alloc
  | none, _ =>
    False

/-- Spec law: on any well-formed state (`GWf V st`) satisfying `poolAllocMaybe_pre`,
`poolAllocMaybe_run` satisfies `poolAllocMaybe_spec` including global freshness. -/
theorem poolAllocMaybe_spec_holds (t : Fin V.np) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : poolAllocMaybe_pre V t st.db oa = true) :
    poolAllocMaybe_spec V t st.db (poolAllocMaybe_run V t st oa).1.db oa
      (poolAllocMaybe_run V t st oa).2 := by
  unfold poolAllocMaybe_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    refine ⟨po, hpo, ?_⟩
    simp only [poolAllocMaybe_run, hpo]
    cases hf : st.db.free t po with
    | cons b rest =>
      exact ⟨hwf.dbInv.free_not_allLive V (hf ▸ List.mem_cons_self ..), rfl⟩
    | nil =>
      dsimp only
      cases st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ with
      | true => exact ⟨hwf.next_not_allLive V, rfl⟩
      | false => exact ⟨rfl, rfl⟩

/-- `GWf` preservation for `poolAllocMaybe_run`. -/
theorem poolAllocMaybe_run_gWf (t : Fin V.np) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (hpre : poolAllocMaybe_pre V t st.db oa = true) :
    GWf V (poolAllocMaybe_run V t st oa).1 := by
  unfold poolAllocMaybe_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [hpo] at hpre
    have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hpre
    simp only [poolAllocMaybe_run, hpo]
    cases hf : st.db.free t po with
    | cons b rest =>
      refine ⟨dbInv_allocAt_head V hwf.dbInv hok hf, fun t' o' r hr => ?_⟩
      simp only [VSch.allocAt] at hr
      by_cases he : t' = t ∧ o' = po
      · obtain ⟨rfl, rfl⟩ := he
        simp only [and_self, if_true, hf, List.tail_cons, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact hwf.ltNext t' o' r (Or.inl (hf ▸ List.mem_cons_of_mem _ hr))
        · exact hwf.ltNext t' o' r (Or.inl (hf ▸ List.mem_cons_self ..))
        · exact hwf.ltNext t' o' r (Or.inr hr)
      · simp only [he, if_false] at hr; exact hwf.ltNext t' o' r hr
    | nil =>
      dsimp only
      split
      · refine ⟨dbInv_allocAt_fresh V hwf.dbInv hok hf
            (fun t' o' => ⟨hwf.next_not_free V t' o', hwf.next_not_live V t' o'⟩),
          fun t' o' r hr => ?_⟩
        simp only [VSch.allocAt] at hr
        by_cases he : t' = t ∧ o' = po
        · obtain ⟨rfl, rfl⟩ := he
          simp only [and_self, if_true, hf, List.tail_nil, List.not_mem_nil, false_or, List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact Nat.lt_succ_self _
          · exact Nat.lt_trans (hwf.ltNext t' o' r (Or.inr hr)) (Nat.lt_succ_self _)
        · simp only [he, if_false] at hr
          exact Nat.lt_trans (hwf.ltNext t' o' r hr) (Nat.lt_succ_self _)
      · exact ⟨hwf.dbInv, hwf.ltNext⟩

/-- Helper: `V.allocAt db t po b` leaves every slot outside `pool t po` and `OfRow b _` unchanged. -/
private theorem allocAt_sameOutside_core (t : Fin V.np) (oa : OwnArg) (po : Obj) (b : Nat)
    (hpo : ownObj V (V.poolOwn t) oa = some po) (st : GState V)
    (ah' : List AllocEv) (next' : Nat) :
    SameOutside V (poolAllocMaybe_fp V t oa (some b)) st
      { db := V.allocAt st.db t po b, al := st.al, ah := ah', next := next' } := by
  intro sl hnot
  simp only [poolAllocMaybe_fp, hpo] at hnot
  cases sl with
  | pool t' o' =>
    have hne : ¬ (t' = t ∧ o' = po) := fun ⟨e1, e2⟩ => hnot (Or.inl (by rw [e1, e2]))
    simp [read, VSch.allocAt, hne]
  | val o f =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inl ⟨o, f, rfl, h⟩))
    simp only [read, SlotVal.val.injEq]
    exact val_alloc_other hno f
  | sval o f =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inr (Or.inl ⟨o, f, rfl, h⟩)))
    simp only [read, VSch.allocAt, SlotVal.sval.injEq]
    cases o with
    | row b' =>
      have hne : b' ≠ b := hno
      simp [hne]
    | glob _ | inl _ _ _ | sub _ _ _ | elem _ _ => rfl
  | ix k o =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, rfl, h⟩))))
    simp only [read, VSch.allocAt, SlotVal.ix.injEq, true_and]
    cases o with
    | row b' =>
      have hne : b' ≠ b := hno
      simp [hne]
    | inl r a i =>
      cases r with
      | blk b' =>
        have hne : b' ≠ b := hno
        simp [hne]
      | glob _ | ro _ => simp
    | sub r f fs =>
      cases r with
      | blk b' =>
        have hne : b' ≠ b := hno
        simp [hne]
      | glob _ | ro _ => simp
    | glob _ | elem _ _ => simp
  | ary c o =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, o, rfl, h⟩)))))
    simp only [read, VSch.allocAt, SlotVal.ary.injEq]
    cases o with
    | row b' =>
      have hne : b' ≠ b := hno
      simp [hne]
    | inl r a i =>
      cases r with
      | blk b' =>
        have hne : b' ≠ b := hno
        simp [hne]
      | glob _ | ro _ => exact ⟨rfl, rfl, rfl⟩
    | sub r f fs =>
      cases r with
      | blk b' =>
        have hne : b' ≠ b := hno
        simp [hne]
      | glob _ | ro _ => exact ⟨rfl, rfl, rfl⟩
    | glob _ | elem _ _ => exact ⟨rfl, rfl, rfl⟩
  | alloc => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hnot
  | oracle => rfl

/-- Frame law for `poolAllocMaybe`: every slot outside `poolAllocMaybe_fp` is preserved. -/
theorem poolAllocMaybe_frame (t : Fin V.np) (st : GState V) (oa : OwnArg) :
    SameOutside V (poolAllocMaybe_fp V t oa (poolAllocMaybe_run V t st oa).2)
      st (poolAllocMaybe_run V t st oa).1 := by
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none =>
    simp only [poolAllocMaybe_run, hpo]
    exact SameOutside.refl _ _
  | some po =>
    simp only [poolAllocMaybe_run, hpo]
    cases hf : st.db.free t po with
    | cons b rest =>
      exact allocAt_sameOutside_core V t oa po b hpo st st.ah st.next
    | nil =>
      dsimp only
      split
      · exact allocAt_sameOutside_core V t oa po st.next hpo st _ _
      · intro sl hnot
        simp only [poolAllocMaybe_fp, hpo] at hnot
        cases sl with
        | alloc => exact absurd rfl hnot
        | pool _ _ | val _ _ | sval _ _ | ix _ _ | ary _ _ | oracle => rfl

/-! ### Run-level exact progress laws for `poolAllocMaybe` -/

theorem poolAllocMaybe_run_free (t : Fin V.np) (st : GState V) {oa : OwnArg} {po : Obj}
    {b : Nat} {rest : List Nat}
    (hpo : ownObj V (V.poolOwn t) oa = some po) (hf : st.db.free t po = b :: rest) :
    poolAllocMaybe_run V t st oa = ({ st with db := V.allocAt st.db t po b }, some b) := by
  simp [poolAllocMaybe_run, hpo, hf]

theorem poolAllocMaybe_run_empty_grant (t : Fin V.np) (st : GState V) {oa : OwnArg} {po : Obj}
    (hpo : ownObj V (V.poolOwn t) oa = some po) (hf : st.db.free t po = [])
    (hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = true) :
    poolAllocMaybe_run V t st oa =
      ({ db   := V.allocAt st.db t po st.next
         al   := st.al
         ah   := .alloc ⟨.strct (V.pool t).elem, none⟩ st.next :: st.ah
         next := st.next + 1 },
       some st.next) := by
  simp [poolAllocMaybe_run, hpo, hf, hg]

theorem poolAllocMaybe_run_empty_refuse (t : Fin V.np) (st : GState V) {oa : OwnArg} {po : Obj}
    (hpo : ownObj V (V.poolOwn t) oa = some po) (hf : st.db.free t po = [])
    (hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = false) :
    poolAllocMaybe_run V t st oa =
      ({ st with ah := .refuse ⟨.strct (V.pool t).elem, none⟩ :: st.ah }, none) := by
  simp [poolAllocMaybe_run, hpo, hf, hg]

theorem poolAllocMaybe_granted_iff (t : Fin V.np) (st : GState V) {oa : OwnArg} {po : Obj}
    (hpo : ownObj V (V.poolOwn t) oa = some po) :
    (poolAllocMaybe_run V t st oa).2.isSome = true ↔
      st.db.free t po ≠ [] ∨ st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = true := by
  simp only [poolAllocMaybe_run, hpo]
  cases hf : st.db.free t po with
  | cons b rest => simp
  | nil =>
    dsimp only
    cases hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ <;> simp

/-- **First op's `Iface`-shaped theorem (`poolAllocMaybe`)**:
calling the shim `gs_<Pool>_AllocMaybe(_inst, own...)` in any program `q` extending `p`
always succeeds without trapping, returns `encR (run st oa).2`, and preserves `GAbs`. -/
theorem poolAllocMaybe_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {oa : OwnArg} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkS : lookupFun q (poolAllocMaybeShimName V t) = .ok (poolAllocMaybeShim V instTy t))
    (hz : ZOk (V.pool t) V.structs p)
    (hpre : poolAllocMaybe_pre V t st.db oa = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolAllocMaybeShimName V t) (instV :: ownArgVals V (V.poolOwn t) oa) =
        .ok (m', some (encR (poolAllocMaybe_run V t st oa).2)) ∧
      GAbs V m' (poolAllocMaybe_run V t st oa).1 := by
  unfold poolAllocMaybe_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [hpo] at hpre
    have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hpre
    have hwf := gAbs_gWf hN.poolOrd hA
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hpo_nd : (V.ownersOf st.db (V.poolOwn t)).Nodup :=
      V.ownersOf_nodup hN.poolOrd hwf.dbInv.nodup (V.poolOwn t)
    have hpeL : ∀ t'' o, ¬ V.OwnerK st.db (V.poolOwn t'') o → st.db.live t'' o = [] :=
      fun t'' o hno => (hwf.dbInv.poolEmpty t'' o hno).1
    -- Step 1: exact `callAt p d` on AMCC's `AllocMaybe`, lifted to `q` via `ExtOf`
    have hinner : ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) =
        .ok (m', some (encR (poolAllocMaybe_run V t st oa).2)) ∧
        GAbs V m' (poolAllocMaybe_run V t st oa).1 := by
      cases hf : st.db.free t po with
      | cons b rest =>
        rw [poolAllocMaybe_run_free V t st hpo hf]
        obtain ⟨m', hc, _, hA', hal', hah', hnx'⟩ :=
          pool_allocMaybe_head_exact hN hZ hAbs hok hf hlkM hz d
        have hbl := hwf.dbInv.free_not_allLive V (hf ▸ List.mem_cons_self ..)
        exact ⟨m', hc, hA', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
          aryEmpty_allocAt V hN.poolOrd hok hpo_nd hbl hpeL hae⟩
      | nil =>
        cases hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ with
        | true =>
          rw [poolAllocMaybe_run_empty_grant V t st hpo hf hg]
          have hgm : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true := by
            rw [hal, hah]; exact hg
          obtain ⟨m', hc, _, hA', hal', hah', hnx'⟩ :=
            pool_allocMaybe_empty_grant_exact hN hZ hAbs hok hf hlkM hz hgm d
          rw [hnx] at hc hA' hah' hnx'
          have hbl := hwf.next_not_allLive V
          exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx',
            aryEmpty_allocAt V hN.poolOrd hok hpo_nd hbl hpeL hae⟩
        | false =>
          rw [poolAllocMaybe_run_empty_refuse V t st hpo hf hg]
          have hgm : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false := by
            rw [hal, hah]; exact hg
          obtain ⟨m', hc, hA', hal', hah', hnx'⟩ :=
            pool_allocMaybe_empty_refuse_exact hZ hAbs hok hf hlkM hz hgm d
          exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx'.trans hnx, hae⟩
    obtain ⟨m', hcP, hG'⟩ := hinner
    have hcQ : callAt q d m ((V.pool t).fn "AllocMaybe") (argsV (V.pool t) po.path) =
        .ok (m', some (encR (poolAllocMaybe_run V t st oa).2)) :=
      callAt_extOf hE hcP
    -- Step 2: step through the shim body in `q`
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.poolOwn t) oa ++ [] ++ ownLocEnv V (V.poolOwn t) oa
    have hfr : buildFrame m (poolAllocMaybeShim V instTy t)
        (instV :: ownArgVals V (V.poolOwn t) oa) =
        .ok (baseLoc ++ [("_r", .null)]) := by
      simpa [poolAllocMaybeShim, baseLoc] using
        buildFrame_own_shim V (m := m) (instTy := instTy) hpo instV
          (nm := poolAllocMaybeShimName V t) (ret := some (.ptr (.strct (V.pool t).elem)))
          (body := (poolAllocMaybeShim V instTy t).body)
          (extraP := []) (extraV := []) (extraE := []) rfl
          (extraL := [ptrL "_r" (V.pool t).elem]) (extraInit := [("_r", .null)])
          (by simp [ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure])
    have hnoR : baseLoc.get? "_r" = none := by
      have h1 : (ownEnv V (V.poolOwn t) oa).get? "_r" = none :=
        ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : (ownLocEnv V (V.poolOwn t) oa).get? "_r" = none :=
        ownLocEnv_get?_ne_oi V (by decide)
      simp only [baseLoc, List.append_nil, List.cons_append, Env.get?]
      split
      · rename_i heq; exact absurd heq (by decide)
      · rw [env_get?_append_right h1]; exact h2
    have hgetR : (baseLoc ++ [("_r", Value.null)]).get? "_r" = some Value.null := by
      rw [env_get?_append_right hnoR]; rfl
    have hargsEv : (ownCallExprs V (V.poolOwn t)).mapM (evalExpr (m.toStore (baseLoc ++ [("_r", Value.null)]))) =
        .ok (argsV (V.pool t) po.path) :=
      eval_ownCallExprs_gen V (ownGlobOk_pool V hZ t) hpo rfl (pool_inl_readable V hAbs hok)
    refine ⟨m', ?_, hG'⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (poolAllocMaybeShim V instTy t).body =
        .seq (.call (some "_r") ((V.pool t).fn "AllocMaybe") (ownCallExprs V (V.poolOwn t)))
             (.ret (some (rv "_r"))) := rfl
    rw [hbody, execStmt, execAt_seq']
    have hcallStep : execAt q (execStmt q d)
        (.call (some "_r") ((V.pool t).fn "AllocMaybe") (ownCallExprs V (V.poolOwn t)))
        (m.toStore (baseLoc ++ [("_r", Value.null)])) =
        .ok (m'.toStore (baseLoc ++ [("_r", encR (poolAllocMaybe_run V t st oa).2)]), .normal) := by
      have hstep := x_call_some (p := q) (d := d) (m := m) (loc := baseLoc ++ [("_r", Value.null)])
        (x := "_r") (f := (V.pool t).fn "AllocMaybe") (args := ownCallExprs V (V.poolOwn t))
        (vs := argsV (V.pool t) po.path) (v0 := Value.null) hgetR hargsEv hcQ
      rwa [ownEnv_set_last hnoR] at hstep
    rw [hcallStep]
    have hretGet : (baseLoc ++ [("_r", encR (poolAllocMaybe_run V t st oa).2)]).get? "_r" =
        some (encR (poolAllocMaybe_run V t st oa).2) := by
      rw [env_get?_append_right hnoR]; rfl
    have hretEv : evalExpr (m'.toStore (baseLoc ++ [("_r", encR (poolAllocMaybe_run V t st oa).2)]))
        (rv "_r") = .ok (encR (poolAllocMaybe_run V t st oa).2) := ev_var hretGet
    simp only [bind, Except.bind, execAt, hretEv]
    rfl

end PoolAllocMaybe

/-! ## 4. Operation 2: `poolDelete` -/

section PoolDelete

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolDelete t`. -/
def poolDeleteShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "Delete"}"

/-- Calling-convention shim for `poolDelete t`: takes `_inst`, owner args, and `row`,
calls `Tpool.Delete(own..., row)`. -/
def poolDeleteShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  let w := V.poolOwn t
  { name   := poolDeleteShimName V t
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("row", .ptr (.strct (V.pool t).elem))]
    ret    := none
    locals := ownLocals V w
    body   := .call none ((V.pool t).fn "Delete") (ownCallExprs V w ++ [rv "row"]) }

theorem poolDeleteShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolDeleteShim V instTy t) = true := by
  simp only [shimC17Ok, poolDeleteShim, funHasSpan, List.any_cons, List.any_append,
    List.all_append, ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, ownCallExprs_idxOk,
    stmtLoopOk, stmtIdxOk]
  rfl

/-- Computable precondition for `poolDelete t` on `View.State`:
owner argument resolves to a live owner `po`, row handle is non-null and live in
`db.live t po`, outside every index, every index owned by it is empty, every `Tary`
owned by it has no allocated block, and every pool owned by it is empty. -/
def poolDelete_pre (t : Fin V.np) (db : View.State V.np V.ni) (oa : OwnArg) (mb : Option Nat) : Bool :=
  match ownObj V (V.poolOwn t) oa, mb with
  | some po, some b =>
    isOwnerB V db (V.poolOwn t) po &&
    (db.live t po).contains b &&
    notInAnyIxB V db b &&
    ownedIxsEmptyB V db t b &&
    ownedTarysUnallocB V db t b &&
    ownedPoolsEmptyB V db t b
  | _, _ => false

/-- Deterministic state transition for `poolDelete t` on `GState V`. -/
def poolDelete_run (t : Fin V.np) (st : GState V) (oa : OwnArg) (mb : Option Nat) : GState V :=
  match ownObj V (V.poolOwn t) oa, mb with
  | some po, some b => { st with db := V.deallocAt st.db t po b }
  | _, _ => st

/-- Allocator-free relational specification of `poolDelete t`. -/
def poolDelete_spec (t : Fin V.np) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (mb : Option Nat) : Prop :=
  ∃ po, ownObj V (V.poolOwn t) oa = some po ∧
    match mb with
    | some b => db' = V.deallocAt db t po b
    | none   => False

/-- Footprint of `poolDelete t`: only `{pool t po}` for the owning object `po`. -/
def poolDelete_fp (t : Fin V.np) (oa : OwnArg) (sl : Slot V) : Prop :=
  match ownObj V (V.poolOwn t) oa with
  | some po => sl = .pool t po
  | none    => False

theorem poolDelete_spec_holds (t : Fin V.np) (st : GState V) {oa : OwnArg} {mb : Option Nat}
    (hpre : poolDelete_pre V t st.db oa mb = true) :
    poolDelete_spec V t st.db (poolDelete_run V t st oa mb).db oa mb := by
  unfold poolDelete_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    cases mb with
    | none => simp [hpo] at hpre
    | some b => exact ⟨po, hpo, by simp [poolDelete_run, hpo]⟩

/-- `GWf` preservation for `poolDelete_run` under `poolDelete_pre`. -/
theorem poolDelete_run_gWf (t : Fin V.np) {st : GState V} {oa : OwnArg} {mb : Option Nat}
    (hwf : GWf V st) (hpre : poolDelete_pre V t st.db oa mb = true) :
    GWf V (poolDelete_run V t st oa mb) := by
  unfold poolDelete_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    cases mb with
    | none => simp [hpo] at hpre
    | some b =>
      simp only [hpo, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨⟨⟨⟨⟨hokB, hb⟩, hnot⟩, hown0⟩, hun⟩, hownP0⟩ := hpre
      have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hokB
      have hbAll : b ∈ V.allLive st.db t := hwf.dbInv.mem_allLive_of_live V hb
      simp only [poolDelete_run, hpo]
      refine ⟨dbInv_deallocAt V hwf.dbInv hok hb
        (notInAnyIxB_of_dbInv V hwf.dbInv hnot)
        (ownedIxsEmptyB_of_dbInv V hwf.dbInv hbAll hown0)
        hun
        (ownedPoolsEmptyB_of_dbInv V hwf.dbInv hbAll hownP0), fun t' o' r hr => ?_⟩
      simp only [VSch.deallocAt] at hr
      by_cases he : t' = t ∧ o' = po
      · obtain ⟨rfl, rfl⟩ := he
        simp only [and_self, if_true, List.mem_cons] at hr
        rcases hr with (rfl | hr) | hr
        · exact hwf.ltNext t' o' r (Or.inr hb)
        · exact hwf.ltNext t' o' r (Or.inl hr)
        · exact hwf.ltNext t' o' r (Or.inr (List.mem_of_mem_erase hr))
      · simp only [he, if_false] at hr; exact hwf.ltNext t' o' r hr

/-- Frame law for `poolDelete`: only `pool t po` changes; every other pool/owner, all
fields, all indexes, all arrays, `alloc` (`ah`/`next`), and `oracle` (`al`) are preserved. -/
theorem poolDelete_frame (t : Fin V.np) (st : GState V) (oa : OwnArg) (mb : Option Nat) :
    SameOutside V (poolDelete_fp V t oa) st (poolDelete_run V t st oa mb) := by
  unfold poolDelete_run poolDelete_fp
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => exact SameOutside.refl _ _
  | some po =>
    cases mb with
    | none => exact SameOutside.refl _ _
    | some b =>
      intro sl hnot
      cases sl with
      | pool t' o' =>
        have hne : ¬ (t' = t ∧ o' = po) := fun ⟨e1, e2⟩ => hnot (by rw [e1, e2])
        simp [read, VSch.deallocAt, hne]
      | val _ _ | sval _ _ | ix _ _ | ary _ _ | alloc | oracle => rfl

/-- Leak-freedom guarantee of `poolDelete_pre`: every `Tary` owned by the
deleted row has `ablk = none`. -/
theorem poolDelete_pre_no_tary_leak {t : Fin V.np} {m : Mem} {st : GState V} {oa : OwnArg} {b : Nat}
    (hord : V.PoolOrd) (hA : GAbs V m st) (hpre : poolDelete_pre V t st.db oa (some b) = true) :
    ∀ c w o, (c, w) ∈ V.tarys → V.OwnerK st.db w o → OfRow b o → st.db.ablk c o = none := by
  unfold poolDelete_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [hpo, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    have hok : V.OwnerK st.db (V.poolOwn t) po :=
      (isOwnerB_iff V st.db (V.poolOwn t) po).mp hpre.1.1.1.1.1
    have hbAll : b ∈ V.allLive st.db t :=
      (V.mem_allLive_iff hord st.db t b).mpr ⟨po, hok, hpre.1.1.1.1.2⟩
    exact ownedTarysUnallocB_sound V hord hA.1 hbAll hpre.1.2

private theorem poolDelete_shim_wrap {q : Program} {instTy : Ty}
    {t : Fin V.np} {m m' : Mem} {db : View.State V.np V.ni}
    {oa : OwnArg} {po : Obj} {b : Nat} {instV : Value} {k : Nat}
    (hZ : V.ZeroOk) (hAbs : V.Abs m db)
    (hpo : ownObj V (V.poolOwn t) oa = some po)
    (hok : V.OwnerK db (V.poolOwn t) po)
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hcQ : callAt q k m ((V.pool t).fn "Delete") (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) = .ok (m', none)) :
    callAt q (k + 1) m (poolDeleteShimName V t)
      (instV :: ownArgVals V (V.poolOwn t) oa ++ [encR (some b)]) = .ok (m', none) := by
  let loc : Env := ("_inst", instV) :: ownEnv V (V.poolOwn t) oa ++ [("row", encR (some b))] ++
      ownLocEnv V (V.poolOwn t) oa ++ []
  have hfr : buildFrame m (poolDeleteShim V instTy t)
      (instV :: ownArgVals V (V.poolOwn t) oa ++ [encR (some b)]) = .ok loc := by
    simpa [poolDeleteShim, loc] using
      buildFrame_own_shim V (m := m) (instTy := instTy) hpo instV
        (nm := poolDeleteShimName V t) (ret := none) (body := (poolDeleteShim V instTy t).body)
        (extraP := [("row", .ptr (.strct (V.pool t).elem))])
        (extraV := [encR (some b)])
        (extraE := [("row", encR (some b))])
        rfl
        (extraL := []) (extraInit := []) (by simp [pure, Except.pure])
  have hownEv : (ownCallExprs V (V.poolOwn t)).mapM (evalExpr (m.toStore loc)) =
      .ok (argsV (V.pool t) po.path) :=
    eval_ownCallExprs_gen V (ownGlobOk_pool V hZ t) hpo (by simp [Env.get?])
      (pool_inl_readable V hAbs hok)
  have hrowGet : loc.get? "row" = some (.ptr (rowP b)) := by
    have h1 : (ownEnv V (V.poolOwn t) oa).get? "row" = none :=
      ownEnv_get?_ne_own_oidx V (by decide) (by decide)
    have hpre : Env.get? (("_inst", instV) :: ownEnv V (V.poolOwn t) oa) "row" = none := by
      simp [Env.get?, h1]
    have hre : loc = (("_inst", instV) :: ownEnv V (V.poolOwn t) oa) ++
        ([("row", encR (some b))] ++ ownLocEnv V (V.poolOwn t) oa ++ []) := by
      simp [loc, List.append_assoc]
    rw [hre, env_get?_append_right hpre]
    simp [Env.get?, encR]
  have hargs : (ownCallExprs V (V.poolOwn t) ++ [rv "row"]).mapM (evalExpr (m.toStore loc)) =
      .ok (argsV (V.pool t) po.path ++ [.ptr (rowP b)]) := by
    rw [List.mapM_append, hownEv]
    have hrowEv : ([rv "row"] : List Expr).mapM (evalExpr (m.toStore loc)) = .ok [.ptr (rowP b)] :=
      mapM_evalExpr_cons (ev_var hrowGet) rfl
    rw [hrowEv]; rfl
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (poolDeleteShim V instTy t).body =
      .call none ((V.pool t).fn "Delete") (ownCallExprs V (V.poolOwn t) ++ [rv "row"]) := rfl
  rw [hbody, execStmt, x_call_none hargs hcQ]
  rfl

/-- **`Iface`-shaped theorem for `poolDelete` (with `Unxref`)**:
never traps, preserves `GAbs`, and keeps `(al, ah, next)` unchanged. -/
theorem poolDelete_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {oa : OwnArg} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    {elem : Ident} {xs : List XrefIx}
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t)
    (hpre : poolDelete_pre V t st.db oa mb = true) (d : Nat) :
    ∃ m', callAt q (d + 2) m (poolDeleteShimName V t)
        (instV :: ownArgVals V (V.poolOwn t) oa ++ [encR mb]) = .ok (m', none) ∧
      GAbs V m' (poolDelete_run V t st oa mb) := by
  unfold poolDelete_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    cases mb with
    | none => simp [hpo] at hpre
    | some b =>
      have hwf := gAbs_gWf hN.poolOrd hA
      obtain ⟨hAbs, hal, hah, hnx, -⟩ := hA
      simp only [hpo, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨⟨⟨⟨⟨hokB, hb⟩, hnot⟩, hown0⟩, hun⟩, hownP0⟩ := hpre
      have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hokB
      have hbAll : b ∈ V.allLive st.db t := hwf.dbInv.mem_allLive_of_live V hb
      have hownP0' := ownedPoolsEmptyB_sound V hN.poolOrd hAbs hbAll hownP0
      obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
        pool_delete_exact hN hZ hAbs hok hflat hn hz hb
          (notInAnyIxB_sound V hAbs hnot)
          (ownedIxsEmptyB_sound V hN.poolOrd hAbs hbAll hown0)
          hownP0'
          hlkU hlkD hxs hvs d
      have hcQ := callAt_extOf hE hcP
      simp only [poolDelete_run, hpo]
      exact ⟨m', poolDelete_shim_wrap V hZ hAbs hpo hok hlkS hcQ,
        hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
        aryEmpty_deallocAt V hwf.dbInv hok hb hun hownP0'⟩

/-- **`Iface`-shaped theorem for `poolDelete` (without `Unxref`)**:
for pools whose element struct has no xrefs. -/
theorem poolDelete_noUnxref_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {oa : OwnArg} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) none))
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hpre : poolDelete_pre V t st.db oa mb = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolDeleteShimName V t)
        (instV :: ownArgVals V (V.poolOwn t) oa ++ [encR mb]) = .ok (m', none) ∧
      GAbs V m' (poolDelete_run V t st oa mb) := by
  unfold poolDelete_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    cases mb with
    | none => simp [hpo] at hpre
    | some b =>
      have hwf := gAbs_gWf hN.poolOrd hA
      obtain ⟨hAbs, hal, hah, hnx, -⟩ := hA
      simp only [hpo, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
      obtain ⟨⟨⟨⟨⟨hokB, hb⟩, hnot⟩, hown0⟩, hun⟩, hownP0⟩ := hpre
      have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hokB
      have hbAll : b ∈ V.allLive st.db t := hwf.dbInv.mem_allLive_of_live V hb
      have hownP0' := ownedPoolsEmptyB_sound V hN.poolOrd hAbs hbAll hownP0
      obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
        pool_delete_noUnxref_exact hN hZ hAbs hok hflat hn hz hb
          (notInAnyIxB_sound V hAbs hnot)
          (ownedIxsEmptyB_sound V hN.poolOrd hAbs hbAll hown0)
          hownP0'
          hlkD d
      have hcQ := callAt_extOf hE hcP
      simp only [poolDelete_run, hpo]
      exact ⟨m', poolDelete_shim_wrap V hZ hAbs hpo hok hlkS hcQ,
        hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx,
        aryEmpty_deallocAt V hwf.dbInv hok hb hun hownP0'⟩

end PoolDelete

/-! ## 4B. Operation 2B: `poolReserve` -/

section PoolReserve

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolReserve t`. -/
def poolReserveShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "Reserve"}"

/-- Calling-convention shim for `poolReserve t`: takes `(_inst, own..., n : u64)`, calls
`Tpool.Reserve(own..., (uint32_t) n)`, and returns `(uint64_t) k`. -/
def poolReserveShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  let w := V.poolOwn t
  { name   := poolReserveShimName V t
    params := ("_inst", .ptr instTy) :: ownParams V w ++ [("n", .scalar .u64)]
    ret    := some (.scalar .u64)
    locals := ownLocals V w ++ [u32L "_k"]
    body   := Stmt.block [
      .call (some "_k") ((V.pool t).fn "Reserve") (ownCallExprs V w ++ [.cast .u32 (rv "n")]),
      .ret (some (.cast .u64 (rv "_k")))
    ] }

theorem poolReserveShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolReserveShim V instTy t) = true := by
  simp only [shimC17Ok, poolReserveShim, funHasSpan, List.any_cons, List.any_append,
    List.all_append, ownParams_noSpan, ownLocals_noSpan, ownLocals_idxOk, ownCallExprs_idxOk,
    Stmt.block, stmtLoopOk, stmtIdxOk, exprIdxOk, u32L, LocalDef.zeroed]
  rfl

/-- Computable precondition for `poolReserve t`: owner is live and `n < 2^32`. -/
def poolReserve_pre (t : Fin V.np) (db : View.State V.np V.ni) (oa : OwnArg) (n : Nat) : Bool :=
  match ownObj V (V.poolOwn t) oa with
  | some po => isOwnerB V db (V.poolOwn t) po && decide (n < 2 ^ 32)
  | none    => false

/-- Deterministic state transition for `poolReserve t oa n`: pushes `k ≤ n` fresh rows
(`freshRows st.next k`) onto `st.db.free t po` and returns `(st', k)`. -/
def poolReserve_run (t : Fin V.np) (st : GState V) (oa : OwnArg) (n : Nat) : GState V × Nat :=
  match ownObj V (V.poolOwn t) oa with
  | none => (st, 0)
  | some po =>
    let res := poolReserveSim st.al (V.pool t).elem n st.ah st.next
    let fresh := freshRows st.next res.1
    ({ db   := poolReserveDb V st.db t po fresh
       al   := st.al
       ah   := res.2.1
       next := res.2.2 },
     res.1)

/-- Allocator-free postcondition of `poolReserve t oa n`: returns `k ≤ n` and prepends
`k` distinct fresh rows (not in any pool's free or live list) onto `db.free t po`. -/
def poolReserve_spec (t : Fin V.np) (db db' : View.State V.np V.ni)
    (oa : OwnArg) (n k : Nat) : Prop :=
  ∃ po, ownObj V (V.poolOwn t) oa = some po ∧
    k ≤ n ∧
    ∃ fresh : List Nat,
      fresh.length = k ∧
      fresh.Nodup ∧
      (∀ b ∈ fresh, ∀ t' o', b ∉ db.free t' o' ∧ b ∉ db.live t' o') ∧
      db' = poolReserveDb V db t po fresh

/-- Footprint of `poolReserve t oa`: `{.pool t po, .alloc}`. -/
def poolReserve_fp (t : Fin V.np) (oa : OwnArg) (sl : Slot V) : Prop :=
  match ownObj V (V.poolOwn t) oa with
  | some po => sl = .pool t po ∨ sl = .alloc
  | none    => False

theorem poolReserve_spec_holds (t : Fin V.np) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (n : Nat) (hpre : poolReserve_pre V t st.db oa n = true) :
    poolReserve_spec V t st.db (poolReserve_run V t st oa n).1.db oa n
      (poolReserve_run V t st oa n).2 := by
  unfold poolReserve_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [poolReserve_run, poolReserve_spec, hpo]
    refine ⟨po, rfl, poolReserveSim_le st.al (V.pool t).elem n st.ah st.next,
      freshRows st.next (poolReserveSim st.al (V.pool t).elem n st.ah st.next).1,
      freshRows_length _ _, freshRows_nodup _ _, fun b hb t' o' => ?_, rfl⟩
    have hge := (mem_freshRows_iff.mp hb).1
    exact ⟨fun hf => Nat.not_lt.mpr hge (hwf.ltNext t' o' b (Or.inl hf)),
           fun hl => Nat.not_lt.mpr hge (hwf.ltNext t' o' b (Or.inr hl))⟩

theorem poolReserve_run_gWf (t : Fin V.np) {st : GState V} {oa : OwnArg}
    (hwf : GWf V st) (n : Nat) (hpre : poolReserve_pre V t st.db oa n = true) :
    GWf V (poolReserve_run V t st oa n).1 := by
  unfold poolReserve_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [hpo, Bool.and_eq_true] at hpre
    have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hpre.1
    simp only [poolReserve_run, hpo]
    let res := poolReserveSim st.al (V.pool t).elem n st.ah st.next
    have hnx : res.2.2 = st.next + res.1 := poolReserveSim_next st.al (V.pool t).elem n st.ah st.next
    have hfresh : ∀ b ∈ freshRows st.next res.1, ∀ t' o', b ∉ st.db.free t' o' ∧ b ∉ st.db.live t' o' := by
      intro b hb t' o'
      have hge := (mem_freshRows_iff.mp hb).1
      exact ⟨fun hf => Nat.not_lt.mpr hge (hwf.ltNext t' o' b (Or.inl hf)),
             fun hl => Nat.not_lt.mpr hge (hwf.ltNext t' o' b (Or.inr hl))⟩
    refine ⟨dbInv_poolReserve V hwf.dbInv hok (freshRows_nodup _ _) hfresh, fun t' o' b hb => ?_⟩
    dsimp only
    rw [hnx]
    rcases hb with hf | hl
    · simp only [poolReserveDb] at hf
      by_cases he : t' = t ∧ o' = po
      · obtain ⟨rfl, rfl⟩ := he
        simp only [beq_self_eq_true, Bool.and_self, if_true, List.mem_append] at hf
        rcases hf with h1 | h2
        · exact (mem_freshRows_iff.mp h1).2
        · have := hwf.ltNext t' o' b (Or.inl h2); omega
      · have hbeq : (t' == t && o' == po) = false := by
          by_cases ht : t' = t
          · subst ht; have ho : o' ≠ po := fun e => he ⟨rfl, e⟩
            simp [beq_eq_false_iff_ne.mpr ho]
          · simp [beq_eq_false_iff_ne.mpr ht]
        simp only [hbeq, Bool.false_eq_true, if_false] at hf
        have := hwf.ltNext t' o' b (Or.inl hf); omega
    · have := hwf.ltNext t' o' b (Or.inr hl); omega

theorem poolReserve_frame (t : Fin V.np) (st : GState V) (oa : OwnArg) (n : Nat) :
    SameOutside V (poolReserve_fp V t oa) st (poolReserve_run V t st oa n).1 := by
  unfold poolReserve_run poolReserve_fp
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => exact SameOutside.refl _ _
  | some po =>
    intro sl hnot
    cases sl with
    | pool t' o' =>
      have hne : ¬ (t' = t ∧ o' = po) := fun ⟨e1, e2⟩ => hnot (Or.inl (by rw [e1, e2]))
      simp only [read, poolReserveDb, SlotVal.pool.injEq, true_and]
      split
      · rename_i heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd heq hne
      · rfl
    | alloc => exact absurd (Or.inr rfl) hnot
    | val _ _ | sval _ _ | ix _ _ | ary _ _ | oracle => rfl

/-- **`Iface`-shaped theorem for `poolReserve t oa n`**: always succeeds without trapping,
returns `(uint64_t) k`, and preserves `GAbs`. -/
theorem poolReserve_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {oa : OwnArg} {n : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    (hlkR : lookupFun p ((V.pool t).fn "Reserve") = .ok (Tpool.reserveDef (V.pool t)))
    (hlkS : lookupFun q (poolReserveShimName V t) = .ok (poolReserveShim V instTy t))
    (hpre : poolReserve_pre V t st.db oa n = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolReserveShimName V t)
        (instV :: ownArgVals V (V.poolOwn t) oa ++ [.u64 (UInt64.ofNat n)]) =
        .ok (m', some (.u64 (UInt64.ofNat (poolReserve_run V t st oa n).2))) ∧
      GAbs V m' (poolReserve_run V t st oa n).1 := by
  unfold poolReserve_pre at hpre
  cases hpo : ownObj V (V.poolOwn t) oa with
  | none => simp [hpo] at hpre
  | some po =>
    simp only [hpo, Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨hokB, hnLt⟩ := hpre
    have hok : V.OwnerK st.db (V.poolOwn t) po := (isOwnerB_iff V st.db (V.poolOwn t) po).mp hokB
    obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
    have hn32 : (UInt32.ofNat n).toNat = n := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hnLt
    obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
      pool_reserve_exact hN hZ hAbs hok hn hz hlkR (UInt32.ofNat n) d
    rw [hal, hah, hnx, hn32] at hcP hAbs' hah' hnx'
    have hcQ := callAt_extOf hE hcP
    let baseLoc : Env := ("_inst", instV) :: ownEnv V (V.poolOwn t) oa ++
        [("n", Value.u64 (UInt64.ofNat n))] ++ ownLocEnv V (V.poolOwn t) oa
    have hfr : buildFrame m (poolReserveShim V instTy t)
        (instV :: ownArgVals V (V.poolOwn t) oa ++ [Value.u64 (UInt64.ofNat n)]) =
        .ok (baseLoc ++ [("_k", Value.u32 0)]) :=
      buildFrame_own_shim V hpo instV
        (extraP := [("n", .scalar .u64)])
        (extraV := [Value.u64 (UInt64.ofNat n)])
        (extraE := [("n", Value.u64 (UInt64.ofNat n))])
        rfl
        (extraL := [u32L "_k"]) (extraInit := [("_k", Value.u32 0)])
        (by simp [u32L, LocalDef.zeroed, evalExpr, bind, Except.bind, pure, Except.pure])
    have hnoK : baseLoc.get? "_k" = none := by
      have h1 : (ownEnv V (V.poolOwn t) oa).get? "_k" = none :=
        ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have h2 : (ownLocEnv V (V.poolOwn t) oa).get? "_k" = none :=
        ownLocEnv_get?_ne_oi V (by decide)
      have hp : Env.get? (("_inst", instV) :: ownEnv V (V.poolOwn t) oa ++
          [("n", Value.u64 (UInt64.ofNat n))]) "_k" = none := by
        simp only [List.cons_append, Env.get?]
        split
        · rename_i heq; exact absurd heq (by decide)
        · rw [env_get?_append_right h1]; rfl
      show Env.get? ((("_inst", instV) :: ownEnv V (V.poolOwn t) oa ++
          [("n", Value.u64 (UInt64.ofNat n))]) ++ ownLocEnv V (V.poolOwn t) oa) "_k" = none
      rw [env_get?_append_right hp]; exact h2
    have hgetK : (baseLoc ++ [("_k", Value.u32 0)]).get? "_k" = some (Value.u32 0) := by
      rw [env_get?_append_right hnoK]; rfl
    have hgetN : (baseLoc ++ [("_k", Value.u32 0)]).get? "n" = some (Value.u64 (UInt64.ofNat n)) := by
      have h1 : (ownEnv V (V.poolOwn t) oa).get? "n" = none :=
        ownEnv_get?_ne_own_oidx V (by decide) (by decide)
      have hp : Env.get? (("_inst", instV) :: ownEnv V (V.poolOwn t) oa) "n" = none := by
        simp [Env.get?, h1]
      have hre : baseLoc ++ [("_k", Value.u32 0)] =
          (("_inst", instV) :: ownEnv V (V.poolOwn t) oa) ++
            ([("n", Value.u64 (UInt64.ofNat n))] ++ ownLocEnv V (V.poolOwn t) oa ++ [("_k", Value.u32 0)]) := by
        simp [baseLoc, List.append_assoc]
      rw [hre, env_get?_append_right hp]; rfl
    have hownEv : (ownCallExprs V (V.poolOwn t)).mapM (evalExpr (m.toStore (baseLoc ++ [("_k", Value.u32 0)]))) =
        .ok (argsV (V.pool t) po.path) :=
      eval_ownCallExprs_gen V (ownGlobOk_pool V hZ t) hpo (by simp [Env.get?])
        (pool_inl_readable V hAbs hok)
    have hcastArg : ([Expr.cast .u32 (rv "n")] : List Expr).mapM
        (evalExpr (m.toStore (baseLoc ++ [("_k", Value.u32 0)]))) =
        .ok [Value.u32 (UInt32.ofNat n)] := by
      have hev : evalExpr (m.toStore (baseLoc ++ [("_k", Value.u32 0)]))
          (Expr.cast .u32 (rv "n")) = .ok (Value.u32 (UInt32.ofNat n)) := by
        change (evalExpr _ (.rd (.var "n")) >>= evalCast .u32) = _
        rw [ev_var hgetN]
        simp only [bind, Except.bind, evalCast, UInt64.toUInt32, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.lt_trans hnLt (by decide : 2 ^ 32 < 2 ^ 64))]
      exact mapM_evalExpr_cons hev rfl
    have hargsEv : (ownCallExprs V (V.poolOwn t) ++ [Expr.cast .u32 (rv "n")]).mapM
        (evalExpr (m.toStore (baseLoc ++ [("_k", Value.u32 0)]))) =
        .ok (argsV (V.pool t) po.path ++ [Value.u32 (UInt32.ofNat n)]) := by
      rw [List.mapM_append, hownEv, hcastArg]; rfl
    let k := (poolReserveSim st.al (V.pool t).elem n st.ah st.next).1
    have hkLe : k ≤ n := poolReserveSim_le st.al (V.pool t).elem n st.ah st.next
    have hk32 : (UInt32.ofNat k).toNat = k := by
      rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp only [poolReserve_run, hpo]
    refine ⟨m', ?_, hAbs', hal'.trans hal, hah', hnx', hae⟩
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (poolReserveShim V instTy t).body =
        .seq (.call (some "_k") ((V.pool t).fn "Reserve") (ownCallExprs V (V.poolOwn t) ++ [Expr.cast .u32 (rv "n")]))
             (.ret (some (Expr.cast .u64 (rv "_k")))) := rfl
    rw [hbody, execStmt, execAt_seq']
    have hcallStep : execAt q (execStmt q d)
        (.call (some "_k") ((V.pool t).fn "Reserve") (ownCallExprs V (V.poolOwn t) ++ [Expr.cast .u32 (rv "n")]))
        (m.toStore (baseLoc ++ [("_k", Value.u32 0)])) =
        .ok (m'.toStore (baseLoc ++ [("_k", Value.u32 (UInt32.ofNat k))]), .normal) := by
      have hstep := x_call_some (p := q) (d := d) (m := m) (loc := baseLoc ++ [("_k", Value.u32 0)])
        (x := "_k") (f := (V.pool t).fn "Reserve")
        (args := ownCallExprs V (V.poolOwn t) ++ [Expr.cast .u32 (rv "n")])
        (vs := argsV (V.pool t) po.path ++ [Value.u32 (UInt32.ofNat n)]) (v0 := Value.u32 0)
        hgetK hargsEv hcQ
      rwa [ownEnv_set_last hnoK] at hstep
    rw [hcallStep]
    have hgk : (baseLoc ++ [("_k", Value.u32 (UInt32.ofNat k))]).get? "_k" =
        some (Value.u32 (UInt32.ofNat k)) := by
      rw [env_get?_append_right hnoK]; rfl
    have hretEv : evalExpr (m'.toStore (baseLoc ++ [("_k", Value.u32 (UInt32.ofNat k))]))
        (Expr.cast .u64 (rv "_k")) = .ok (Value.u64 (UInt64.ofNat k)) := by
      change (evalExpr _ (.rd (.var "_k")) >>= evalCast .u64) = _
      rw [ev_var hgk]
      simp only [bind, Except.bind, evalCast]
      congr 1; congr 1
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toUInt64, hk32]
      exact (Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)).symm
    simp only [bind, Except.bind, execAt, hretEv]
    rfl

end PoolReserve

/-! ## 5. Field helpers (shared by `fieldGet` and `fieldSet`) -/

section FieldCommon

variable {p : Program} (V : VSch p)

/-- Target object for a field operation, given the optional row handle. -/
def tgtObj : FTgt V.np → Option Nat → Option Obj
  | .root,  _      => some (.glob V.g)
  | .row _, some b => some (.row b)
  | .row _, none   => none

/-- Runtime argument list after `_inst` for a field target (`[]` for `.root`, `[encR mb]` for `.row t`). -/
def tgtArgs : FTgt V.np → Option Nat → List Value
  | .root,  _  => []
  | .row _, mb => [encR mb]

/-- Static check that `f` is a declared value field of `tgt`. -/
def tgtHasFieldB : FTgt V.np → Ident → Bool
  | .root,  f => V.rootVals.contains f
  | .row t, f => (V.rowVals t).contains f

/-- Computable liveness check for `tgt` on `View.State`. -/
def tgtLiveB (db : View.State V.np V.ni) : FTgt V.np → Option Nat → Bool
  | .root,  _      => true
  | .row t, some b => (V.allLive db t).contains b
  | .row _, none   => false

/-- Target `LVal` used inside `fieldGet`/`fieldSet` shims. -/
def tgtLVal : FTgt V.np → Ident → LVal
  | .root,  f => .fld (.glob V.g) f
  | .row _, f => .fld (.deref "row") f

/-- Target parameter list after `_inst` in `fieldGet`/`fieldSet` shims. -/
def tgtParams : FTgt V.np → List (Ident × ValTy)
  | .root  => []
  | .row t => [("row", .ptr (.strct (V.pool t).elem))]

theorem tgt_valAt {db : View.State V.np V.ni} {tgt : FTgt V.np} {f : Ident} {arg : Option Nat} {o : Obj}
    (hf : tgtHasFieldB V tgt f = true) (hl : tgtLiveB V db tgt arg = true)
    (ho : tgtObj V tgt arg = some o) :
    V.ValAt db o f := by
  cases tgt with
  | root =>
    cases ho
    simp only [tgtHasFieldB, List.contains_eq_mem, decide_eq_true_eq] at hf
    exact ⟨rfl, hf⟩
  | row t =>
    cases arg with
    | none => cases hl
    | some b =>
      cases ho
      simp only [tgtHasFieldB, tgtLiveB, List.contains_eq_mem, decide_eq_true_eq] at hf hl
      exact ⟨t, hl, hf⟩

/-- Resolve `.fld (.glob g) f` from `rdP m ⟨.glob g, []⟩ f = some v`. -/
private theorem resolve_glob_fld {m : Mem} {loc : Env} {g f : Ident} {v : Value}
    (h : rdP m ⟨.glob g, []⟩ f = some v) :
    resolve (m.toStore loc) (.fld (.glob g) f) = .ok (.glb (fldPath ⟨.glob g, []⟩ f)) := by
  have hmem : (m.toStore loc).readPath ⟨.glob g, [.fld f]⟩ = some v := h
  simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
  cases hglb : m.glb.get? g with
  | none => simp [hglb] at hmem
  | some rv =>
    simp only [hglb] at hmem
    simp only [resolve, Mem.toStore, hglb, Store.readPath, Store.rootVal, fldPath, List.nil_append,
      hmem, bind, Except.bind]

/-- Resolve `.fld (.deref "row") f` from `loc.get? "row" = some (.ptr (rowP b))` and `rdP m (rowP b) f = some v`. -/
private theorem resolve_row_fld {m : Mem} {loc : Env} {b : Nat} {f : Ident} {v : Value}
    (hrow : loc.get? "row" = some (.ptr (rowP b)))
    (h : rdP m (rowP b) f = some v) :
    resolve (m.toStore loc) (.fld (.deref "row") f) = .ok (.glb (fldPath (rowP b) f)) := by
  have hmem : (m.toStore loc).readPath ⟨.blk b, [.fld f]⟩ = some v := h
  simp only [Store.readPath, Store.rootVal, Mem.toStore] at hmem
  cases hhp : m.hp.get? b with
  | none => simp [hhp] at hmem
  | some rv =>
    simp only [hhp] at hmem
    simp only [resolve, Store.getLocal, Mem.toStore, hrow, rowP, Store.rootVal, hhp,
      Store.readPath, fldPath, List.nil_append, hmem, bind, Except.bind]

/-- Evaluate `.rd (tgtLVal V tgt f)` in a field shim frame. -/
private theorem eval_tgt_rd {m : Mem} {loc : Env} {tgt : FTgt V.np} {arg : Option Nat}
    {o : Obj} {f : Ident} {v : Value}
    (ho : tgtObj V tgt arg = some o)
    (hrow : ∀ t b, tgt = .row t → arg = some b → loc.get? "row" = some (.ptr (rowP b)))
    (hrd : rdP m o.path f = some v) :
    evalExpr (m.toStore loc) (.rd (tgtLVal V tgt f)) = .ok v := by
  cases tgt with
  | root =>
    cases ho
    have hrp : (m.toStore loc).readPath (fldPath ⟨.glob V.g, []⟩ f) = some v := hrd
    simp only [tgtLVal, evalExpr, resolve_glob_fld hrd, readLoc, hrp, bind, Except.bind]
  | row t =>
    cases arg with
    | none => cases ho
    | some b =>
      cases ho
      have hr := hrow t b rfl rfl
      have hrp : (m.toStore loc).readPath (fldPath (rowP b) f) = some v := hrd
      simp only [tgtLVal, evalExpr, resolve_row_fld hr hrd, readLoc, hrp, bind, Except.bind]

/-- Execute `.assign (tgtLVal V tgt f) rhs` in a field shim frame, updating memory via `wrP`. -/
private theorem exec_tgt_assign {q : Program} {cc : Cl} {m : Mem} {loc : Env}
    {tgt : FTgt V.np} {arg : Option Nat} {o : Obj} {f : Ident} {v0 w : Value} {rhs : Expr}
    (ho : tgtObj V tgt arg = some o)
    (hrow : ∀ t b, tgt = .row t → arg = some b → loc.get? "row" = some (.ptr (rowP b)))
    (hrd : rdP m o.path f = some v0)
    (he : evalExpr (m.toStore loc) rhs = .ok w) :
    execAt q cc (.assign (tgtLVal V tgt f) rhs) (m.toStore loc) =
      .ok ((wrP m o.path f w).toStore loc, .normal) := by
  have hres : resolve (m.toStore loc) (tgtLVal V tgt f) = .ok (.glb (fldPath o.path f)) := by
    cases tgt with
    | root => cases ho; exact resolve_glob_fld hrd
    | row t =>
      cases arg with
      | none => cases ho
      | some b => cases ho; exact resolve_row_fld (hrow t b rfl rfl) hrd
  have hnotRo : (fldPath o.path f).root.isRo = false := by
    cases tgt with
    | root => cases ho; rfl
    | row t =>
      cases arg with
      | none => cases ho
      | some b => cases ho; rfl
  have hsteps : (fldPath o.path f).steps = [.fld f] := by
    cases tgt with
    | root => cases ho; rfl
    | row t => cases arg with | none => cases ho | some b => cases ho; rfl
  -- Direct witness that `(m.toStore []).writePath (fldPath o.path f) w` succeeds
  have hwSome : ∃ σ0, (m.toStore []).writePath (fldPath o.path f) w = some σ0 := by
    have hrp : (m.toStore []).readPath (fldPath o.path f) = some v0 :=
      (by simpa [rdP, readMem] using hrd : (fldPath o.path f).root.isRo = false ∧ _).2
    simp only [Store.readPath, hsteps] at hrp
    simp only [Store.writePath, hsteps]
    cases hrv : (m.toStore []).rootVal (fldPath o.path f).root with
    | none => simp [hrv] at hrp
    | some rv =>
      simp only [hrv] at hrp ⊢
      cases rv with
      | strct fs =>
        simp only [Value.getPath, Value.getStep] at hrp
        cases hfs : Env.get? fs f with
        | none => simp [hfs] at hrp
        | some _ =>
          exact ⟨(m.toStore []).setRoot (fldPath o.path f).root (.strct (Env.set fs f w)),
            by simp [Value.setPath, Value.setStep, Value.getStep, hfs]⟩
      | u8 _ | u32 _ | u64 _ | bool _ | null | ptr _ | arr _ | span _ _ _ =>
        simp [Value.getPath, Value.getStep] at hrp
  obtain ⟨σ0, hσ0⟩ := hwSome
  have hwrEq : wrP m o.path f w = σ0.toMem := by unfold wrP; rw [hσ0]
  have hwpLoc : (m.toStore loc).writePath (fldPath o.path f) w = some (σ0.toMem.toStore loc) := by
    unfold Store.writePath at hσ0 ⊢
    cases hrv : (m.toStore []).rootVal (fldPath o.path f).root with
    | none => rw [hrv] at hσ0; cases hσ0
    | some rv =>
      have hrv' : (m.toStore loc).rootVal (fldPath o.path f).root = some rv := by
        cases hrt : (fldPath o.path f).root <;> simpa [hrt] using hrv
      rw [hrv] at hσ0; rw [hrv']
      simp only at hσ0 ⊢
      cases hsp : rv.setPath (fldPath o.path f).steps w with
      | none => rw [hsp] at hσ0; cases hσ0
      | some rv' =>
        rw [hsp] at hσ0
        simp only [Option.some.injEq] at hσ0 ⊢
        subst hσ0
        cases (fldPath o.path f).root <;> rfl
  simp only [execAt, hres, he, writeLoc, hnotRo, Bool.false_eq_true, if_false, hwpLoc, hwrEq,
    bind, Except.bind]

end FieldCommon

/-! ## 6. Operation 3: `fieldGet` -/

section FieldGet

variable {p : Program} (V : VSch p)

/-- Shim function name for `fieldGet tgt f`. -/
def fieldGetShimName : FTgt V.np → Ident → Ident
  | .root,  f => s!"gs_get_{V.g}_{f}"
  | .row t, f => s!"gs_get_{(V.pool t).elem}_{f}"

/-- Return expression for `fieldGetShim` (widening `u8`/`u32` to `u64`). -/
def fieldGetExpr (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np) : Expr :=
  let rd := Expr.rd (tgtLVal V tgt f)
  match ft with
  | .scalar .u8  => .cast .u64 rd
  | .scalar .u32 => .cast .u64 rd
  | _            => rd

/-- Calling-convention shim for `fieldGet tgt f ft`: reads `g.f` or `row->f`,
widening `u8`/`u32` to `u64` at the ABI boundary. -/
def fieldGetShim (instTy : Ty) (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np) : FunDef :=
  { name   := fieldGetShimName V tgt f
    params := ("_inst", .ptr instTy) :: tgtParams V tgt
    ret    := some (ft.abiTy V)
    locals := []
    body   := .ret (some (fieldGetExpr V tgt f ft)) }

theorem fieldGetShim_c17Ok (instTy : Ty) (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np) :
    shimC17Ok (fieldGetShim V instTy tgt f ft) = true := by
  cases tgt <;> cases ft with
  | scalar st => cases st <;> rfl
  | upptr _   => rfl

/-- Computable precondition for `fieldGet` on `View.State`. -/
def fieldGet_pre (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (db : View.State V.np V.ni) (arg : Option Nat) : Bool :=
  tgtHasFieldB V tgt f && tgtLiveB V db tgt arg &&
    match tgtObj V tgt arg with
    | some o => (decFieldVal ft (db.val o f)).isSome
    | none   => false

/-- Deterministic read for `fieldGet` on `GState V` (pure: state unchanged). -/
def fieldGet_run (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (st : GState V) (arg : Option Nat) : FVal :=
  match tgtObj V tgt arg with
  | some o => (decFieldVal ft (st.db.val o f)).getD ft.defaultFVal
  | none   => ft.defaultFVal

/-- Allocator-free relational specification of `fieldGet`. -/
def fieldGet_spec (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (db db' : View.State V.np V.ni) (arg : Option Nat) (res : FVal) : Prop :=
  db' = db ∧
    ∃ o, tgtObj V tgt arg = some o ∧ decFieldVal ft (db.val o f) = some res

/-- Footprint of `fieldGet`: empty (`fun _ => False`). -/
def fieldGet_fp : Slot V → Prop := fun _ => False

theorem fieldGet_spec_holds (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (st : GState V) (arg : Option Nat)
    (hpre : fieldGet_pre V tgt f ft st.db arg = true) :
    fieldGet_spec V tgt f ft st.db st.db arg (fieldGet_run V tgt f ft st arg) := by
  simp only [fieldGet_pre, Bool.and_eq_true] at hpre
  cases ho : tgtObj V tgt arg with
  | none => simp [ho] at hpre
  | some o =>
    simp only [ho] at hpre
    obtain ⟨fv, hfv⟩ := Option.isSome_iff_exists.mp hpre.2
    refine ⟨rfl, o, ho, ?_⟩
    simp [fieldGet_run, ho, hfv]

theorem fieldGet_frame (st : GState V) :
    SameOutside V (fieldGet_fp V) st st := SameOutside.refl _ _

private theorem eval_fieldGetExpr {m : Mem} {loc : Env} {tgt : FTgt V.np} {f : Ident}
    {ft : FieldTy V.np} {v : Value} {fv : FVal}
    (hevRd : evalExpr (m.toStore loc) (.rd (tgtLVal V tgt f)) = .ok v)
    (hfv : decFieldVal ft v = some fv) :
    evalExpr (m.toStore loc) (fieldGetExpr V tgt f ft) = .ok fv.toAbi := by
  cases ft with
  | scalar st' =>
    cases st' with
    | u8 =>
      cases v <;> simp [decFieldVal] at hfv
      subst hfv
      change (evalExpr (m.toStore loc) (.rd (tgtLVal V tgt f)) >>= evalCast .u64) = _
      rw [hevRd]
      simp only [bind, Except.bind, evalCast, FVal.toAbi, u8_toUInt64_eq_ofNat]
    | u32 =>
      cases v <;> simp [decFieldVal] at hfv
      subst hfv
      change (evalExpr (m.toStore loc) (.rd (tgtLVal V tgt f)) >>= evalCast .u64) = _
      rw [hevRd]
      simp only [bind, Except.bind, evalCast, FVal.toAbi, u32_toUInt64_eq_ofNat]
    | u64 =>
      cases v <;> simp [decFieldVal] at hfv
      subst hfv
      simp only [fieldGetExpr, hevRd, FVal.toAbi, UInt64.ofNat_toNat]
    | bool =>
      cases v <;> simp [decFieldVal] at hfv
      subst hfv
      simp only [fieldGetExpr, hevRd, FVal.toAbi]
  | upptr pt =>
    cases v with
    | null =>
      simp only [decFieldVal, Option.some.injEq] at hfv
      subst hfv; simp only [fieldGetExpr, hevRd, FVal.toAbi, encR]
    | ptr P =>
      cases P with
      | mk rt ss =>
        cases rt <;> cases ss <;> simp [decFieldVal] at hfv
        subst hfv; simp only [fieldGetExpr, hevRd, FVal.toAbi, encR, rowP]
    | u8 _ | u32 _ | u64 _ | bool _ | strct _ | arr _ | span _ _ _ =>
      simp [decFieldVal] at hfv

/-- **`Iface`-shaped theorem for `fieldGet`**:
pure read (memory and allocator state unchanged, depth `d`, never traps). -/
theorem fieldGet_shim_callAt {q : Program} {instTy : Ty}
    {tgt : FTgt V.np} {f : Ident} {ft : FieldTy V.np}
    {m : Mem} {st : GState V} {arg : Option Nat} {instV : Value}
    (hA : GAbs V m st)
    (hlkS : lookupFun q (fieldGetShimName V tgt f) = .ok (fieldGetShim V instTy tgt f ft))
    (hpre : fieldGet_pre V tgt f ft st.db arg = true) (d : Nat) :
    callAt q d m (fieldGetShimName V tgt f) (instV :: tgtArgs V tgt arg) =
      .ok (m, some (fieldGet_run V tgt f ft st arg).toAbi) := by
  obtain ⟨⟨F, hAF⟩, -, -, -, -⟩ := hA
  simp only [fieldGet_pre, Bool.and_eq_true] at hpre
  obtain ⟨⟨hhas, hlive⟩, hdecSome⟩ := hpre
  cases ho : tgtObj V tgt arg with
  | none => simp [ho] at hdecSome
  | some o =>
    simp only [ho] at hdecSome
    obtain ⟨fv, hfv⟩ := Option.isSome_iff_exists.mp hdecSome
    have hrun : fieldGet_run V tgt f ft st arg = fv := by simp [fieldGet_run, ho, hfv]
    rw [hrun]
    have hvalAt : V.ValAt st.db o f := tgt_valAt V hhas hlive ho
    have hrd : rdP m o.path f = some (st.db.val o f) := field_read hAF hvalAt
    have hfr : ∃ loc, buildFrame m (fieldGetShim V instTy tgt f ft) (instV :: tgtArgs V tgt arg) = .ok loc ∧
        ∀ t b, tgt = .row t → arg = some b → loc.get? "row" = some (.ptr (rowP b)) := by
      cases tgt with
      | root =>
        refine ⟨[("_inst", instV)], ?_, fun _ _ h => by cases h⟩
        simp [buildFrame, bindParams, fieldGetShim, tgtParams, tgtArgs, bind, Except.bind, pure, Except.pure]
      | row t =>
        cases arg with
        | none => cases ho
        | some b =>
          refine ⟨[("_inst", instV), ("row", .ptr (rowP b))], ?_, fun _ _ _ hb => by
            cases hb; simp [Env.get?]⟩
          simp [buildFrame, bindParams, fieldGetShim, tgtParams, tgtArgs, encR, bind, Except.bind, pure, Except.pure]
    obtain ⟨loc, hfr, hrow⟩ := hfr
    have hevRd := eval_tgt_rd V ho hrow hrd
    have hevRet := eval_fieldGetExpr V hevRd hfv
    simp only [callAt, hlkS, hfr, bind, Except.bind]
    have hbody : (fieldGetShim V instTy tgt f ft).body = .ret (some (fieldGetExpr V tgt f ft)) := rfl
    rw [hbody]
    cases d <;> simp [execStmt, execAt, hevRet, bind, Except.bind]

end FieldGet

/-! ## 7. Operation 4: `fieldSet` -/

section FieldSet

variable {p : Program} (V : VSch p)

/-- Shim function name for `fieldSet tgt f`. -/
def fieldSetShimName : FTgt V.np → Ident → Ident
  | .root,  f => s!"gs_set_{V.g}_{f}"
  | .row t, f => s!"gs_set_{(V.pool t).elem}_{f}"

/-- RHS expression for `fieldSetShim` (narrowing `u64` to `u8`/`u32`). -/
def fieldSetRhs (ft : FieldTy V.np) : Expr :=
  match ft with
  | .scalar .u8  => .cast .u8 (rv "v")
  | .scalar .u32 => .cast .u32 (rv "v")
  | _            => rv "v"

/-- Calling-convention shim for `fieldSet tgt f ft`: writes `g.f` or `row->f`,
narrowing `u64` to `u8`/`u32` at the ABI boundary. -/
def fieldSetShim (instTy : Ty) (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np) : FunDef :=
  { name   := fieldSetShimName V tgt f
    params := ("_inst", .ptr instTy) :: tgtParams V tgt ++ [("v", ft.abiTy V)]
    ret    := none
    locals := []
    body   := .assign (tgtLVal V tgt f) (fieldSetRhs V ft) }

theorem fieldSetShim_c17Ok (instTy : Ty) (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np) :
    shimC17Ok (fieldSetShim V instTy tgt f ft) = true := by
  cases tgt <;> cases ft with
  | scalar st => cases st <;> rfl
  | upptr _   => rfl

/-- Computable precondition for `fieldSet` on `View.State`:
field exists on `tgt`, target is live, value fits `ft`, and either no index
touches `f` (`fieldFreeB`) or `f` is an integer key of a row currently outside
every index reading `f` (`keyWriteScalarB ∧ writeKeyOkB`). -/
def fieldSet_pre (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (db : View.State V.np V.ni) (arg : Option Nat) (fv : FVal) : Bool :=
  tgtHasFieldB V tgt f && tgtLiveB V db tgt arg && fitsFTB ft fv &&
    (V.fieldFreeB f ||
      match tgt, ft, arg with
      | .row t, .scalar st, some b => st != .bool && keyWriteScalarAtB V t st f && writeKeyOkB V db f b
      | _, _, _ => false)

/-- Deterministic state transition for `fieldSet` on `GState V`. -/
def fieldSet_run (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (st : GState V) (arg : Option Nat) (fv : FVal) : GState V :=
  match tgtObj V tgt arg, encFieldVal ft fv with
  | some o, some v => { st with db := st.db.setVal o f v }
  | _,      _      => st

/-- Allocator-free relational specification of `fieldSet`. -/
def fieldSet_spec (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (db db' : View.State V.np V.ni) (arg : Option Nat) (fv : FVal) : Prop :=
  ∃ o v, tgtObj V tgt arg = some o ∧ encFieldVal ft fv = some v ∧ db' = db.setVal o f v

/-- Footprint of `fieldSet`: `{val o f}` (for the target object `o`). -/
def fieldSet_fp (tgt : FTgt V.np) (f : Ident) (arg : Option Nat) (sl : Slot V) : Prop :=
  match tgtObj V tgt arg with
  | some o => sl = .val o f
  | none   => False

private theorem encFieldVal_of_fitsFTB {ft : FieldTy V.np} {fv : FVal}
    (h : fitsFTB ft fv = true) : (encFieldVal ft fv).isSome = true := by
  cases ft with
  | scalar st => cases st <;> cases fv <;> simp [fitsFTB, encFieldVal] at h ⊢
  | upptr pt  => cases fv <;> simp [fitsFTB, encFieldVal] at h ⊢

theorem fieldSet_spec_holds (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (st : GState V) (arg : Option Nat) (fv : FVal)
    (hpre : fieldSet_pre V tgt f ft st.db arg fv = true) :
    fieldSet_spec V tgt f ft st.db (fieldSet_run V tgt f ft st arg fv).db arg fv := by
  simp only [fieldSet_pre, Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨_, hlive⟩, hfits⟩, _⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (encFieldVal_of_fitsFTB V hfits)
  cases tgt with
  | root =>
    exact ⟨.glob V.g, v, rfl, hv, by simp [fieldSet_run, tgtObj, hv]⟩
  | row t =>
    cases arg with
    | none => cases hlive
    | some b =>
      exact ⟨.row b, v, rfl, hv, by simp [fieldSet_run, tgtObj, hv]⟩

/-- `GWf` preservation for `fieldSet_run`. -/
theorem fieldSet_run_gWf (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    {st : GState V} (hwf : GWf V st) (arg : Option Nat) (fv : FVal) :
    GWf V (fieldSet_run V tgt f ft st arg fv) := by
  unfold fieldSet_run
  cases tgtObj V tgt arg with
  | none => exact hwf
  | some o =>
    cases encFieldVal ft fv with
    | none => exact hwf
    | some v => exact ⟨dbInv_setVal V hwf.dbInv o f v, hwf.ltNext⟩

/-- Frame law for `fieldSet`: only `val o f` changes. -/
theorem fieldSet_frame (tgt : FTgt V.np) (f : Ident) (ft : FieldTy V.np)
    (st : GState V) (arg : Option Nat) (fv : FVal) :
    SameOutside V (fieldSet_fp V tgt f arg) st (fieldSet_run V tgt f ft st arg fv) := by
  unfold fieldSet_run fieldSet_fp
  cases ho : tgtObj V tgt arg with
  | none => exact SameOutside.refl _ _
  | some o =>
    cases hv : encFieldVal ft fv with
    | none => exact SameOutside.refl _ _
    | some v =>
      intro sl hnot
      cases sl with
      | val o' f' =>
        have hne : ¬ (o' = o ∧ f' = f) := fun ⟨e1, e2⟩ => hnot (by rw [e1, e2])
        simp [read, State.setVal, hne]
      | pool _ _ | sval _ _ | ix _ _ | ary _ _ | alloc | oracle => rfl

private theorem eval_fieldSetRhs {m : Mem} {loc : Env} {ft : FieldTy V.np} {fv : FVal} {v : Value}
    (hvLoc : loc.get? "v" = some fv.toAbi) (hv : encFieldVal ft fv = some v) :
    evalExpr (m.toStore loc) (fieldSetRhs V ft) = .ok v := by
  have hvVar : evalExpr (m.toStore loc) (rv "v") = .ok fv.toAbi := ev_var hvLoc
  cases ft with
  | scalar st' =>
    cases st' with
    | u8 =>
      cases fv <;> simp [encFieldVal] at hv
      subst hv
      simp only [fieldSetRhs, evalExpr, hvVar, FVal.toAbi, evalCast, toUInt8_ofNat_u64, bind, Except.bind]
    | u32 =>
      cases fv <;> simp [encFieldVal] at hv
      subst hv
      simp only [fieldSetRhs, evalExpr, hvVar, FVal.toAbi, evalCast, toUInt32_ofNat_u64, bind, Except.bind]
    | u64 =>
      cases fv <;> simp [encFieldVal] at hv
      subst hv
      exact hvVar
    | bool =>
      cases fv <;> simp [encFieldVal] at hv
      subst hv
      exact hvVar
  | upptr pt =>
    cases fv <;> simp [encFieldVal] at hv
    subst hv
    exact hvVar

/-- **`Iface`-shaped theorem for `fieldSet`**:
in-place write (never traps, depth `d`, preserves `GAbs`, keeps `(al, ah, next)` unchanged).
Works for both `fieldFree` fields (any `FieldTy`) and integer key fields (when the row
is outside every index reading `f`, under `hkn : ∀ k v, V.keyN k v = natOfV v`). -/
theorem fieldSet_shim_callAt {q : Program} {instTy : Ty}
    {tgt : FTgt V.np} {f : Ident} {ft : FieldTy V.np}
    {m : Mem} {st : GState V} {arg : Option Nat} {fv : FVal} {instV : Value}
    (hN : V.NamesOk) (hkn : ∀ k v, V.keyN k v = natOfV v) (hA : GAbs V m st)
    (hlkS : lookupFun q (fieldSetShimName V tgt f) = .ok (fieldSetShim V instTy tgt f ft))
    (hpre : fieldSet_pre V tgt f ft st.db arg fv = true) (d : Nat) :
    ∃ m', callAt q d m (fieldSetShimName V tgt f) (instV :: tgtArgs V tgt arg ++ [fv.toAbi]) =
        .ok (m', none) ∧
      GAbs V m' (fieldSet_run V tgt f ft st arg fv) := by
  obtain ⟨⟨F, hAF⟩, hal, hah, hnx, hae⟩ := hA
  simp only [fieldSet_pre, Bool.and_eq_true] at hpre
  obtain ⟨⟨⟨hhas, hlive⟩, hfits⟩, hwkB⟩ := hpre
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (encFieldVal_of_fitsFTB V hfits)
  have hoEx : ∃ o, tgtObj V tgt arg = some o := by
    cases tgt with
    | root => exact ⟨.glob V.g, rfl⟩
    | row t => cases arg with | none => cases hlive | some b => exact ⟨.row b, rfl⟩
  obtain ⟨o, ho⟩ := hoEx
  have hrun : fieldSet_run V tgt f ft st arg fv = { st with db := st.db.setVal o f v } := by
    simp [fieldSet_run, ho, hv]
  rw [hrun]
  have hvalAt : V.ValAt st.db o f := tgt_valAt V hhas hlive ho
  have hrd : rdP m o.path f = some (st.db.val o f) := field_read hAF hvalAt
  -- Discharge `V.WriteOk st.db o f v`
  have hWriteOk : V.WriteOk st.db o f v := by
    rcases Bool.or_eq_true _ _ |>.mp hwkB with hfree | hkey
    · exact V.writeOk_of_free (V.fieldFree_of hfree) st.db o v
    · cases tgt with
      | root => cases hkey
      | row t =>
        cases ft with
        | upptr _ => cases hkey
        | scalar st' =>
          cases arg with
          | none => cases hkey
          | some b =>
            cases ho
            simp only [Bool.and_eq_true, bne_iff_ne] at hkey
            obtain ⟨⟨hne, hks⟩, hwo⟩ := hkey
            have hvEnc : ∃ n, v = encScalarNat st' n := by
              cases st' with
              | bool => exact absurd rfl hne
              | u8 => cases fv <;> simp [encFieldVal] at hv; subst hv; exact ⟨_, rfl⟩
              | u32 => cases fv <;> simp [encFieldVal] at hv; subst hv; exact ⟨_, rfl⟩
              | u64 => cases fv <;> simp [encFieldVal] at hv; subst hv; exact ⟨_, rfl⟩
            obtain ⟨n, rfl⟩ := hvEnc
            have hbt : b ∈ V.allLive st.db t := by
              simpa [tgtLiveB, List.contains_iff_mem] using hlive
            exact writeOk_of_scalarAt V hN hAF hne hks hkn hbt (writeKeyOkB_sound V ⟨F, hAF⟩ hwo) n
  have hAF' : V.AbsF (wrP m o.path f v) (st.db.setVal o f v) F :=
    field_writeW hN hAF hvalAt hWriteOk
  have hfr : ∃ loc, buildFrame m (fieldSetShim V instTy tgt f ft)
      (instV :: tgtArgs V tgt arg ++ [fv.toAbi]) = .ok loc ∧
      loc.get? "v" = some fv.toAbi ∧
      ∀ t b, tgt = .row t → arg = some b → loc.get? "row" = some (.ptr (rowP b)) := by
    cases tgt with
    | root =>
      refine ⟨[("_inst", instV), ("v", fv.toAbi)], ?_, by simp [Env.get?], fun _ _ h => by cases h⟩
      simp [buildFrame, bindParams, fieldSetShim, tgtParams, tgtArgs, bind, Except.bind, pure, Except.pure]
    | row t =>
      cases arg with
      | none => cases ho
      | some b =>
        refine ⟨[("_inst", instV), ("row", .ptr (rowP b)), ("v", fv.toAbi)], ?_,
          by simp [Env.get?], fun _ _ _ hb => by cases hb; simp [Env.get?]⟩
        simp [buildFrame, bindParams, fieldSetShim, tgtParams, tgtArgs, encR, bind, Except.bind, pure, Except.pure]
  obtain ⟨loc, hfr, hvLoc, hrow⟩ := hfr
  have hevRhs := eval_fieldSetRhs V (m := m) hvLoc hv
  refine ⟨wrP m o.path f v, ?_, ⟨F, hAF'⟩, (wrP_al m o.path f v).trans hal,
    (wrP_ah m o.path f v).trans hah, (wrP_next m o.path f v).trans hnx, aryEmpty_setVal V hae o f v⟩
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (fieldSetShim V instTy tgt f ft).body = .assign (tgtLVal V tgt f) (fieldSetRhs V ft) := rfl
  rw [hbody]
  cases d with
  | zero =>
    rw [execStmt, exec_tgt_assign V ho hrow hrd hevRhs]
    rfl
  | succ d' =>
    rw [execStmt, exec_tgt_assign V ho hrow hrd hevRhs]
    rfl

end FieldSet

end Amcc.View.GStore
