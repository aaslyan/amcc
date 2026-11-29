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

/-! ## 3. Operation 1: `poolAllocMaybe` -/

section PoolAllocMaybe

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolAllocMaybe t`. -/
def poolAllocMaybeShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "AllocMaybe"}"

/-- Calling-convention shim for `poolAllocMaybe t`: takes `_inst`, calls
`Tpool.AllocMaybe()`, and returns the row pointer (or `NULL`). -/
def poolAllocMaybeShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  { name   := poolAllocMaybeShimName V t
    params := [("_inst", .ptr instTy)]
    ret    := some (.ptr (.strct (V.pool t).elem))
    locals := [ptrL "_r" (V.pool t).elem]
    body   := Stmt.block [
      .call (some "_r") ((V.pool t).fn "AllocMaybe") [],
      .ret (some (rv "_r"))
    ] }

theorem poolAllocMaybeShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolAllocMaybeShim V instTy t) = true := rfl

/-- Computable precondition for `poolAllocMaybe` (always `true`). -/
def poolAllocMaybe_pre (_ : View.State V.np V.ni) : Bool := true

/-- Deterministic state transition for `poolAllocMaybe t` on `GState V`. -/
def poolAllocMaybe_run (t : Fin V.np) (st : GState V) : GState V × Option Nat :=
  match st.db.free t with
  | b :: _ =>
    ({ st with db := V.alloc st.db t b }, some b)
  | [] =>
    let req : AllocReq := ⟨.strct (V.pool t).elem, none⟩
    if st.al.grant st.ah req then
      ({ db   := V.alloc st.db t st.next
         al   := st.al
         ah   := .alloc req st.next :: st.ah
         next := st.next + 1 },
       some st.next)
    else
      ({ st with ah := .refuse req :: st.ah }, none)

/-- Allocator-free relational specification of `poolAllocMaybe t` on `View.State`. -/
def poolAllocMaybe_spec (t : Fin V.np) (db db' : View.State V.np V.ni) (res : Option Nat) : Prop :=
  match res with
  | some b => (∀ t', b ∉ db.live t') ∧ db' = V.alloc db t b
  | none   => db' = db ∧ db.free t = []

/-- Footprint of `poolAllocMaybe t` given its result handle `res`.
Excludes `.oracle`, and touches only `pool t`, slots owned by the freshly
allocated row `b` (`OfRow b o`), and `.alloc`. -/
def poolAllocMaybe_fp (t : Fin V.np) (res : Option Nat) (sl : Slot V) : Prop :=
  match res with
  | some b =>
    sl = .pool t ∨
    (∃ o f, sl = .val o f ∧ OfRow b o) ∨
    (∃ k o, sl = .ix k o ∧ OfRow b o) ∨
    (∃ c o, sl = .ary c o ∧ OfRow b o) ∨
    sl = .alloc
  | none =>
    sl = .alloc

/-- Spec law: on any well-formed state (`GWf V st`), `poolAllocMaybe_run` satisfies
`poolAllocMaybe_spec` including freshness (`∀ t', b ∉ st.db.live t'`). -/
theorem poolAllocMaybe_spec_holds (t : Fin V.np) {st : GState V} (hwf : GWf V st) :
    poolAllocMaybe_spec V t st.db (poolAllocMaybe_run V t st).1.db (poolAllocMaybe_run V t st).2 := by
  unfold poolAllocMaybe_run
  cases hf : st.db.free t with
  | cons b rest =>
    exact ⟨hwf.dbInv.free_not_live V (hf ▸ List.mem_cons_self ..), rfl⟩
  | nil =>
    dsimp only
    split
    · exact ⟨hwf.next_not_live V, rfl⟩
    · exact ⟨rfl, hf⟩

/-- `GWf` preservation for `poolAllocMaybe_run`. -/
theorem poolAllocMaybe_run_gWf (t : Fin V.np) {st : GState V} (hwf : GWf V st) :
    GWf V (poolAllocMaybe_run V t st).1 := by
  unfold poolAllocMaybe_run
  cases hf : st.db.free t with
  | cons b rest =>
    refine ⟨dbInv_alloc_head V hwf.dbInv hf, fun t' r hr => ?_⟩
    simp only [VSch.alloc] at hr
    by_cases ht : t' = t
    · subst ht; simp only [if_true, hf, List.tail_cons, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · exact hwf.ltNext t' r (Or.inl (hf ▸ List.mem_cons_of_mem _ hr))
      · exact hwf.ltNext t' r (Or.inl (hf ▸ List.mem_cons_self ..))
      · exact hwf.ltNext t' r (Or.inr hr)
    · simp only [ht, if_false] at hr; exact hwf.ltNext t' r hr
  | nil =>
    dsimp only
    split
    · refine ⟨dbInv_alloc_fresh V hwf.dbInv hf (fun t' => ⟨hwf.next_not_free V t', hwf.next_not_live V t'⟩),
        fun t' r hr => ?_⟩
      simp only [VSch.alloc] at hr
      by_cases ht : t' = t
      · subst ht; simp only [if_true, hf, List.tail_nil, List.not_mem_nil, false_or, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact Nat.lt_succ_self _
        · exact Nat.lt_trans (hwf.ltNext t' r (Or.inr hr)) (Nat.lt_succ_self _)
      · simp only [ht, if_false] at hr
        exact Nat.lt_trans (hwf.ltNext t' r hr) (Nat.lt_succ_self _)
    · exact ⟨hwf.dbInv, hwf.ltNext⟩

/-- Helper: `V.alloc db t b` leaves every slot outside `pool t` and `OfRow b _` unchanged. -/
private theorem alloc_sameOutside_core (t : Fin V.np) (b : Nat) (st : GState V)
    (ah' : List AllocEv) (next' : Nat) :
    SameOutside V (poolAllocMaybe_fp V t (some b)) st
      { db := V.alloc st.db t b, al := st.al, ah := ah', next := next' } := by
  intro sl hnot
  cases sl with
  | pool t' =>
    have hne : t' ≠ t := fun h => hnot (Or.inl (by rw [h]))
    simp [read, VSch.alloc, hne]
  | val o f =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inl ⟨o, f, rfl, h⟩))
    simp only [read, SlotVal.val.injEq]
    exact val_alloc_other hno f
  | ix k o =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inr (Or.inl ⟨k, o, rfl, h⟩)))
    simp only [read, VSch.alloc, SlotVal.ix.injEq, true_and]
    cases o with
    | row b' =>
      have hne : b' ≠ b := hno
      simp [hne]
    | inl r a i =>
      cases r with
      | blk b' =>
        have hne : b' ≠ b := hno
        simp [hne]
      | glob _ | ro _ => rfl
    | glob _ | elem _ _ => rfl
  | ary c o =>
    have hno : ¬ OfRow b o := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, o, rfl, h⟩))))
    simp only [read, VSch.alloc, SlotVal.ary.injEq]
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
    | glob _ | elem _ _ => exact ⟨rfl, rfl, rfl⟩
  | alloc => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnot
  | oracle => rfl

/-- Frame law for `poolAllocMaybe`: every slot outside `poolAllocMaybe_fp` is preserved. -/
theorem poolAllocMaybe_frame (t : Fin V.np) (st : GState V) :
    SameOutside V (poolAllocMaybe_fp V t (poolAllocMaybe_run V t st).2)
      st (poolAllocMaybe_run V t st).1 := by
  unfold poolAllocMaybe_run
  cases hf : st.db.free t with
  | cons b rest =>
    exact alloc_sameOutside_core V t b st st.ah st.next
  | nil =>
    dsimp only
    split
    · exact alloc_sameOutside_core V t st.next st _ _
    · intro sl hnot
      cases sl with
      | alloc => exact absurd rfl hnot
      | pool _ | val _ _ | ix _ _ | ary _ _ | oracle => rfl

/-! ### Run-level exact progress laws for `poolAllocMaybe` -/

theorem poolAllocMaybe_run_free (t : Fin V.np) (st : GState V) {b : Nat} {rest : List Nat}
    (hf : st.db.free t = b :: rest) :
    poolAllocMaybe_run V t st = ({ st with db := V.alloc st.db t b }, some b) := by
  simp [poolAllocMaybe_run, hf]

theorem poolAllocMaybe_run_empty_grant (t : Fin V.np) (st : GState V)
    (hf : st.db.free t = [])
    (hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = true) :
    poolAllocMaybe_run V t st =
      ({ db   := V.alloc st.db t st.next
         al   := st.al
         ah   := .alloc ⟨.strct (V.pool t).elem, none⟩ st.next :: st.ah
         next := st.next + 1 },
       some st.next) := by
  simp [poolAllocMaybe_run, hf, hg]

theorem poolAllocMaybe_run_empty_refuse (t : Fin V.np) (st : GState V)
    (hf : st.db.free t = [])
    (hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = false) :
    poolAllocMaybe_run V t st =
      ({ st with ah := .refuse ⟨.strct (V.pool t).elem, none⟩ :: st.ah }, none) := by
  simp [poolAllocMaybe_run, hf, hg]

theorem poolAllocMaybe_granted_iff (t : Fin V.np) (st : GState V) :
    (poolAllocMaybe_run V t st).2.isSome = true ↔
      st.db.free t ≠ [] ∨ st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ = true := by
  unfold poolAllocMaybe_run
  cases hf : st.db.free t with
  | cons b rest => simp
  | nil =>
    dsimp only
    cases hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ <;> simp

/-- **First op's `Iface`-shaped theorem (`poolAllocMaybe`)**:
calling the shim `gs_<Pool>_AllocMaybe(_inst)` in any program `q` extending `p`
always succeeds without trapping, returns `encR (run st).2`, and preserves `GAbs`. -/
theorem poolAllocMaybe_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hlkM : lookupFun p ((V.pool t).fn "AllocMaybe") = .ok (Tpool.allocMaybeDef (V.pool t) V.structs))
    (hlkS : lookupFun q (poolAllocMaybeShimName V t) = .ok (poolAllocMaybeShim V instTy t))
    (hz : ZOk (V.pool t) V.structs p) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolAllocMaybeShimName V t) [instV] =
        .ok (m', some (encR (poolAllocMaybe_run V t st).2)) ∧
      GAbs V m' (poolAllocMaybe_run V t st).1 := by
  obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
  -- Step 1: exact `callAt p d` on AMCC's `AllocMaybe`, lifted to `q` via `ExtOf`
  have hinner : ∃ m', callAt p d m ((V.pool t).fn "AllocMaybe") [] =
      .ok (m', some (encR (poolAllocMaybe_run V t st).2)) ∧
      GAbs V m' (poolAllocMaybe_run V t st).1 := by
    cases hf : st.db.free t with
    | cons b rest =>
      rw [poolAllocMaybe_run_free V t st hf]
      obtain ⟨m', hc, _, hA', hal', hah', hnx'⟩ :=
        pool_allocMaybe_head_exact hN hZ hAbs hf hlkM hz d
      exact ⟨m', hc, hA', hal'.trans hal, hah'.trans hah, hnx'.trans hnx, aryEmpty_alloc V hae⟩
    | nil =>
      cases hg : st.al.grant st.ah ⟨.strct (V.pool t).elem, none⟩ with
      | true =>
        rw [poolAllocMaybe_run_empty_grant V t st hf hg]
        have hgm : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = true := by
          rw [hal, hah]; exact hg
        obtain ⟨m', hc, _, hA', hal', hah', hnx'⟩ :=
          pool_allocMaybe_empty_grant_exact hN hZ hAbs hf hlkM hz hgm d
        rw [hnx] at hc hA' hah' hnx'
        exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx', aryEmpty_alloc V hae⟩
      | false =>
        rw [poolAllocMaybe_run_empty_refuse V t st hf hg]
        have hgm : m.al.grant m.ah ⟨.strct (V.pool t).elem, none⟩ = false := by
          rw [hal, hah]; exact hg
        obtain ⟨m', hc, hA', hal', hah', hnx'⟩ :=
          pool_allocMaybe_empty_refuse_exact hZ hAbs hf hlkM hz hgm d
        exact ⟨m', hc, hA', hal'.trans hal, hah'.trans (by rw [hah]), hnx'.trans hnx, hae⟩
  obtain ⟨m', hcP, hG'⟩ := hinner
  have hcQ : callAt q d m ((V.pool t).fn "AllocMaybe") [] =
      .ok (m', some (encR (poolAllocMaybe_run V t st).2)) :=
    callAt_extOf hE hcP
  -- Step 2: step through the 2-line shim body in `q`
  have hfr : buildFrame m (poolAllocMaybeShim V instTy t) [instV] =
      .ok [("_inst", instV), ("_r", .null)] := by
    simp [buildFrame, bindParams, poolAllocMaybeShim, ptrL, nul, evalExpr, bind, Except.bind, pure, Except.pure]
  refine ⟨m', ?_, hG'⟩
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (poolAllocMaybeShim V instTy t).body =
      .seq (.call (some "_r") ((V.pool t).fn "AllocMaybe") []) (.ret (some (rv "_r"))) := rfl
  rw [hbody, execStmt, execAt_seq']
  have hcallStep : execAt q (execStmt q d) (.call (some "_r") ((V.pool t).fn "AllocMaybe") [])
      (m.toStore [("_inst", instV), ("_r", .null)]) =
      .ok (m'.toStore [("_inst", instV), ("_r", encR (poolAllocMaybe_run V t st).2)], .normal) := by
    have hstep := x_call_some (p := q) (d := d) (m := m) (loc := [("_inst", instV), ("_r", .null)])
      (x := "_r") (f := (V.pool t).fn "AllocMaybe") (args := []) (vs := []) (v0 := .null)
      (by simp [Env.get?]) rfl hcQ
    simpa [Env.set] using hstep
  rw [hcallStep]
  simp only [bind, Except.bind, execAt]
  rfl

end PoolAllocMaybe

/-! ## 4. Operation 2: `poolDelete` -/

section PoolDelete

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolDelete t`. -/
def poolDeleteShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "Delete"}"

/-- Calling-convention shim for `poolDelete t`: takes `_inst` and `row`, calls
`Tpool.Delete(row)`. -/
def poolDeleteShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  { name   := poolDeleteShimName V t
    params := [("_inst", .ptr instTy), ("row", .ptr (.strct (V.pool t).elem))]
    ret    := none
    locals := []
    body   := .call none ((V.pool t).fn "Delete") [rv "row"] }

theorem poolDeleteShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolDeleteShim V instTy t) = true := rfl

/-- Computable precondition for `poolDelete t` on `View.State`:
row handle is non-null, live in pool `t`, outside every index, every index
owned by it is empty, and every `Tary` owned by it has no allocated block
(preventing leaks since AMCC's `Delete` never frees `Tary` blocks). -/
def poolDelete_pre (t : Fin V.np) (db : View.State V.np V.ni) (mb : Option Nat) : Bool :=
  match mb with
  | none   => false
  | some b =>
    (db.live t).contains b &&
    notInAnyIxB V db b &&
    ownedIxsEmptyB V db t b &&
    ownedTarysUnallocB V db t b

/-- Deterministic state transition for `poolDelete t` on `GState V`. -/
def poolDelete_run (t : Fin V.np) (st : GState V) (mb : Option Nat) : GState V :=
  match mb with
  | some b => { st with db := V.dealloc st.db t b }
  | none   => st

/-- Allocator-free relational specification of `poolDelete t`. -/
def poolDelete_spec (t : Fin V.np) (db db' : View.State V.np V.ni) (mb : Option Nat) : Prop :=
  match mb with
  | some b => db' = V.dealloc db t b
  | none   => False

/-- Footprint of `poolDelete t`: only `{pool t}`. -/
def poolDelete_fp (t : Fin V.np) (sl : Slot V) : Prop :=
  sl = .pool t

theorem poolDelete_spec_holds (t : Fin V.np) (st : GState V) {mb : Option Nat}
    (hpre : poolDelete_pre V t st.db mb = true) :
    poolDelete_spec V t st.db (poolDelete_run V t st mb).db mb := by
  cases mb with
  | none => cases hpre
  | some b => rfl

/-- `GWf` preservation for `poolDelete_run` under `poolDelete_pre`. -/
theorem poolDelete_run_gWf (t : Fin V.np) {st : GState V} {mb : Option Nat}
    (hwf : GWf V st) (hpre : poolDelete_pre V t st.db mb = true) :
    GWf V (poolDelete_run V t st mb) := by
  cases mb with
  | none => cases hpre
  | some b =>
    simp only [poolDelete_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨hb, hnot⟩, hown0⟩, hun⟩ := hpre
    refine ⟨dbInv_dealloc V hwf.dbInv hb
      (notInAnyIxB_of_dbInv V hwf.dbInv hnot)
      (ownedIxsEmptyB_of_dbInv V hwf.dbInv hb hown0) hun, fun t' r hr => ?_⟩
    simp only [poolDelete_run, VSch.dealloc] at hr
    by_cases ht : t' = t
    · subst ht; simp only [if_true, List.mem_cons] at hr
      rcases hr with (rfl | hr) | hr
      · exact hwf.ltNext t' r (Or.inr hb)
      · exact hwf.ltNext t' r (Or.inl hr)
      · exact hwf.ltNext t' r (Or.inr (List.mem_of_mem_erase hr))
    · simp only [ht, if_false] at hr; exact hwf.ltNext t' r hr

/-- Frame law for `poolDelete`: only `pool t` changes; every other pool, all
fields, all indexes, all arrays, `alloc` (`ah`/`next`), and `oracle` (`al`) are preserved. -/
theorem poolDelete_frame (t : Fin V.np) (st : GState V) (mb : Option Nat) :
    SameOutside V (poolDelete_fp V t) st (poolDelete_run V t st mb) := by
  cases mb with
  | none => exact SameOutside.refl _ _
  | some b =>
    intro sl hnot
    cases sl with
    | pool t' =>
      have hne : t' ≠ t := fun h => hnot (by rw [h]; rfl)
      simp [poolDelete_run, read, VSch.dealloc, hne]
    | val _ _ | ix _ _ | ary _ _ | alloc | oracle => rfl

/-- Leak-freedom guarantee of `poolDelete_pre`: every `Tary` owned by the
deleted row has `ablk = none`. -/
theorem poolDelete_pre_no_tary_leak {t : Fin V.np} {m : Mem} {st : GState V} {b : Nat}
    (hA : GAbs V m st) (hpre : poolDelete_pre V t st.db (some b) = true) :
    ∀ c w o, (c, w) ∈ V.tarys → V.OwnerK st.db w o → OfRow b o → st.db.ablk c o = none := by
  simp only [poolDelete_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
  exact ownedTarysUnallocB_sound V hA.1 hpre.1.1.1 hpre.2

private theorem poolDelete_shim_wrap {q : Program} {instTy : Ty}
    {t : Fin V.np} {m m' : Mem} {b : Nat} {instV : Value} {k : Nat}
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hcQ : callAt q k m ((V.pool t).fn "Delete") [.ptr (rowP b)] = .ok (m', none)) :
    callAt q (k + 1) m (poolDeleteShimName V t) [instV, encR (some b)] = .ok (m', none) := by
  have hfr : buildFrame m (poolDeleteShim V instTy t) [instV, encR (some b)] =
      .ok [("_inst", instV), ("row", .ptr (rowP b))] := by
    simp [buildFrame, bindParams, poolDeleteShim, encR, bind, Except.bind, pure, Except.pure]
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (poolDeleteShim V instTy t).body = .call none ((V.pool t).fn "Delete") [rv "row"] := rfl
  rw [hbody, execStmt]
  have harg : ([rv "row"] : List Expr).mapM
      (evalExpr (m.toStore [("_inst", instV), ("row", .ptr (rowP b))])) =
      .ok [.ptr (rowP b)] :=
    mapM_evalExpr_cons (ev_var (by simp [Env.get?])) rfl
  rw [x_call_none harg hcQ]
  rfl

/-- **`Iface`-shaped theorem for `poolDelete` (with `Unxref`)**:
never traps, preserves `GAbs`, and keeps `(al, ah, next)` unchanged. -/
theorem poolDelete_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    {elem : Ident} {xs : List XrefIx}
    (hlkU : lookupFun p s!"{elem}_Unxref" = .ok (unxrefDef elem xs))
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) (some s!"{elem}_Unxref")))
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hxs : ∀ x ∈ xs, ∃ k, V.ixc k = x.ix.ctx ∧ V.elem k = t)
    (hvs : ∀ x ∈ xs, ∀ v, x.via = some v → v ∈ V.rowVals t)
    (hpre : poolDelete_pre V t st.db mb = true) (d : Nat) :
    ∃ m', callAt q (d + 2) m (poolDeleteShimName V t) [instV, encR mb] = .ok (m', none) ∧
      GAbs V m' (poolDelete_run V t st mb) := by
  cases mb with
  | none => cases hpre
  | some b =>
    have hwf := gAbs_gWf hA
    obtain ⟨hAbs, hal, hah, hnx, -⟩ := hA
    simp only [poolDelete_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨hb, hnot⟩, hown0⟩, hun⟩ := hpre
    obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
      pool_delete_exact hN hZ hAbs hflat hn hz hb
        (notInAnyIxB_sound V hAbs hnot)
        (ownedIxsEmptyB_sound V hAbs hb hown0)
        hlkU hlkD hxs hvs d
    have hcQ := callAt_extOf hE hcP
    exact ⟨m', poolDelete_shim_wrap V hlkS hcQ,
      hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx, aryEmpty_dealloc V hwf.dbInv hb hun⟩

/-- **`Iface`-shaped theorem for `poolDelete` (without `Unxref`)**:
for pools whose element struct has no xrefs. -/
theorem poolDelete_noUnxref_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {mb : Option Nat} {instV : Value}
    (hE : ExtOf p q)
    (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hflat : V.flatB t = true) (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    (hlkD : lookupFun p ((V.pool t).fn "Delete") = .ok (Tpool.deleteDef (V.pool t) none))
    (hlkS : lookupFun q (poolDeleteShimName V t) = .ok (poolDeleteShim V instTy t))
    (hpre : poolDelete_pre V t st.db mb = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolDeleteShimName V t) [instV, encR mb] = .ok (m', none) ∧
      GAbs V m' (poolDelete_run V t st mb) := by
  cases mb with
  | none => cases hpre
  | some b =>
    have hwf := gAbs_gWf hA
    obtain ⟨hAbs, hal, hah, hnx, -⟩ := hA
    simp only [poolDelete_pre, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpre
    obtain ⟨⟨⟨hb, hnot⟩, hown0⟩, hun⟩ := hpre
    obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
      pool_delete_noUnxref_exact hN hZ hAbs hflat hn hz hb
        (notInAnyIxB_sound V hAbs hnot)
        (ownedIxsEmptyB_sound V hAbs hb hown0)
        hlkD d
    have hcQ := callAt_extOf hE hcP
    exact ⟨m', poolDelete_shim_wrap V hlkS hcQ,
      hAbs', hal'.trans hal, hah'.trans hah, hnx'.trans hnx, aryEmpty_dealloc V hwf.dbInv hb hun⟩

end PoolDelete

/-! ## 4B. Operation 2B: `poolReserve` -/

section PoolReserve

variable {p : Program} (V : VSch p)

/-- Shim function name for `poolReserve t`. -/
def poolReserveShimName (t : Fin V.np) : Ident :=
  s!"gs_{(V.pool t).fn "Reserve"}"

/-- Calling-convention shim for `poolReserve t`: takes `(_inst, n : u64)`, calls
`Tpool.Reserve((uint32_t) n)`, and returns `(uint64_t) k`. -/
def poolReserveShim (instTy : Ty) (t : Fin V.np) : FunDef :=
  { name   := poolReserveShimName V t
    params := [("_inst", .ptr instTy), ("n", .scalar .u64)]
    ret    := some (.scalar .u64)
    locals := [u32L "_k"]
    body   := Stmt.block [
      .call (some "_k") ((V.pool t).fn "Reserve") [.cast .u32 (rv "n")],
      .ret (some (.cast .u64 (rv "_k")))
    ] }

theorem poolReserveShim_c17Ok (instTy : Ty) (t : Fin V.np) :
    shimC17Ok (poolReserveShim V instTy t) = true := rfl

/-- Computable precondition for `poolReserve t`: `n < 2^32`. -/
def poolReserve_pre (n : Nat) : Bool :=
  decide (n < 2 ^ 32)

/-- Deterministic state transition for `poolReserve t n`: pushes `k ≤ n` fresh rows
(`freshRows st.next k`) onto `st.db.free t` and returns `(st', k)`. -/
def poolReserve_run (t : Fin V.np) (st : GState V) (n : Nat) : GState V × Nat :=
  let res := poolReserveSim st.al (V.pool t).elem n st.ah st.next
  let fresh := freshRows st.next res.1
  ({ db   := poolReserveDb V st.db t fresh
     al   := st.al
     ah   := res.2.1
     next := res.2.2 },
   res.1)

/-- Allocator-free postcondition of `poolReserve t n`: returns `k ≤ n` and prepends
`k` distinct fresh rows (not in any pool's free or live list) onto `db.free t`. -/
def poolReserve_spec (t : Fin V.np) (db db' : View.State V.np V.ni) (n k : Nat) : Prop :=
  k ≤ n ∧
  ∃ fresh : List Nat,
    fresh.length = k ∧
    fresh.Nodup ∧
    (∀ b ∈ fresh, ∀ t', b ∉ db.free t' ∧ b ∉ db.live t') ∧
    db' = poolReserveDb V db t fresh

/-- Footprint of `poolReserve t`: `{.pool t, .alloc}`. -/
def poolReserve_fp (t : Fin V.np) (sl : Slot V) : Prop :=
  sl = .pool t ∨ sl = .alloc

theorem poolReserve_spec_holds (t : Fin V.np) {st : GState V} (hwf : GWf V st) (n : Nat) :
    poolReserve_spec V t st.db (poolReserve_run V t st n).1.db n (poolReserve_run V t st n).2 := by
  simp only [poolReserve_run, poolReserve_spec]
  refine ⟨poolReserveSim_le st.al (V.pool t).elem n st.ah st.next,
    freshRows st.next (poolReserveSim st.al (V.pool t).elem n st.ah st.next).1,
    freshRows_length _ _, freshRows_nodup _ _, fun b hb t' => ?_, rfl⟩
  have hge := (mem_freshRows_iff.mp hb).1
  exact ⟨fun hf => Nat.not_lt.mpr hge (hwf.ltNext t' b (Or.inl hf)),
         fun hl => Nat.not_lt.mpr hge (hwf.ltNext t' b (Or.inr hl))⟩

theorem poolReserve_run_gWf (t : Fin V.np) {st : GState V} (hwf : GWf V st) (n : Nat) :
    GWf V (poolReserve_run V t st n).1 := by
  simp only [poolReserve_run]
  let res := poolReserveSim st.al (V.pool t).elem n st.ah st.next
  have hnx : res.2.2 = st.next + res.1 := poolReserveSim_next st.al (V.pool t).elem n st.ah st.next
  have hfresh : ∀ b ∈ freshRows st.next res.1, ∀ t', b ∉ st.db.free t' ∧ b ∉ st.db.live t' := by
    intro b hb t'
    have hge := (mem_freshRows_iff.mp hb).1
    exact ⟨fun hf => Nat.not_lt.mpr hge (hwf.ltNext t' b (Or.inl hf)),
           fun hl => Nat.not_lt.mpr hge (hwf.ltNext t' b (Or.inr hl))⟩
  refine ⟨dbInv_poolReserve V hwf.dbInv (freshRows_nodup _ _) hfresh, fun t' b hb => ?_⟩
  dsimp only
  rw [hnx]
  rcases hb with hf | hl
  · simp only [poolReserveDb] at hf
    by_cases he : t' = t
    · subst he
      simp only [beq_self_eq_true, if_true, List.mem_append] at hf
      rcases hf with h1 | h2
      · exact (mem_freshRows_iff.mp h1).2
      · have := hwf.ltNext t' b (Or.inl h2); omega
    · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, if_false] at hf
      have := hwf.ltNext t' b (Or.inl hf); omega
  · have := hwf.ltNext t' b (Or.inr hl); omega

theorem poolReserve_frame (t : Fin V.np) (st : GState V) (n : Nat) :
    SameOutside V (poolReserve_fp V t) st (poolReserve_run V t st n).1 := by
  intro sl hnot
  cases sl with
  | pool t' =>
    have hne : t' ≠ t := fun h => hnot (Or.inl (by rw [h]))
    simp [read, poolReserve_run, poolReserveDb, hne]
  | alloc => exact absurd (Or.inr rfl) hnot
  | val _ _ | ix _ _ | ary _ _ | oracle => rfl

/-- **`Iface`-shaped theorem for `poolReserve t n`**: always succeeds without trapping,
returns `(uint64_t) k`, and preserves `GAbs`. -/
theorem poolReserve_shim_callAt {q : Program} {instTy : Ty}
    {t : Fin V.np} {m : Mem} {st : GState V} {n : Nat} {instV : Value}
    (hE : ExtOf p q) (hN : V.NamesOk) (hZ : V.ZeroOk) (hA : GAbs V m st)
    (hn : NextIn (V.pool t) V.structs) (hz : ZOk (V.pool t) V.structs p)
    (hlkR : lookupFun p ((V.pool t).fn "Reserve") = .ok (Tpool.reserveDef (V.pool t)))
    (hlkS : lookupFun q (poolReserveShimName V t) = .ok (poolReserveShim V instTy t))
    (hpre : poolReserve_pre n = true) (d : Nat) :
    ∃ m', callAt q (d + 1) m (poolReserveShimName V t) [instV, .u64 (UInt64.ofNat n)] =
        .ok (m', some (.u64 (UInt64.ofNat (poolReserve_run V t st n).2))) ∧
      GAbs V m' (poolReserve_run V t st n).1 := by
  simp only [poolReserve_pre, decide_eq_true_eq] at hpre
  obtain ⟨hAbs, hal, hah, hnx, hae⟩ := hA
  have hn32 : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hpre
  obtain ⟨m', hcP, hAbs', hal', hah', hnx'⟩ :=
    pool_reserve_exact hN hZ hAbs hn hz hlkR (UInt32.ofNat n) d
  rw [hal, hah, hnx, hn32] at hcP hAbs' hah' hnx'
  have hcQ := callAt_extOf hE hcP
  have hfr : buildFrame m (poolReserveShim V instTy t) [instV, .u64 (UInt64.ofNat n)] =
      .ok [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)] := by
    simp [buildFrame, bindParams, poolReserveShim, u32L, LocalDef.zeroed, evalExpr,
      bind, Except.bind, pure, Except.pure]
  have hcastArg : ([.cast .u32 (rv "n")] : List Expr).mapM
      (evalExpr (m.toStore [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)])) =
      .ok [.u32 (UInt32.ofNat n)] := by
    have hgn : Env.get? [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)] "n" =
        some (.u64 (UInt64.ofNat n)) := rfl
    have hev : evalExpr (m.toStore [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)])
        (.cast .u32 (rv "n")) = .ok (.u32 (UInt32.ofNat n)) := by
      change (evalExpr _ (.rd (.var "n")) >>= evalCast .u32) = _
      rw [ev_var hgn]
      simp only [bind, Except.bind, evalCast, UInt64.toUInt32, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_trans hpre (by decide : 2 ^ 32 < 2 ^ 64))]
    exact mapM_evalExpr_cons hev rfl
  let k := (poolReserveSim st.al (V.pool t).elem n st.ah st.next).1
  have hkLe : k ≤ n := poolReserveSim_le st.al (V.pool t).elem n st.ah st.next
  have hk32 : (UInt32.ofNat k).toNat = k := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨m', ?_, hAbs', hal'.trans hal, hah', hnx', hae⟩
  simp only [callAt, hlkS, hfr, bind, Except.bind]
  have hbody : (poolReserveShim V instTy t).body =
      .seq (.call (some "_k") ((V.pool t).fn "Reserve") [.cast .u32 (rv "n")])
           (.ret (some (.cast .u64 (rv "_k")))) := rfl
  rw [hbody, execStmt, execAt_seq']
  have hcallStep : execAt q (execStmt q d)
      (.call (some "_k") ((V.pool t).fn "Reserve") [.cast .u32 (rv "n")])
      (m.toStore [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)]) =
      .ok (m'.toStore [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 (UInt32.ofNat k))], .normal) := by
    have hstep := x_call_some (p := q) (d := d) (m := m)
      (loc := [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 0)])
      (x := "_k") (f := (V.pool t).fn "Reserve") (args := [.cast .u32 (rv "n")])
      (vs := [.u32 (UInt32.ofNat n)]) (v0 := .u32 0)
      (by simp [Env.get?]) hcastArg hcQ
    simpa [Env.set] using hstep
  rw [hcallStep]
  have hretEv : evalExpr (m'.toStore [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 (UInt32.ofNat k))])
      (.cast .u64 (rv "_k")) = .ok (.u64 (UInt64.ofNat k)) := by
    have hgk : Env.get? [("_inst", instV), ("n", .u64 (UInt64.ofNat n)), ("_k", .u32 (UInt32.ofNat k))] "_k" =
        some (.u32 (UInt32.ofNat k)) := rfl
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
  | .row t, some b => (db.live t).contains b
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
      | .row _, .scalar st, some b => st != .bool && keyWriteScalarB V st f && writeKeyOkB V db f b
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
      | pool _ | ix _ _ | ary _ _ | alloc | oracle => rfl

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
            exact writeOk_of_scalar V hne hks hkn (writeKeyOkB_sound V ⟨F, hAF⟩ hwo) n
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
