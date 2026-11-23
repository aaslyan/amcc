import Amcc.CSubset.Value

/-!
# AMCC — Phase 1: the executable (big-step) semantics

`execStmt` is a total, structurally-decreasing Lean function, not a relation.
That is possible only because of Phase 0's restrictions — literal loop bounds
and an acyclic call graph — and it buys two things:

- **Phase 4 gets an oracle for free.** The differential harness compares this
  function's answer against the compiled binary's; there is nothing to
  extract or interpret.
- **Phase 3's simulation proofs become rewriting.** Unfolding `execStmt` on a
  known statement is `simp`, not an induction over step sequences.

`SmallStep.lean` gives the relational semantics the brief asks for as the
normative artifact, and proves this function agrees with it.

## Errors are classified, deliberately

`Err` has four constructors and they are not interchangeable:

- `oob` is the *real* one — an array subscript out of range. Phase 3 owes a
  proof that generated code never raises it, and that proof is the interesting
  part of the milestone.
- `typeErr` and `unbound` are shape and scope failures. A program accepted by
  `Wf.check` cannot raise them; that implication is type soundness, stated in
  `Wf.lean` as the bridge Phase 3 consumes.
- `depth` means the call-depth budget ran out. `Wf.check`'s acyclicity
  requirement makes `p.funs.length` always sufficient, so this too is
  unreachable for accepted programs.

The vendored copy adds two (`README-VENDORED.md`): `divZero`, a zero divisor
of `/` or `%`, a proof obligation like `oob`; and `trap k`, the result of
`Stmt.trap k`, a deliberate stop carrying its code (or of a host call the
host answers with a trap). A host call the host does not answer is `unbound`,
like a call of a function the program does not define.

Keeping them apart is what lets "generated code never gets stuck" split into
one interesting obligation and three structural ones.
-/

namespace CSubset

/-- Runtime errors. See the module docstring: only `oob` is reachable for a
well-formed program. -/
inductive Err where
  /-- Array subscript out of range — the single genuine partiality in the
  language, and the one Phase 3 must prove away. -/
  | oob
  /-- A value did not have the shape the operation needed. -/
  | typeErr
  /-- A name was not bound. -/
  | unbound
  /-- The call-depth budget was exhausted. -/
  | depth
  /-- A null pointer was dereferenced. Reachable exactly because allocation
  can fail; a proof obligation on generated code, like `oob`. -/
  | nullDeref
  /-- A path into a freed block was followed. Block identities are never
  reissued, so this is always detected rather than silently reading whatever
  was allocated next. -/
  | useAfterFree
  /-- A division or remainder by zero (`BinOp.div`, `BinOp.mod`): undefined
  in C, so, like `oob`, a proof obligation on generated code. Local change. -/
  | divZero
  /-- `Stmt.trap k` ran: the program stopped deliberately with code `k`
  (printed as `me_trap(k)`). Not a fault of the evaluator; which trap a run
  ends in is part of what a refinement proof states. Local change. -/
  | trap : Nat → Err
  /-- `Stmt.free` of a pointer that is not a heap block's root (a global, or
  the inside of a block): undefined in C, a proof obligation on generated
  code. -/
  | badFree
  /-- A span operation out of bounds (`Expr.spanOf`, `spanAt`, `spanSub`):
  undefined in C, a proof obligation on generated code, like `oob`. Card
  `csubset-bytespan`. -/
  | span
  /-- An assignment targeted a read-only root (`Root.ro`). Rejected statically
  on direct global lvalues and `const T *` locals by `Wf.checkStmt`, and
  refused dynamically by `writeLoc`. -/
  | roWrite
  deriving DecidableEq, Repr, Inhabited

/-- Where an lvalue lands.

A local has no interior — locals are scalars and pointers — so `lcl` carries a
name and no path. Everything with structure is global-rooted, which is the
runtime restatement of Phase 0's aliasing story. -/
inductive Loc where
  | lcl : Ident → Loc
  | glb : Path → Loc
  deriving DecidableEq, Repr, Inhabited

/-- How a statement finished. -/
inductive Outcome where
  | normal
  | ret : Option Value → Outcome
  deriving Repr, Inhabited

/-! ## Resolving lvalues -/

/-- Resolve a subscript to a number. -/
def evalIndex (σ : Store) : Index → Except Err Nat
  | .lit n => .ok n
  | .var x =>
    match σ.getLocal x with
    | some (.u32 i) => .ok i.toNat
    | some _        => .error .typeErr
    | none          => .error .unbound

/-- Resolve an lvalue to the storage it names.

Array bounds are checked **here**, when the step is appended — not later when
the path is followed. That is what makes `&a[i]` with a bad `i` an error at the
point the address is taken, rather than a pointer that fails on use, and it is
why `Path` can carry the invariant "this denotes an object". -/
def resolve (σ : Store) : LVal → Except Err Loc
  | .var x =>
    match σ.getLocal x with
    | some _ => .ok (.lcl x)
    | none   => .error .unbound
  | .glob g =>
    match σ.glb.get? g with
    | some _ => .ok (.glb ⟨.glob g, []⟩)
    | none   =>
      match σ.ro.get? g with
      | some _ => .ok (.glb ⟨.ro g, []⟩)
      | none   => .error .unbound
  | .deref p =>
    match σ.getLocal p with
    | some (.ptr path) =>
      -- A path whose root has gone is a freed block, not a type error.
      match σ.rootVal path.root with
      | some _ => .ok (.glb path)
      | none   => .error .useAfterFree
    | some .null       => .error .nullDeref
    | some _           => .error .typeErr
    | none             => .error .unbound
  | .fld l f => do
    match ← resolve σ l with
    | .lcl _ => .error .typeErr
    | .glb path =>
      let path' : Path := ⟨path.root, path.steps ++ [.fld f]⟩
      match σ.readPath path' with
      | some _ => .ok (.glb path')
      | none   => .error .typeErr
  | .idx l i => do
    let n ← evalIndex σ i
    match ← resolve σ l with
    | .lcl _ => .error .typeErr
    | .glb path =>
      match σ.readPath path with
      | some (.arr vs) =>
        if n < vs.length then .ok (.glb ⟨path.root, path.steps ++ [.idx n]⟩)
        else .error .oob
      | some _ => .error .typeErr
      | none   => .error .typeErr

def readLoc (σ : Store) : Loc → Except Err Value
  | .lcl x =>
    match σ.getLocal x with
    | some v => .ok v
    | none   => .error .unbound
  | .glb p =>
    match σ.readPath p with
    | some v => .ok v
    | none   => .error .typeErr

def writeLoc (σ : Store) : Loc → Value → Except Err Store
  | .lcl x, v =>
    match σ.getLocal x with
    | some _ => .ok (σ.setLocal x v)
    | none   => .error .unbound
  | .glb p, v =>
    if p.root.isRo then .error .roWrite
    else
      match σ.writePath p v with
      | some σ' => .ok σ'
      | none    => .error .typeErr

/-! ## Operators

Every operator below is total on well-typed operands — that is Phase 0's
"no partial operators" bet cashed in. The only `error` results are shape
mismatches, which `Wf.check` rules out. -/

def evalIsNeg : Value → Except Err Value
  | .u64 a => .ok (.bool (decide (0x8000000000000000 ≤ a)))
  | _      => .error .typeErr

def evalUn : UnOp → Value → Except Err Value
  | .lnot,  .bool b => .ok (.bool (!b))
  | .bnot,  .u8 a   => .ok (.u8 (~~~a))
  | .bnot,  .u32 a  => .ok (.u32 (~~~a))
  | .bnot,  .u64 a  => .ok (.u64 (~~~a))
  | .isNeg, a       => evalIsNeg a
  | _, _            => .error .typeErr

/-- C's unsigned `/` (`isDiv`) and `%` on matching widths. A zero divisor is
undefined in C and `Err.divZero` here. Kept out of `evalBin`'s own match so
that match, and every proof that unfolds it, is as before. Local change. -/
def evalDivMod (isDiv : Bool) : Value → Value → Except Err Value
  | .u8 a,  .u8 b  => if b = 0 then .error .divZero else .ok (.u8 (if isDiv then a / b else a % b))
  | .u32 a, .u32 b => if b = 0 then .error .divZero else .ok (.u32 (if isDiv then a / b else a % b))
  | .u64 a, .u64 b => if b = 0 then .error .divZero else .ok (.u64 (if isDiv then a / b else a % b))
  | _, _ => .error .typeErr

/-- C's unsigned `>>` on matching widths. A shift count at or above the operand
width is undefined in C and `Err.typeErr` here. Kept out of `evalBin`'s own
match so proofs unfolding `evalBin` on existing operators are unchanged. -/
def evalShr : Value → Value → Except Err Value
  | .u8 a,  .u8 b  => if b < 8  then .ok (.u8  (a >>> b)) else .error .typeErr
  | .u32 a, .u32 b => if b < 32 then .ok (.u32 (a >>> b)) else .error .typeErr
  | .u64 a, .u64 b => if b < 64 then .ok (.u64 (a >>> b)) else .error .typeErr
  | _, _ => .error .typeErr

/-- C's unsigned `<<` on matching widths. A shift count at or above the operand
width is undefined in C and `Err.typeErr` here. Kept out of `evalBin`'s own
match so proofs unfolding `evalBin` on existing operators are unchanged. -/
def evalShl : Value → Value → Except Err Value
  | .u8 a,  .u8 b  => if b < 8  then .ok (.u8  (a <<< b)) else .error .typeErr
  | .u32 a, .u32 b => if b < 32 then .ok (.u32 (a <<< b)) else .error .typeErr
  | .u64 a, .u64 b => if b < 64 then .ok (.u64 (a <<< b)) else .error .typeErr
  | _, _ => .error .typeErr

theorem evalShl_toNat_u8 {a b : UInt8} (h : b < 8) :
    evalShl (.u8 a) (.u8 b) = .ok (.u8 (UInt8.ofNat ((a.toNat * 2 ^ b.toNat) % 2 ^ 8))) := by
  have hb : b.toNat < 8 := UInt8.lt_iff_toNat_lt.mp h
  simp only [evalShl, h, if_true, Except.ok.injEq, Value.u8.injEq]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]
  exact (Nat.mod_mod _ _).symm

theorem evalShl_toNat_u32 {a b : UInt32} (h : b < 32) :
    evalShl (.u32 a) (.u32 b) = .ok (.u32 (UInt32.ofNat ((a.toNat * 2 ^ b.toNat) % 2 ^ 32))) := by
  have hb : b.toNat < 32 := UInt32.lt_iff_toNat_lt.mp h
  simp only [evalShl, h, if_true, Except.ok.injEq, Value.u32.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]
  exact (Nat.mod_mod _ _).symm

theorem evalShl_toNat_u64 {a b : UInt64} (h : b < 64) :
    evalShl (.u64 a) (.u64 b) = .ok (.u64 (UInt64.ofNat ((a.toNat * 2 ^ b.toNat) % 2 ^ 64))) := by
  have hb : b.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h
  simp only [evalShl, h, if_true, Except.ok.injEq, Value.u64.injEq]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq]
  exact (Nat.mod_mod _ _).symm

/-- Negative checks: shifting by the operand's width is `Err.typeErr`. -/
example : evalShl (.u8 1) (.u8 8) = .error .typeErr := rfl
example : evalShl (.u32 1) (.u32 32) = .error .typeErr := rfl
example : evalShl (.u64 1) (.u64 64) = .error .typeErr := rfl

/-- Two's-complement signed comparisons and overflow checks on `u64` words.
Kept out of `evalBin`'s own match on `Value` so proofs unfolding `evalBin` on
existing operators are unchanged. -/
def evalSignedBin : BinOp → Value → Value → Except Err Value
  | .slt,    .u64 a, .u64 b => .ok (.bool (decide (a + 0x8000000000000000 < b + 0x8000000000000000)))
  | .sle,    .u64 a, .u64 b => .ok (.bool (decide (a + 0x8000000000000000 ≤ b + 0x8000000000000000)))
  | .addOvf, .u64 a, .u64 b => .ok (.bool (
      (decide (a < 0x8000000000000000) && decide (b < 0x8000000000000000) && decide (0x8000000000000000 ≤ a + b)) ||
      (decide (0x8000000000000000 ≤ a) && decide (0x8000000000000000 ≤ b) && decide (a + b < 0x8000000000000000))))
  | .subOvf, .u64 a, .u64 b => .ok (.bool (
      (decide (a < 0x8000000000000000) && decide (0x8000000000000000 ≤ b) && decide (0x8000000000000000 ≤ a - b)) ||
      (decide (0x8000000000000000 ≤ a) && decide (b < 0x8000000000000000) && decide (a - b < 0x8000000000000000))))
  | .mulOvf, .u64 a, .u64 b =>
    let na := decide (0x8000000000000000 ≤ a)
    let nb := decide (0x8000000000000000 ≤ b)
    let ua := if na then 0 - a else a
    let ub := if nb then 0 - b else b
    let lim : UInt64 := 0x7FFFFFFFFFFFFFFF + (if na != nb then 1 else 0)
    .ok (.bool ((ub != 0) && decide (lim / ub < ua)))
  | _, _, _ => .error .typeErr

/-- The non-short-circuiting operators. `land` and `lor` are handled in
`evalExpr`, which is where their C-faithful short-circuiting lives. -/
def evalBin : BinOp → Value → Value → Except Err Value
  | .add,  .u8 a,  .u8 b  => .ok (.u8 (a + b))
  | .add,  .u32 a, .u32 b => .ok (.u32 (a + b))
  | .add,  .u64 a, .u64 b => .ok (.u64 (a + b))
  | .sub,  .u8 a,  .u8 b  => .ok (.u8 (a - b))
  | .sub,  .u32 a, .u32 b => .ok (.u32 (a - b))
  | .sub,  .u64 a, .u64 b => .ok (.u64 (a - b))
  | .mul,  .u8 a,  .u8 b  => .ok (.u8 (a * b))
  | .mul,  .u32 a, .u32 b => .ok (.u32 (a * b))
  | .mul,  .u64 a, .u64 b => .ok (.u64 (a * b))
  | .band, .u8 a,  .u8 b  => .ok (.u8 (a &&& b))
  | .band, .u32 a, .u32 b => .ok (.u32 (a &&& b))
  | .band, .u64 a, .u64 b => .ok (.u64 (a &&& b))
  | .bor,  .u8 a,  .u8 b  => .ok (.u8 (a ||| b))
  | .bor,  .u32 a, .u32 b => .ok (.u32 (a ||| b))
  | .bor,  .u64 a, .u64 b => .ok (.u64 (a ||| b))
  | .bxor, .u8 a,  .u8 b  => .ok (.u8 (a ^^^ b))
  | .bxor, .u32 a, .u32 b => .ok (.u32 (a ^^^ b))
  | .bxor, .u64 a, .u64 b => .ok (.u64 (a ^^^ b))
  | .eq,   .u8 a,  .u8 b  => .ok (.bool (a == b))
  | .eq,   .u32 a, .u32 b => .ok (.bool (a == b))
  | .eq,   .u64 a, .u64 b => .ok (.bool (a == b))
  | .eq,   .bool a, .bool b => .ok (.bool (a == b))
  | .eq,   .ptr a, .ptr b => .ok (.bool (a == b))
  | .eq,   .null,  .null  => .ok (.bool true)
  | .eq,   .ptr _, .null  => .ok (.bool false)
  | .eq,   .null,  .ptr _ => .ok (.bool false)
  | .ne,   .u8 a,  .u8 b  => .ok (.bool (a != b))
  | .ne,   .u32 a, .u32 b => .ok (.bool (a != b))
  | .ne,   .u64 a, .u64 b => .ok (.bool (a != b))
  | .ne,   .bool a, .bool b => .ok (.bool (a != b))
  | .ne,   .ptr a, .ptr b => .ok (.bool (a != b))
  | .ne,   .null,  .null  => .ok (.bool false)
  | .ne,   .ptr _, .null  => .ok (.bool true)
  | .ne,   .null,  .ptr _ => .ok (.bool true)
  | .lt,   .u8 a,  .u8 b  => .ok (.bool (a < b))
  | .lt,   .u32 a, .u32 b => .ok (.bool (a < b))
  | .lt,   .u64 a, .u64 b => .ok (.bool (a < b))
  | .le,   .u8 a,  .u8 b  => .ok (.bool (a ≤ b))
  | .le,   .u32 a, .u32 b => .ok (.bool (a ≤ b))
  | .le,   .u64 a, .u64 b => .ok (.bool (a ≤ b))
  | .div,    a, b => evalDivMod true a b
  | .mod,    a, b => evalDivMod false a b
  | .shr,    a, b => evalShr a b
  | .shl,    a, b => evalShl a b
  | op,      a, b => evalSignedBin op a b

/-- Explicit conversions. Every case is total: widening is exact, narrowing
truncates as C defines for unsigned, and `bool` round-trips through `0`/`1`. -/
def evalCast : ScalarTy → Value → Except Err Value
  | .u8,   .u8 a   => .ok (.u8 a)
  | .u8,   .u32 a  => .ok (.u8 a.toUInt8)
  | .u8,   .u64 a  => .ok (.u8 a.toUInt8)
  | .u8,   .bool b => .ok (.u8 (if b then 1 else 0))
  | .u32,  .u8 a   => .ok (.u32 a.toUInt32)
  | .u32,  .u32 a  => .ok (.u32 a)
  | .u32,  .u64 a  => .ok (.u32 a.toUInt32)
  | .u32,  .bool b => .ok (.u32 (if b then 1 else 0))
  | .u64,  .u8 a   => .ok (.u64 a.toUInt64)
  | .u64,  .u32 a  => .ok (.u64 a.toUInt64)
  | .u64,  .u64 a  => .ok (.u64 a)
  | .u64,  .bool b => .ok (.u64 (if b then 1 else 0))
  | .bool, .u8 a   => .ok (.bool (a != 0))
  | .bool, .u32 a  => .ok (.bool (a != 0))
  | .bool, .u64 a  => .ok (.bool (a != 0))
  | .bool, .bool b => .ok (.bool b)
  | _, _ => .error .typeErr

/-! ## Spans (card `csubset-bytespan`)

A span value names an array by its path; `spanOfLoc` checks the bounds when
the span is made, `spanAtV` reads the array when a byte is read. Kept out of
`evalExpr`'s own match, as `evalDivMod` is. -/

/-- `amcc_span_of(&l, off, len)`, with `l` resolved: `l` holds an array and
`off + len` is within it. -/
def spanOfLoc (σ : Store) : Loc → Value → Value → Except Err Value
  | .glb p, .u32 o, .u32 n =>
    match σ.readPath p with
    | some (.arr vs) =>
      if o.toNat + n.toNat ≤ vs.length then .ok (.span p o.toNat n.toNat)
      else .error .span
    | _ => .error .typeErr
  | _, _, _ => .error .typeErr

/-- `s.n`. -/
def spanLenV : Value → Except Err Value
  | .span _ _ n => .ok (.u32 (UInt32.ofNat n))
  | _           => .error .typeErr

/-- `s.p[i]`: byte `off + i` of the array, as it is now. A freed block is
`useAfterFree`, as for `*p`. -/
def spanAtV (σ : Store) : Value → Value → Except Err Value
  | .span p o n, .u32 i =>
    if i.toNat < n then
      match σ.rootVal p.root with
      | none   => .error .useAfterFree
      | some _ =>
        match σ.readPath p with
        | some (.arr vs) =>
          match vs[o + i.toNat]? with
          | some (.u8 b) => .ok (.u8 b)
          | some _       => .error .typeErr
          | none         => .error .span
        | _ => .error .typeErr
    else .error .span
  | _, _ => .error .typeErr

/-- `amcc_span_sub(s, off, len)`. -/
def spanSubV : Value → Value → Value → Except Err Value
  | .span p o n, .u32 a, .u32 b =>
    if a.toNat + b.toNat ≤ n then .ok (.span p (o + a.toNat) b.toNat) else .error .span
  | _, _, _ => .error .typeErr

/-! ## Expressions

Pure and store-independent-of-order: every subexpression reads the same `σ`,
so there is no evaluation-order question to answer. -/

def evalExpr (σ : Store) : Expr → Except Err Value
  | .lit (.u8 a)   => .ok (.u8 a)
  | .lit (.u32 a)  => .ok (.u32 a)
  | .lit (.u64 a)  => .ok (.u64 a)
  | .lit (.bool b) => .ok (.bool b)
  | .null _        => .ok .null
  | .rd l => do readLoc σ (← resolve σ l)
  | .un o e => do evalUn o (← evalExpr σ e)
  | .bin .land e₁ e₂ => do
    match ← evalExpr σ e₁ with
    | .bool false => .ok (.bool false)
    | .bool true =>
      match ← evalExpr σ e₂ with
      | .bool b => .ok (.bool b)
      | _       => .error .typeErr
    | _ => .error .typeErr
  | .bin .lor e₁ e₂ => do
    match ← evalExpr σ e₁ with
    | .bool true => .ok (.bool true)
    | .bool false =>
      match ← evalExpr σ e₂ with
      | .bool b => .ok (.bool b)
      | _       => .error .typeErr
    | _ => .error .typeErr
  | .bin o e₁ e₂ => do evalBin o (← evalExpr σ e₁) (← evalExpr σ e₂)
  | .cast t e => do evalCast t (← evalExpr σ e)
  | .addr l => do
    match ← resolve σ l with
    | .glb p => .ok (.ptr p)
    | .lcl _ => .error .typeErr
  | .cond c a b => do
    match ← evalExpr σ c with
    | .bool true  => evalExpr σ a
    | .bool false => evalExpr σ b
    | _           => .error .typeErr
  | .spanOf l o n => do spanOfLoc σ (← resolve σ l) (← evalExpr σ o) (← evalExpr σ n)
  | .spanLen e => do spanLenV (← evalExpr σ e)
  | .spanAt e i => do spanAtV σ (← evalExpr σ e) (← evalExpr σ i)
  | .spanSub e o n => do spanSubV (← evalExpr σ e) (← evalExpr σ o) (← evalExpr σ n)

/-! ## Statements -/

def lookupFun (p : Program) (f : Ident) : Except Err FunDef :=
  match p.funs.find? (fun fd => fd.name == f) with
  | some fd => .ok fd
  | none    => .error .unbound

def bindParams : List (Ident × ValTy) → List Value → Except Err Env
  | [], []                => .ok []
  | (x, _) :: ps, v :: vs => do let rest ← bindParams ps vs; .ok ((x, v) :: rest)
  | _, _                  => .error .typeErr

/-- Build a callee's frame: parameters from the arguments, then each local's
initialiser evaluated in order, seeing the parameters and the earlier locals.

This is where Phase 0's decision to give every local an explicit initialiser
shows up. There is no zero-fill and no definite-assignment analysis: a frame is
one left fold, and a pointer local gets a real target because the syntax made
one mandatory. -/
def buildFrame (m : Mem) (fd : FunDef) (vs : List Value) : Except Err Env := do
  let params ← bindParams fd.params vs
  fd.locals.foldlM
    (fun acc ld => do
      let v ← evalExpr (m.toStore acc) ld.init
      .ok (acc ++ [(ld.name, v)]))
    params

/-- One iteration sweep of `forN`, parameterised by how to run the body.

Recurses structurally on the iterations remaining and is not mutual with
anything: the body's executor arrives as a value. On exit the loop variable
holds the trip count, matching C's `for (i = 0; i < n; ++i)`, which leaves
`i = n`. -/
def forLoop (bodyExec : Store → Except Err (Store × Outcome)) (x : Ident) :
    Nat → Nat → Store → Except Err (Store × Outcome)
  | i, 0, σ => .ok (σ.setLocal x (.u32 (UInt32.ofNat i)), .normal)
  | i, rem + 1, σ => do
    let σ₀ := σ.setLocal x (.u32 (UInt32.ofNat i))
    match ← bodyExec σ₀ with
    | (σ₁, .normal) => forLoop bodyExec x (i + 1) rem σ₁
    | (σ₁, .ret v)  => .ok (σ₁, .ret v)

/-- One sweep of `forW` (local change): `forLoop` that stops at the first
iteration whose guard is false, the loop variable holding that iteration, as
C's `for (i = 0; i < n && g; ++i)` leaves it. -/
def forLoopW (bodyExec : Store → Except Err (Store × Outcome)) (g : Expr) (x : Ident) :
    Nat → Nat → Store → Except Err (Store × Outcome)
  | i, 0, σ => .ok (σ.setLocal x (.u32 (UInt32.ofNat i)), .normal)
  | i, rem + 1, σ => do
    let σ₀ := σ.setLocal x (.u32 (UInt32.ofNat i))
    match ← evalExpr σ₀ g with
    | .bool false => .ok (σ₀, .normal)
    | .bool true =>
      match ← bodyExec σ₀ with
      | (σ₁, .normal) => forLoopW bodyExec g x (i + 1) rem σ₁
      | (σ₁, .ret v)  => .ok (σ₁, .ret v)
    | _ => .error .typeErr

/-- The block `Stmt.alloc _ t n` asks for, and the request: a row, one `t`
zeroed; or, with a count `k`, an array of `k` zeroed elements of the array
type `t = E[bound]`, `k ≤ bound`. -/
def allocReq (p : Program) (σ : Store) (t : Ty) : Option Index → Except Err (AllocReq × Value)
  | none =>
    match zeroOfTy (zeroTable p.structs) t with
    | some v => .ok (⟨t, none⟩, v)
    | none => .error .typeErr
  | some i => do
    let k ← evalIndex σ i
    match t with
    | .arr e bound =>
      if k ≤ bound then
        match zeroOfTy (zeroTable p.structs) e with
        | some z => .ok (⟨e, some k⟩, Value.arrOf k z)
        | none => .error .typeErr
      else .error .oob
    | _ => .error .typeErr

/-- Execute a statement at one call-depth level, given `callee` — how to run a
called function's body one level down.

Abstracting the callee out is what keeps this structurally recursive on the
statement: the only recursive calls are on syntactic subterms, and crossing a
call boundary is `callee`'s job, not this function's. `execStmt` below closes
the loop by recursing structurally on the depth. Both being structural is
what makes the semantics *reduce* — `#eval` and `decide` work on it, which is
what Phase 4's differential harness needs and what makes the tests in
`Sanity.lean` kernel-checked equalities rather than `simp` calls. -/
def execAt (p : Program) (callee : Stmt → Store → Except Err (Store × Outcome)) :
    Stmt → Store → Except Err (Store × Outcome)
  | .skip, σ => .ok (σ, .normal)
  | .assign l e, σ => do
    let loc ← resolve σ l
    let v ← evalExpr σ e
    let σ' ← writeLoc σ loc v
    .ok (σ', .normal)
  | .seq s₁ s₂, σ => do
    match ← execAt p callee s₁ σ with
    | (σ₁, .normal) => execAt p callee s₂ σ₁
    | (σ₁, .ret v)  => .ok (σ₁, .ret v)
  | .cond c s₁ s₂, σ => do
    match ← evalExpr σ c with
    | .bool true  => execAt p callee s₁ σ
    | .bool false => execAt p callee s₂ σ
    | _           => .error .typeErr
  | .forN x b body, σ => do
    -- The bound is read once, here, before the first iteration.
    let n ← evalIndex σ b
    forLoop (execAt p callee body) x 0 n σ
  | .forW x b g body, σ => do
    let n ← evalIndex σ b
    forLoopW (execAt p callee body) g x 0 n σ
  | .ret none, σ => .ok (σ, .ret none)
  | .ret (some e), σ => do
    let v ← evalExpr σ e
    .ok (σ, .ret (some v))
  | .trap k, _ => .error (.trap k)
  | .host dst f args, σ => do
    -- Local change: a host call. Recorded on the trace, answered by the host;
    -- the memory is not touched.
    let vs ← args.mapM (evalExpr σ)
    let σ₁ : Store := { σ with tr := σ.tr ++ [(f, vs)] }
    match σ.host.reply f vs σ.tr, dst with
    | .ret _, none => .ok (σ₁, .normal)
    | .ret (some v), some x => do
      let σ₂ ← writeLoc σ₁ (.lcl x) v
      .ok (σ₂, .normal)
    | .ret none, some _ => .error .typeErr
    | .trap k, _ => .error (.trap k)
    | .stuck, _ => .error .unbound
  | .alloc x t n, σ => do
    -- The allocator decides; a granted block is fresh (`Store.allocBlock`).
    let (r, v) ← allocReq p σ t n
    if σ.al.grant σ.ah r then
      let σ₁ := (σ.allocBlock v).1
      let σ₂ ← writeLoc { σ₁ with ah := .alloc r σ.next :: σ.ah } (.lcl x) (.ptr ⟨.blk σ.next, []⟩)
      .ok (σ₂, .normal)
    else
      let σ₂ ← writeLoc { σ with ah := .refuse r :: σ.ah } (.lcl x) .null
      .ok (σ₂, .normal)
  | .free x _, σ =>
    match σ.getLocal x with
    | some (.ptr ⟨.blk b, []⟩) =>
      match σ.hp.get? b with
      | some _ => .ok ({ σ.freeBlock b with ah := .free b :: σ.ah }, .normal)
      | none => .error .useAfterFree
    | some (.ptr _) => .error .badFree
    | some .null => .error .nullDeref
    | some _ => .error .typeErr
    | none => .error .unbound
  | .call dst f args, σ => do
    let fd ← lookupFun p f
    let vs ← args.mapM (evalExpr σ)
    let frame ← buildFrame σ.toMem fd vs
    let (σ₁, out) ← callee fd.body (σ.toMem.toStore frame)
    -- The callee's frame dies here; its globals survive. Restoring the
    -- caller's frame wholesale is sound precisely because no pointer can
    -- name a local, so the callee cannot have written through one.
    let σ₂ : Store := σ₁.toMem.toStore σ.loc
    match dst, out with
    | none,   _             => .ok (σ₂, .normal)
    | some x, .ret (some v) => do
      let σ₃ ← writeLoc σ₂ (.lcl x) v
      .ok (σ₃, .normal)
    | some _, _             => .error .typeErr

/-- Execute a statement with a call-depth budget of `d`.

`Wf.check` guarantees the call graph is acyclic, so `d = p.funs.length` is
always enough — the budget is *derived* from the program, never assumed, and
`Err.depth` is unreachable for accepted programs. -/
def execStmt (p : Program) : Nat → Stmt → Store → Except Err (Store × Outcome)
  | 0     => execAt p (fun _ _ => .error .depth)
  | d + 1 => execAt p (execStmt p d)

/-- Sequencing in `Except`: a successful bind means both halves succeeded.

Used throughout Phase 1 to take apart `execAt`'s do-blocks without `split`
gymnastics. -/
theorem bindOk {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => exact Except.noConfusion h
  | ok a    => exact ⟨a, rfl, h⟩

/-! ## Running a whole program -/

/-- Call a function against a given global environment. The depth budget is
`p.funs.length`, which acyclicity makes sufficient. -/
def callFun (p : Program) (m : Mem) (f : Ident) (args : List Value) :
    Except Err (Mem × Option Value) := do
  let fd ← lookupFun p f
  let frame ← buildFrame m fd args
  let (σ, out) ← execStmt p p.funs.length fd.body (m.toStore frame)
  match out with
  | .normal  => .ok (σ.toMem, none)
  | .ret v   => .ok (σ.toMem, v)

/-- Zero-initialise the globals and call `f`. -/
def runProgram (p : Program) (f : Ident) (args : List Value) :
    Except Err (Mem × Option Value) :=
  match initGlobals p, initRo p with
  | some glb, some ro => callFun p { glb := glb, hp := [], next := 0, ro := ro } f args
  | _, _              => .error .typeErr

/-- Thread a sequence of calls through the globals, starting zero-initialised,
collecting each call's result.

This is the shape Phase 4's differential harness drives: the same call
sequence goes to the compiled binary, and the two answers are compared. -/
def runCalls (p : Program) (calls : List (Ident × List Value)) :
    Except Err (Mem × List (Option Value)) :=
  match initGlobals p, initRo p with
  | some glb, some ro =>
    calls.foldlM
      (fun (acc : Mem × List (Option Value)) (c : Ident × List Value) => do
        let (g, r) ← callFun p acc.1 c.1 c.2
        .ok (g, acc.2 ++ [r]))
      ({ glb := glb, hp := [], next := 0, ro := ro }, [])
  | _, _ => .error .typeErr

/-! ## The trace and the host (local change)

Nothing a statement does changes the host, and only a host call changes the
trace. So a program without host calls runs with its trace and host as it
found them; the proofs about such programs (the templates, the matcher's data
layer) need these two facts where they rebuild a memory from its parts. -/

/-- No host call in the statement. -/
def Stmt.hostFree : Stmt → Bool
  | .seq a b | .cond _ a b => Stmt.hostFree a && Stmt.hostFree b
  | .forN _ _ b | .forW _ _ _ b => Stmt.hostFree b
  | .host _ _ _ => false
  | _ => true

theorem Stmt.hostFree_block : ∀ ss : List Stmt, (Stmt.block ss).hostFree = ss.all Stmt.hostFree
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: ss => by
    simp only [Stmt.block, Stmt.hostFree, List.all_cons]
    rw [Stmt.hostFree_block (t :: ss), List.all_cons]

/-- No host call in any function of the program. -/
def Program.hostFree (p : Program) : Bool := p.funs.all (fun fd => fd.body.hostFree)

/-- What a run keeps: the host always, the trace when nothing it runs calls
the host. -/
def KeepsIO (hf : Bool) (σ σ' : Store) : Prop :=
  σ'.host = σ.host ∧ (hf = true → σ'.tr = σ.tr)

theorem keepsIO_refl (hf : Bool) (σ : Store) : KeepsIO hf σ σ := ⟨rfl, fun _ => rfl⟩

theorem KeepsIO.trans {hf : Bool} {a b c : Store} (h₁ : KeepsIO hf a b) (h₂ : KeepsIO hf b c) :
    KeepsIO hf a c :=
  ⟨h₂.1.trans h₁.1, fun h => (h₂.2 h).trans (h₁.2 h)⟩

theorem setRoot_io (σ : Store) (r : Root) (v : Value) :
    (σ.setRoot r v).host = σ.host ∧ (σ.setRoot r v).tr = σ.tr := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem writePath_io {σ σ' : Store} {p : Path} {w : Value} (h : σ.writePath p w = some σ') :
    σ'.host = σ.host ∧ σ'.tr = σ.tr := by
  simp only [Store.writePath] at h
  cases hr : σ.rootVal p.root with
  | none => rw [hr] at h; cases h
  | some rv =>
    rw [hr] at h
    simp only at h
    cases hs : rv.setPath p.steps w with
    | none => rw [hs] at h; cases h
    | some rv' => rw [hs] at h; cases h; exact setRoot_io _ _ _

theorem writeLoc_io {σ σ' : Store} {loc : Loc} {v : Value} (h : writeLoc σ loc v = .ok σ') :
    σ'.host = σ.host ∧ σ'.tr = σ.tr := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩
  | glb p =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' => rw [hw] at h; cases h; exact writePath_io hw

theorem setLocal_io (σ : Store) (x : Ident) (v : Value) (hf : Bool) :
    KeepsIO hf σ (σ.setLocal x v) := ⟨rfl, fun _ => rfl⟩

theorem forLoop_io {hf : Bool} {bodyExec : Store → Except Err (Store × Outcome)} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsIO hf σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoop bodyExec x i n σ = .ok (σ', o) →
      KeepsIO hf σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoop] at h; cases h; exact setLocal_io _ _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoop] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := (setLocal_io σ x (.u32 (UInt32.ofNat i)) hf).trans (hb _ _ _ hr)
    cases o₁ with
    | normal => exact k1.trans (ih _ _ _ _ h)
    | ret v => cases h; exact k1

theorem forLoopW_io {hf : Bool} {bodyExec : Store → Except Err (Store × Outcome)} {g : Expr}
    {x : Ident} (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsIO hf σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoopW bodyExec g x i n σ = .ok (σ', o) →
      KeepsIO hf σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoopW] at h; cases h; exact setLocal_io _ _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    have k0 := setLocal_io σ x (.u32 (UInt32.ofNat i)) hf
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; exact k0
      | true =>
        simp only at h
        obtain ⟨r, hr, h⟩ := bindOk h
        obtain ⟨σ₁, o₁⟩ := r
        have k1 := k0.trans (hb _ _ _ hr)
        cases o₁ with
        | normal => exact k1.trans (ih _ _ _ _ h)
        | ret v => cases h; exact k1
    | _ => cases h

theorem lookupFun_mem {p : Program} {f : Ident} {fd : FunDef} (h : lookupFun p f = .ok fd) :
    fd ∈ p.funs := by
  simp only [lookupFun] at h
  cases hf : p.funs.find? (fun fd => fd.name == f) with
  | none => rw [hf] at h; cases h
  | some fd' => rw [hf] at h; cases h; exact List.mem_of_find?_eq_some hf

theorem execAt_io {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)}
    {hf : Bool}
    (hc : ∀ fd ∈ p.funs, ∀ σ σ' o, callee fd.body σ = .ok (σ', o) → KeepsIO hf σ σ') :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome), (hf = true → s.hostFree = true) →
      execAt p callee s σ = .ok (σ', o) → KeepsIO hf σ σ' := by
  intro s
  induction s with
  | skip => intro σ σ' o _ h; simp only [execAt] at h; cases h; exact keepsIO_refl _ _
  | assign l e =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ'', hw, h⟩ := bindOk h
    cases h
    obtain ⟨a, b⟩ := writeLoc_io hw
    exact ⟨a, fun _ => b⟩
  | seq a b iha ihb =>
    intro σ σ' o hs h
    have hs' : hf = true → a.hostFree = true ∧ b.hostFree = true := fun e => by
      have := hs e; simp only [Stmt.hostFree, Bool.and_eq_true] at this; exact this
    simp only [execAt] at h
    obtain ⟨r, h₁, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := iha σ σ₁ o₁ (fun e => (hs' e).1) h₁
    cases o₁ with
    | normal => exact k1.trans (ihb σ₁ σ' o (fun e => (hs' e).2) h)
    | ret v => cases h; exact k1
  | cond c a b iha ihb =>
    intro σ σ' o hs h
    have hs' : hf = true → a.hostFree = true ∧ b.hostFree = true := fun e => by
      have := hs e; simp only [Stmt.hostFree, Bool.and_eq_true] at this; exact this
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb
      · exact ihb σ σ' o (fun e => (hs' e).2) h
      · exact iha σ σ' o (fun e => (hs' e).1) h
    | _ => cases h
  | forN x b body ih =>
    intro σ σ' o hs h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_io (fun σ σ' o hb => ih σ σ' o (fun e => by
      have := hs e; simpa [Stmt.hostFree] using this) hb) n 0 σ σ' o h
  | forW x b g body ih =>
    intro σ σ' o hs h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_io (fun σ σ' o hb => ih σ σ' o (fun e => by
      have := hs e; simpa [Stmt.hostFree] using this) hb) n 0 σ σ' o h
  | ret oe =>
    intro σ σ' o _ h
    cases oe with
    | none => simp only [execAt] at h; cases h; exact keepsIO_refl _ _
    | some e =>
      simp only [execAt] at h
      obtain ⟨v, _, h⟩ := bindOk h
      cases h; exact keepsIO_refl _ _
  | trap k => intro σ σ' o _ h; cases h
  | alloc x t n =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    split at h
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      obtain ⟨a, b⟩ := writeLoc_io hw
      exact ⟨a, fun _ => b⟩
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      obtain ⟨a, b⟩ := writeLoc_io hw
      exact ⟨a, fun _ => b⟩
  | free x =>
    intro σ σ' o _ h
    simp only [execAt] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨rfl, fun _ => rfl⟩
  | host dst f args =>
    intro σ σ' o hs h
    have hn : hf = false := by
      cases hf
      · rfl
      · have := hs rfl; simp [Stmt.hostFree] at this
    subst hn
    refine ⟨?_, fun e => by cases e⟩
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | ret r =>
      rw [hr] at h
      cases dst with
      | none => cases h; rfl
      | some x =>
        cases r with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₂, hw, h⟩ := bindOk h
          cases h
          exact (writeLoc_io hw).1
    | trap _ => rw [hr] at h; cases dst <;> cases h
    | stuck => rw [hr] at h; cases dst <;> cases h
  | call dst f args =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨fd, hfd, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨frame, _, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := hc fd (lookupFun_mem hfd) _ _ _ hr
    have k2 : KeepsIO hf σ (σ₁.toMem.toStore σ.loc) := ⟨k1.1, fun e => k1.2 e⟩
    cases dst with
    | none => cases h; exact k2
    | some x =>
      cases o₁ with
      | normal => cases h
      | ret ov =>
        cases ov with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₃, hw, h⟩ := bindOk h
          cases h
          obtain ⟨a, b⟩ := writeLoc_io hw
          exact ⟨a.trans k2.1, fun e => b.trans (k2.2 e)⟩

/-- **A run keeps the host, and, in a program without host calls, the
trace.** -/
theorem execStmt_io {p : Program} {hf : Bool} (hpf : hf = true → p.hostFree = true) :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome), (hf = true → s.hostFree = true) →
      execStmt p d s σ = .ok (σ', o) → KeepsIO hf σ σ' := by
  intro d
  induction d with
  | zero => exact execAt_io (fun _ _ _ _ _ h => by cases h)
  | succ d ih =>
    refine execAt_io (fun fd hfd σ σ' o h => ih fd.body σ σ' o (fun e => ?_) h)
    have := hpf e
    simp only [Program.hostFree, List.all_eq_true] at this
    exact this fd hfd

/-- A call keeps the host, and, in a program without host calls, the trace. -/
theorem callFun_io {p : Program} (hp : p.hostFree = true) {m m' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} (h : callFun p m f args = .ok (m', v)) :
    m'.host = m.host ∧ m'.tr = m.tr := by
  simp only [callFun] at h
  obtain ⟨fd, hfd, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have hs : fd.body.hostFree = true := by
    simp only [Program.hostFree, List.all_eq_true] at hp; exact hp fd (lookupFun_mem hfd)
  have k := execStmt_io (hf := true) (fun _ => hp) _ _ _ _ _ (fun _ => hs) hr
  cases o with
  | normal => cases h; exact ⟨k.1, k.2 rfl⟩
  | ret w => cases h; exact ⟨k.1, k.2 rfl⟩

/-! ## The allocator and its history

Nothing a statement does changes the allocator, and only `Stmt.alloc` and
`Stmt.free` change its history: the same facts as for the host and the
trace, for the proofs that rebuild a memory from its parts. -/

/-- What a run keeps of the allocator: the allocator always, its history
when nothing it runs allocates or frees. -/
def KeepsAl (ha : Bool) (σ σ' : Store) : Prop :=
  σ'.al = σ.al ∧ (ha = true → σ'.ah = σ.ah)

/-- No allocation and no free in the statement. -/
def Stmt.allocFree : Stmt → Bool
  | .seq a b | .cond _ a b => Stmt.allocFree a && Stmt.allocFree b
  | .forN _ _ b | .forW _ _ _ b => Stmt.allocFree b
  | .alloc _ _ _ | .free _ _ => false
  | _ => true

theorem Stmt.allocFree_block : ∀ ss : List Stmt, (Stmt.block ss).allocFree = ss.all Stmt.allocFree
  | [] => rfl
  | [s] => by simp [Stmt.block]
  | s :: t :: ss => by
    simp only [Stmt.block, Stmt.allocFree, List.all_cons]
    rw [Stmt.allocFree_block (t :: ss), List.all_cons]

/-- No allocation and no free in any function of the program. -/
def Program.allocFree (p : Program) : Bool := p.funs.all (fun fd => fd.body.allocFree)

theorem keepsAl_refl (ha : Bool) (σ : Store) : KeepsAl ha σ σ := ⟨rfl, fun _ => rfl⟩

theorem KeepsAl.trans {ha : Bool} {a b c : Store} (h₁ : KeepsAl ha a b) (h₂ : KeepsAl ha b c) :
    KeepsAl ha a c :=
  ⟨h₂.1.trans h₁.1, fun h => (h₂.2 h).trans (h₁.2 h)⟩

theorem setRoot_al (σ : Store) (r : Root) (v : Value) :
    (σ.setRoot r v).al = σ.al ∧ (σ.setRoot r v).ah = σ.ah := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem writePath_al {σ σ' : Store} {p : Path} {w : Value} (h : σ.writePath p w = some σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah := by
  simp only [Store.writePath] at h
  cases hr : σ.rootVal p.root with
  | none => rw [hr] at h; cases h
  | some rv =>
    rw [hr] at h
    simp only at h
    cases hs : rv.setPath p.steps w with
    | none => rw [hs] at h; cases h
    | some rv' => rw [hs] at h; cases h; exact setRoot_al _ _ _

theorem writeLoc_al {σ σ' : Store} {loc : Loc} {v : Value} (h : writeLoc σ loc v = .ok σ') :
    σ'.al = σ.al ∧ σ'.ah = σ.ah := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; exact ⟨rfl, rfl⟩
  | glb p =>
    simp only [writeLoc] at h
    split at h
    · cases h
    · cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' => rw [hw] at h; cases h; exact writePath_al hw

theorem setLocal_al (σ : Store) (x : Ident) (v : Value) (ha : Bool) :
    KeepsAl ha σ (σ.setLocal x v) := ⟨rfl, fun _ => rfl⟩

theorem forLoop_al {ha : Bool} {bodyExec : Store → Except Err (Store × Outcome)} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsAl ha σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoop bodyExec x i n σ = .ok (σ', o) →
      KeepsAl ha σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoop] at h; cases h; exact setLocal_al _ _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoop] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := (setLocal_al σ x (.u32 (UInt32.ofNat i)) ha).trans (hb _ _ _ hr)
    cases o₁ with
    | normal => exact k1.trans (ih _ _ _ _ h)
    | ret v => cases h; exact k1

theorem forLoopW_al {ha : Bool} {bodyExec : Store → Except Err (Store × Outcome)} {g : Expr}
    {x : Ident} (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → KeepsAl ha σ σ') :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoopW bodyExec g x i n σ = .ok (σ', o) →
      KeepsAl ha σ σ' := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoopW] at h; cases h; exact setLocal_al _ _ _ _
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    have k0 := setLocal_al σ x (.u32 (UInt32.ofNat i)) ha
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; exact k0
      | true =>
        simp only at h
        obtain ⟨r, hr, h⟩ := bindOk h
        obtain ⟨σ₁, o₁⟩ := r
        have k1 := k0.trans (hb _ _ _ hr)
        cases o₁ with
        | normal => exact k1.trans (ih _ _ _ _ h)
        | ret v => cases h; exact k1
    | _ => cases h

theorem execAt_al {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)}
    {ha : Bool}
    (hc : ∀ fd ∈ p.funs, ∀ σ σ' o, callee fd.body σ = .ok (σ', o) → KeepsAl ha σ σ') :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome), (ha = true → s.allocFree = true) →
      execAt p callee s σ = .ok (σ', o) → KeepsAl ha σ σ' := by
  intro s
  induction s with
  | skip => intro σ σ' o _ h; simp only [execAt] at h; cases h; exact keepsAl_refl _ _
  | assign l e =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ'', hw, h⟩ := bindOk h
    cases h
    obtain ⟨a, b⟩ := writeLoc_al hw
    exact ⟨a, fun _ => b⟩
  | seq a b iha ihb =>
    intro σ σ' o hs h
    have hs' : ha = true → a.allocFree = true ∧ b.allocFree = true := fun e => by
      have := hs e; simp only [Stmt.allocFree, Bool.and_eq_true] at this; exact this
    simp only [execAt] at h
    obtain ⟨r, h₁, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := iha σ σ₁ o₁ (fun e => (hs' e).1) h₁
    cases o₁ with
    | normal => exact k1.trans (ihb σ₁ σ' o (fun e => (hs' e).2) h)
    | ret v => cases h; exact k1
  | cond c a b iha ihb =>
    intro σ σ' o hs h
    have hs' : ha = true → a.allocFree = true ∧ b.allocFree = true := fun e => by
      have := hs e; simp only [Stmt.allocFree, Bool.and_eq_true] at this; exact this
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb
      · exact ihb σ σ' o (fun e => (hs' e).2) h
      · exact iha σ σ' o (fun e => (hs' e).1) h
    | _ => cases h
  | forN x b body ih =>
    intro σ σ' o hs h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_al (fun σ σ' o hb => ih σ σ' o (fun e => by
      have := hs e; simpa [Stmt.allocFree] using this) hb) n 0 σ σ' o h
  | forW x b g body ih =>
    intro σ σ' o hs h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_al (fun σ σ' o hb => ih σ σ' o (fun e => by
      have := hs e; simpa [Stmt.allocFree] using this) hb) n 0 σ σ' o h
  | ret oe =>
    intro σ σ' o _ h
    cases oe with
    | none => simp only [execAt] at h; cases h; exact keepsAl_refl _ _
    | some e =>
      simp only [execAt] at h
      obtain ⟨v, _, h⟩ := bindOk h
      cases h; exact keepsAl_refl _ _
  | trap k => intro σ σ' o _ h; cases h
  | alloc x t n =>
    intro σ σ' o hs h
    have hn : ha = false := by
      cases ha
      · rfl
      · have := hs rfl; simp [Stmt.allocFree] at this
    subst hn
    refine ⟨?_, fun e => by cases e⟩
    simp only [execAt] at h
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    split at h
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact (writeLoc_al hw).1
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact (writeLoc_al hw).1
  | free x =>
    intro σ σ' o hs h
    have hn : ha = false := by
      cases ha
      · rfl
      · have := hs rfl; simp [Stmt.allocFree] at this
    subst hn
    refine ⟨?_, fun e => by cases e⟩
    simp only [execAt] at h
    split at h <;> try cases h
    split at h <;> cases h
    rfl
  | host dst f args =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | ret r =>
      rw [hr] at h
      cases dst with
      | none => cases h; exact keepsAl_refl _ _
      | some x =>
        cases r with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₂, hw, h⟩ := bindOk h
          cases h
          obtain ⟨a, b⟩ := writeLoc_al hw
          exact ⟨a, fun _ => b⟩
    | trap _ => rw [hr] at h; cases dst <;> cases h
    | stuck => rw [hr] at h; cases dst <;> cases h
  | call dst f args =>
    intro σ σ' o _ h
    simp only [execAt] at h
    obtain ⟨fd, had, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨frame, _, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := hc fd (lookupFun_mem had) _ _ _ hr
    have k2 : KeepsAl ha σ (σ₁.toMem.toStore σ.loc) := ⟨k1.1, fun e => k1.2 e⟩
    cases dst with
    | none => cases h; exact k2
    | some x =>
      cases o₁ with
      | normal => cases h
      | ret ov =>
        cases ov with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₃, hw, h⟩ := bindOk h
          cases h
          obtain ⟨a, b⟩ := writeLoc_al hw
          exact ⟨a.trans k2.1, fun e => b.trans (k2.2 e)⟩

/-- **A run keeps the allocator, and, in a program that neither allocates
nor frees, its history.** -/
theorem execStmt_al {p : Program} {ha : Bool} (hpa : ha = true → p.allocFree = true) :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome), (ha = true → s.allocFree = true) →
      execStmt p d s σ = .ok (σ', o) → KeepsAl ha σ σ' := by
  intro d
  induction d with
  | zero => exact execAt_al (fun _ _ _ _ _ h => by cases h)
  | succ d ih =>
    refine execAt_al (fun fd had σ σ' o h => ih fd.body σ σ' o (fun e => ?_) h)
    have := hpa e
    simp only [Program.allocFree, List.all_eq_true] at this
    exact this fd had

/-- A call keeps the allocator, and, in a program that neither allocates nor
frees, its history. -/
theorem callFun_al {p : Program} (hp : p.allocFree = true) {m m' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} (h : callFun p m f args = .ok (m', v)) :
    m'.al = m.al ∧ m'.ah = m.ah := by
  simp only [callFun] at h
  obtain ⟨fd, had, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have hs : fd.body.allocFree = true := by
    simp only [Program.allocFree, List.all_eq_true] at hp; exact hp fd (lookupFun_mem had)
  have k := execStmt_al (ha := true) (fun _ => hp) _ _ _ _ _ (fun _ => hs) hr
  cases o with
  | normal => cases h; exact ⟨k.1, k.2 rfl⟩
  | ret w => cases h; exact ⟨k.1, k.2 rfl⟩

/-! ## Read-only globals (`ro`) frame

Nothing in the semantics writes `Store.ro` (`writeLoc` refuses `Root.ro` with
`Err.roWrite`), so every statement and function call preserves `ro`. -/

theorem writeLoc_ro {σ σ' : Store} {loc : Loc} {v : Value} (h : writeLoc σ loc v = .ok σ') :
    σ'.ro = σ.ro := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; rfl
  | glb p =>
    simp only [writeLoc] at h
    cases hro : p.root.isRo with
    | true => rw [hro] at h; cases h
    | false =>
      rw [hro, if_neg Bool.false_ne_true] at h
      cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' =>
        rw [hw] at h; cases h
        simp only [Store.writePath] at hw
        cases hr : σ.rootVal p.root with
        | none => rw [hr] at hw; cases hw
        | some rv =>
          rw [hr] at hw; simp only at hw
          cases hs : rv.setPath p.steps v with
          | none => rw [hs] at hw; cases hw
          | some rv' =>
            rw [hs] at hw; cases hw
            cases hroot : p.root with
            | glob _ => rfl
            | blk _  => rfl
            | ro g   => rw [hroot] at hro; cases hro

theorem forLoop_ro {bodyExec : Store → Except Err (Store × Outcome)} {x : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → σ'.ro = σ.ro) :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoop bodyExec x i n σ = .ok (σ', o) →
      σ'.ro = σ.ro := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoop] at h; cases h; rfl
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoop] at h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 : σ₁.ro = σ.ro := (hb _ _ _ hr).trans rfl
    cases o₁ with
    | normal => exact (ih _ _ _ _ h).trans k1
    | ret v => cases h; exact k1

theorem forLoopW_ro {bodyExec : Store → Except Err (Store × Outcome)} {g : Expr}
    {x : Ident} (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → σ'.ro = σ.ro) :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome), forLoopW bodyExec g x i n σ = .ok (σ', o) →
      σ'.ro = σ.ro := by
  intro n
  induction n with
  | zero => intro i σ σ' o h; simp only [forLoopW] at h; cases h; rfl
  | succ n ih =>
    intro i σ σ' o h
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; rfl
      | true =>
        simp only at h
        obtain ⟨r, hr, h⟩ := bindOk h
        obtain ⟨σ₁, o₁⟩ := r
        have k1 : σ₁.ro = σ.ro := (hb _ _ _ hr).trans rfl
        cases o₁ with
        | normal => exact (ih _ _ _ _ h).trans k1
        | ret v => cases h; exact k1
    | _ => cases h

theorem execAt_ro {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)}
    (hc : ∀ fd ∈ p.funs, ∀ σ σ' o, callee fd.body σ = .ok (σ', o) → σ'.ro = σ.ro) :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome),
      execAt p callee s σ = .ok (σ', o) → σ'.ro = σ.ro := by
  intro s
  induction s with
  | skip => intro σ σ' o h; simp only [execAt] at h; cases h; rfl
  | assign l e =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ'', hw, h⟩ := bindOk h
    cases h
    exact writeLoc_ro hw
  | seq a b iha ihb =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨r, h₁, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 := iha σ σ₁ o₁ h₁
    cases o₁ with
    | normal => exact (ihb σ₁ σ' o h).trans k1
    | ret v => cases h; exact k1
  | cond c a b iha ihb =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb
      · exact ihb σ σ' o h
      · exact iha σ σ' o h
    | _ => cases h
  | forN x b body ih =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_ro (fun σ σ' o hb => ih σ σ' o hb) n 0 σ σ' o h
  | forW x b g body ih =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_ro (fun σ σ' o hb => ih σ σ' o hb) n 0 σ σ' o h
  | ret oe =>
    intro σ σ' o h
    cases oe with
    | none => simp only [execAt] at h; cases h; rfl
    | some e =>
      simp only [execAt] at h
      obtain ⟨v, _, h⟩ := bindOk h
      cases h; rfl
  | trap k => intro σ σ' o h; cases h
  | alloc x t n =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    split at h
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact (writeLoc_ro hw).trans rfl
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact (writeLoc_ro hw).trans rfl
  | free x =>
    intro σ σ' o h
    simp only [execAt] at h
    split at h <;> try cases h
    split at h <;> cases h
    rfl
  | host dst f args =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply f vs σ.tr with
    | ret r =>
      rw [hr] at h
      cases dst with
      | none => cases h; rfl
      | some x =>
        cases r with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₂, hw, h⟩ := bindOk h
          cases h
          exact (writeLoc_ro hw).trans rfl
    | trap _ => rw [hr] at h; cases dst <;> cases h
    | stuck => rw [hr] at h; cases dst <;> cases h
  | call dst f args =>
    intro σ σ' o h
    simp only [execAt] at h
    obtain ⟨fd, had, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨frame, _, h⟩ := bindOk h
    obtain ⟨r, hr, h⟩ := bindOk h
    obtain ⟨σ₁, o₁⟩ := r
    have k1 : σ₁.ro = σ.ro := (hc fd (lookupFun_mem had) _ _ _ hr).trans rfl
    cases dst with
    | none => cases h; exact k1
    | some x =>
      cases o₁ with
      | normal => cases h
      | ret ov =>
        cases ov with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₃, hw, h⟩ := bindOk h
          cases h
          exact (writeLoc_ro hw).trans k1

/-- **Frame theorem for read-only globals at statement level:** executing any
statement preserves `Store.ro`. -/
theorem execStmt_ro {p : Program} :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome),
      execStmt p d s σ = .ok (σ', o) → σ'.ro = σ.ro := by
  intro d
  induction d with
  | zero => exact execAt_ro (fun _ _ _ _ _ h => by cases h)
  | succ d ih => exact execAt_ro (fun fd _ σ σ' o h => ih fd.body σ σ' o h)

/-- **Frame theorem for read-only globals at function-call level:** calling any
function preserves `Mem.ro`. -/
theorem callFun_ro {p : Program} {m m' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} (h : callFun p m f args = .ok (m', v)) :
    m'.ro = m.ro := by
  simp only [callFun] at h
  obtain ⟨fd, _, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have k := execStmt_ro _ _ _ _ _ hr
  cases o with
  | normal => cases h; exact k
  | ret w => cases h; exact k

/-! ## Absence of mutable globals (`execStmt_glb_none`)

No statement can introduce a new global binding into `Store.glb`: every write
through `Root.glob g'` requires `g'` to already resolve in `σ.glb`. Hence any
name `g` absent from `σ.glb` remains absent after executing any statement or
function call (so read-only constants in `Store.ro` are never shadowed). -/

private theorem env_get?_set_of_none {e : Env} {k k' : Ident} {v : Value}
    (hnone : Env.get? e k = none) (hne : k' ≠ k) :
    Env.get? (Env.set e k' v) k = none := by
  induction e with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨a, b⟩
    simp only [Env.get?, Env.set] at hnone ⊢
    by_cases hak : a = k
    · subst hak; simp at hnone
    · simp only [hak, ↓reduceIte] at hnone
      by_cases hak' : a = k'
      · simp [Env.get?, hne, hak', hnone]
      · simp [Env.get?, hak, hak', ih hnone]

theorem writeLoc_glb_none {σ σ' : Store} {loc : Loc} {v : Value} {g : Ident}
    (h : writeLoc σ loc v = .ok σ') (hg : Env.get? σ.glb g = none) :
    Env.get? σ'.glb g = none := by
  cases loc with
  | lcl x =>
    simp only [writeLoc] at h
    cases hx : σ.getLocal x with
    | none => rw [hx] at h; cases h
    | some _ => rw [hx] at h; cases h; exact hg
  | glb p =>
    simp only [writeLoc] at h
    cases hro : p.root.isRo with
    | true => rw [hro] at h; cases h
    | false =>
      rw [hro, if_neg Bool.false_ne_true] at h
      cases hw : σ.writePath p v with
      | none => rw [hw] at h; cases h
      | some σ'' =>
        rw [hw] at h; cases h
        simp only [Store.writePath] at hw
        cases hr : σ.rootVal p.root with
        | none => rw [hr] at hw; cases hw
        | some rv =>
          rw [hr] at hw; simp only at hw
          cases hs : rv.setPath p.steps v with
          | none => rw [hs] at hw; cases hw
          | some rv' =>
            rw [hs] at hw; cases hw
            cases hroot : p.root with
            | blk _ => exact hg
            | ro _  => rw [hroot] at hro; cases hro
            | glob g' =>
              rw [hroot] at hr
              simp only [Store.rootVal] at hr
              have hne : g' ≠ g := fun he => by subst he; rw [hg] at hr; cases hr
              exact env_get?_set_of_none hg hne

theorem forLoop_glb_none {bodyExec : Store → Except Err (Store × Outcome)} {x g : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none) :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome),
      forLoop bodyExec x i n σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none
  | 0, _, _, _, _, h, hg => by simp only [forLoop] at h; cases h; exact hg
  | n + 1, i, σ, σ', o, h, hg => by
    simp only [forLoop] at h
    obtain ⟨⟨σ₁, o₁⟩, hr, h⟩ := bindOk h
    have hg1 := hb _ _ _ hr hg
    cases o₁ with
    | normal => exact forLoop_glb_none hb n (i + 1) σ₁ σ' o h hg1
    | ret _ => cases h; exact hg1

theorem forLoopW_glb_none {bodyExec : Store → Except Err (Store × Outcome)} {ge : Expr} {x g : Ident}
    (hb : ∀ σ σ' o, bodyExec σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none) :
    ∀ (n i : Nat) (σ σ' : Store) (o : Outcome),
      forLoopW bodyExec ge x i n σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none
  | 0, _, _, _, _, h, hg => by simp only [forLoopW] at h; cases h; exact hg
  | n + 1, i, σ, σ', o, h, hg => by
    simp only [forLoopW] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb with
      | false => cases h; exact hg
      | true =>
        simp only at h
        obtain ⟨⟨σ₁, o₁⟩, hr, h⟩ := bindOk h
        have hg1 := hb _ _ _ hr hg
        cases o₁ with
        | normal => exact forLoopW_glb_none hb n (i + 1) σ₁ σ' o h hg1
        | ret _ => cases h; exact hg1
    | _ => cases h

theorem execAt_glb_none {p : Program} {callee : Stmt → Store → Except Err (Store × Outcome)} {g : Ident}
    (hc : ∀ fd ∈ p.funs, ∀ σ σ' o, callee fd.body σ = .ok (σ', o) →
      Env.get? σ.glb g = none → Env.get? σ'.glb g = none) :
    ∀ (s : Stmt) (σ σ' : Store) (o : Outcome),
      execAt p callee s σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none := by
  intro s
  induction s with
  | skip => intro _ _ _ h hg; simp only [execAt] at h; cases h; exact hg
  | assign l e =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨loc, _, h⟩ := bindOk h
    obtain ⟨v, _, h⟩ := bindOk h
    obtain ⟨σ₁, hw, h⟩ := bindOk h
    cases h
    exact writeLoc_glb_none hw hg
  | seq a b iha ihb =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨⟨σ₁, o₁⟩, ha, h⟩ := bindOk h
    have hg1 := iha _ _ _ ha hg
    cases o₁ with
    | normal => exact ihb _ _ _ h hg1
    | ret _ => cases h; exact hg1
  | cond e a b iha ihb =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨v, _, h⟩ := bindOk h
    cases v with
    | bool bb =>
      cases bb with
      | false => exact ihb _ _ _ h hg
      | true => exact iha _ _ _ h hg
    | _ => cases h
  | forN x bd body ih =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoop_glb_none ih n 0 σ σ' o h hg
  | forW x bd ge body ih =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨n, _, h⟩ := bindOk h
    exact forLoopW_glb_none ih n 0 σ σ' o h hg
  | ret oe =>
    intro σ σ' o h hg
    cases oe with
    | none => simp only [execAt] at h; cases h; exact hg
    | some e =>
      simp only [execAt] at h
      obtain ⟨_, _, h⟩ := bindOk h
      cases h; exact hg
  | trap k => intro _ _ _ h _; simp only [execAt] at h; cases h
  | alloc x t n =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨⟨r, v⟩, _, h⟩ := bindOk h
    split at h
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact writeLoc_glb_none hw hg
    · obtain ⟨σ₂, hw, h⟩ := bindOk h
      cases h
      exact writeLoc_glb_none hw hg
  | free x =>
    intro σ σ' o h hg
    simp only [execAt] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact hg
  | host dst nm es =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨vs, _, h⟩ := bindOk h
    cases hr : σ.host.reply nm vs σ.tr with
    | ret r =>
      rw [hr] at h
      cases dst with
      | none => cases h; exact hg
      | some x =>
        cases r with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₂, hw, h⟩ := bindOk h
          cases h
          exact writeLoc_glb_none hw hg
    | trap _ => rw [hr] at h; cases dst <;> cases h
    | stuck => rw [hr] at h; cases dst <;> cases h
  | call x fn es =>
    intro σ σ' o h hg
    simp only [execAt] at h
    obtain ⟨fd, hlk, h⟩ := bindOk h
    obtain ⟨vs, _, h⟩ := bindOk h
    obtain ⟨fr, _, h⟩ := bindOk h
    obtain ⟨⟨σ₁, o₁⟩, hcall, h⟩ := bindOk h
    have hg1 : Env.get? σ₁.glb g = none := hc fd (lookupFun_mem hlk) _ _ _ hcall hg
    cases x with
    | none => cases h; exact hg1
    | some x =>
      cases o₁ with
      | normal => cases h
      | ret ov =>
        cases ov with
        | none => cases h
        | some w =>
          simp only at h
          obtain ⟨σ₃, hw, h⟩ := bindOk h
          cases h
          exact writeLoc_glb_none hw hg1

/-- **Frame theorem for absent mutable globals at statement level:** executing any
statement preserves `Env.get? σ.glb g = none`. -/
theorem execStmt_glb_none {p : Program} {g : Ident} :
    ∀ (d : Nat) (s : Stmt) (σ σ' : Store) (o : Outcome),
      execStmt p d s σ = .ok (σ', o) → Env.get? σ.glb g = none → Env.get? σ'.glb g = none
  | 0 => execAt_glb_none (fun _ _ _ _ _ h => by cases h)
  | d + 1 => execAt_glb_none (fun fd _ σ σ' o h hg => execStmt_glb_none d fd.body σ σ' o h hg)

/-- **Frame theorem for absent mutable globals at function-call level:** calling any
function preserves `Env.get? m.glb g = none`. -/
theorem callFun_glb_none {p : Program} {m m' : Mem} {f : Ident}
    {args : List Value} {v : Option Value} {g : Ident}
    (h : callFun p m f args = .ok (m', v)) (hg : Env.get? m.glb g = none) :
    Env.get? m'.glb g = none := by
  simp only [callFun] at h
  obtain ⟨fd, _, h⟩ := bindOk h
  obtain ⟨frame, _, h⟩ := bindOk h
  obtain ⟨r, hr, h⟩ := bindOk h
  obtain ⟨σ, o⟩ := r
  have k := execStmt_glb_none _ _ _ _ _ hr hg
  cases o with
  | normal => cases h; exact k
  | ret w => cases h; exact k


/-! ## Soundness of the signed-word helper functions (`cs_*`)

Each `static inline` helper function (`csIsNegFun`, `csSltFun`, `csSleFun`,
`csAddOvfFun`, `csSubOvfFun`) computes the exact result of its operator
(`UnOp.isNeg`, `BinOp.slt`, `BinOp.sle`, `BinOp.addOvf`, `BinOp.subOvf`). -/

theorem csIsNegFun_eval (p : Program) (d : Nat) (σ : Store) (a : UInt64) :
    execStmt p (d + 1) csIsNegFun.body { σ with loc := [("a", .u64 a)] } =
      (evalUn .isNeg (.u64 a)).map (fun v => ({ σ with loc := [("a", .u64 a)] }, .ret (some v))) :=
  rfl

theorem csSltFun_eval (p : Program) (d : Nat) (σ : Store) (a b : UInt64) :
    execStmt p (d + 1) csSltFun.body { σ with loc := [("a", .u64 a), ("b", .u64 b)] } =
      (evalBin .slt (.u64 a) (.u64 b)).map
        (fun v => ({ σ with loc := [("a", .u64 a), ("b", .u64 b)] }, .ret (some v))) :=
  rfl

theorem csSleFun_eval (p : Program) (d : Nat) (σ : Store) (a b : UInt64) :
    execStmt p (d + 1) csSleFun.body { σ with loc := [("a", .u64 a), ("b", .u64 b)] } =
      (evalBin .sle (.u64 a) (.u64 b)).map
        (fun v => ({ σ with loc := [("a", .u64 a), ("b", .u64 b)] }, .ret (some v))) :=
  rfl

private theorem evalExpr_land {σ : Store} {e₁ e₂ : Expr} {b₁ b₂ : Bool}
    (h1 : evalExpr σ e₁ = .ok (.bool b₁)) (h2 : evalExpr σ e₂ = .ok (.bool b₂)) :
    evalExpr σ (.bin .land e₁ e₂) = .ok (.bool (b₁ && b₂)) := by
  simp only [evalExpr, h1, h2, bind, Except.bind]
  cases b₁ <;> cases b₂ <;> rfl

private theorem evalExpr_lor {σ : Store} {e₁ e₂ : Expr} {b₁ b₂ : Bool}
    (h1 : evalExpr σ e₁ = .ok (.bool b₁)) (h2 : evalExpr σ e₂ = .ok (.bool b₂)) :
    evalExpr σ (.bin .lor e₁ e₂) = .ok (.bool (b₁ || b₂)) := by
  simp only [evalExpr, h1, h2, bind, Except.bind]
  cases b₁ <;> cases b₂ <;> rfl

private theorem execStmt_ret_some {p : Program} {d : Nat} {σ : Store} {e : Expr} {v : Value}
    (h : evalExpr σ e = .ok v) :
    execStmt p (d + 1) (.ret (some e)) σ = .ok (σ, .ret (some v)) := by
  simp only [execStmt, execAt, h, bind, Except.bind]

theorem csAddOvfFun_eval (p : Program) (d : Nat) (σ : Store) (a b : UInt64) :
    execStmt p (d + 1) csAddOvfFun.body { σ with loc := [("a", .u64 a), ("b", .u64 b)] } =
      (evalBin .addOvf (.u64 a) (.u64 b)).map
        (fun v => ({ σ with loc := [("a", .u64 a), ("b", .u64 b)] }, .ret (some v))) :=
  execStmt_ret_some (evalExpr_lor
    (evalExpr_land (evalExpr_land rfl rfl) rfl)
    (evalExpr_land (evalExpr_land rfl rfl) rfl))

theorem csSubOvfFun_eval (p : Program) (d : Nat) (σ : Store) (a b : UInt64) :
    execStmt p (d + 1) csSubOvfFun.body { σ with loc := [("a", .u64 a), ("b", .u64 b)] } =
      (evalBin .subOvf (.u64 a) (.u64 b)).map
        (fun v => ({ σ with loc := [("a", .u64 a), ("b", .u64 b)] }, .ret (some v))) :=
  execStmt_ret_some (evalExpr_lor
    (evalExpr_land (evalExpr_land rfl rfl) rfl)
    (evalExpr_land (evalExpr_land rfl rfl) rfl))

private theorem evalExpr_cond {σ : Store} {c a b : Expr} {y : Bool} {va vb : Value}
    (hc : evalExpr σ c = .ok (.bool y)) (ha : evalExpr σ a = .ok va) (hb : evalExpr σ b = .ok vb) :
    evalExpr σ (.cond c a b) = .ok (if y then va else vb) := by
  simp only [evalExpr, hc, ha, hb, bind, Except.bind]
  cases y <;> rfl

private theorem evalExpr_abs {σ : Store} {ec es ea : Expr} {y : Bool} {x : UInt64}
    (hc : evalExpr σ ec = .ok (.bool y))
    (hs : evalExpr σ es = .ok (.u64 (0 - x)))
    (ha : evalExpr σ ea = .ok (.u64 x)) :
    evalExpr σ (.cond ec es ea) = .ok (.u64 (if y then 0 - x else x)) := by
  rw [evalExpr_cond hc hs ha]
  cases y <;> rfl

private theorem evalExpr_lim {σ : Store} {ea eb : Expr} {na nb : Bool}
    (ha : evalExpr σ ea = .ok (.bool na)) (hb : evalExpr σ eb = .ok (.bool nb)) :
    evalExpr σ (.bin .add maxInt64 (.cast .u64 (.bin .ne ea eb))) =
      .ok (.u64 (0x7FFFFFFFFFFFFFFF + (if na != nb then 1 else 0))) := by
  simp only [evalExpr, maxInt64, ha, hb, bind, Except.bind]
  cases na <;> cases nb <;> rfl

private theorem evalExpr_mul_body {σ : Store} {elim eua eub : Expr} {lim ua ub : UInt64}
    (hlim : evalExpr σ elim = .ok (.u64 lim))
    (hua : evalExpr σ eua = .ok (.u64 ua))
    (hub : evalExpr σ eub = .ok (.u64 ub)) :
    evalExpr σ (.bin .land (.bin .ne eub (.lit (.u64 0))) (.bin .lt (.bin .div elim eub) eua)) =
      .ok (.bool ((ub != 0) && decide (lim / ub < ua))) := by
  simp only [evalExpr, hlim, hua, hub, bind, Except.bind]
  dsimp only [evalBin, evalDivMod]
  by_cases h0 : ub = 0
  · subst h0; rfl
  · have hb0 : (ub != 0) = true := by simp [h0]
    rw [if_neg h0, hb0]; rfl

theorem csMulOvfFun_eval (p : Program) (d : Nat) (σ : Store) (a b : UInt64) :
    execStmt p (d + 1) csMulOvfFun.body { σ with loc := [("a", .u64 a), ("b", .u64 b)] } =
      (evalBin .mulOvf (.u64 a) (.u64 b)).map
        (fun v => ({ σ with loc := [("a", .u64 a), ("b", .u64 b)] }, .ret (some v))) :=
  execStmt_ret_some (evalExpr_mul_body
    (evalExpr_lim rfl rfl)
    (evalExpr_abs rfl rfl rfl)
    (evalExpr_abs rfl rfl rfl))

end CSubset
