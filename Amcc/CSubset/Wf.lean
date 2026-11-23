import Amcc.CSubset.Eval

/-!
# AMCC — Phase 1: the well-formedness checker

A decidable implementation of the eleven obligations stated in
`Syntax.lean`'s docstring, plus two that only became visible once the semantics
existed (see "Obligations the semantics added" below).

`check` returns the list of violations rather than a bare `Bool`, because its
consumer is a *generator*: when Phase 3 emits a program that fails, "which
obligation, where" is the difference between a five-minute fix and an
afternoon. `Program.wf` is the Boolean view for stating theorems.

## What this file does and does not claim

It decides a syntactic predicate. It does **not** yet prove

```
theorem type_soundness : p.wf → execStmt … ≠ .error .typeErr ∧ … ≠ .error .unbound
```

which is the bridge Phase 3 wants: with it, `Err.typeErr`, `Err.unbound` and
`Err.depth` all become unreachable and the only remaining obligation on
generated code is freedom from `Err.oob`. That theorem is stated at the bottom
of this file as `TypeSound`, unproved, and is the honest first item of Phase 3's
budget — it is a progress-and-preservation argument over `Step`, not a
restatement of the checker.

Until it exists, the checker earns its keep the direct way: `Examples.tinyTable`
is checked to be well-formed *by computation*, so the program Phase 3 must
learn to generate is known to satisfy every obligation the design claims.

## Obligations the semantics added

Writing `Eval` surfaced two requirements that pure syntax did not:

- **Array sizes must fit in `u32`** (and be non-zero). The generated C compares
  a `uint32_t` loop counter against the bound; a bound at or above `2³²` would
  make that comparison mean something different from the Lean `Nat` one. Same
  for `forN` trip counts.
- **A global's type may not contain a pointer.** Globals are zero-initialised,
  and a non-null pointer has no zero — `zeroOfTy` returns `none`, which would
  make `initGlobals` fail at run time rather than at check time.
-/

namespace CSubset
namespace Wf

/-- One past the largest value a `uint32_t` bound may take. -/
def u32Bound : Nat := 4294967296

/-- `uint8_t`'s modulus, for the one place a bound has to fit a byte: an
`rpascal` count. -/
def u8Bound : Nat := 256

/-! ## Types -/

/-- Every struct name a type mentions. -/
def Ty.allStructs : Ty → List Ident
  | .scalar _ => []
  | .strct n  => [n]
  | .arr t _  => Ty.allStructs t
  | .ptr t    => Ty.allStructs t
  | .span     => []

/-- The struct names whose *layout* a type depends on. A pointer is exempt:
`Row *` needs no knowledge of `Row`'s size, which is why obligation 2 can
permit a pointer to a struct declared later or to the enclosing one. -/
def Ty.layoutDeps : Ty → List Ident
  | .scalar _ => []
  | .strct n  => [n]
  | .arr t _  => Ty.layoutDeps t
  | .ptr _    => []
  | .span     => []

/-- Obligation 3, with the `u32` bound the semantics added. A span is not
a storage type, so a type that mentions one fails here (card
`csubset-bytespan`). -/
def Ty.sizesOk : Ty → Bool
  | .scalar _ => true
  | .strct _  => true
  | .ptr t    => Ty.sizesOk t
  | .arr t n  => 0 < n && n < u32Bound && Ty.sizesOk t
  | .span     => false

def Ty.hasPtr : Ty → Bool
  | .scalar _ => false
  | .strct _  => false
  | .ptr _    => true
  | .arr t _  => Ty.hasPtr t
  | .span     => false

/-- The unsigned machine words: what arithmetic, comparison and `~` accept.
`u8` is one of them — `amc` increments a `u8` count and masks `u8` bytes, and
the C the printer emits does the same with `uint8_t`. -/
def isWord : Ty → Bool
  | .scalar .u8  => true
  | .scalar .u32 => true
  | .scalar .u64 => true
  | _            => false

def isPtrTy : Ty → Bool
  | .ptr _ => true
  | _      => false

/-- Which types a value may have — the image of `ValTy.toTy`. Reading anything
else into an expression would be a struct or array copy, which Phase 0 excluded. -/
def isValTy : Ty → Bool
  | .scalar _ => true
  | .ptr _    => true
  | .span     => true
  | _         => false

/-! ## Contexts -/

/-- What is in scope while checking one function body. `funs` holds only the
functions declared *before* this one, which is how obligation 4's acyclicity is
enforced: a callee that is not in this list is simply not found. -/
structure Ctx where
  structs : List StructDef
  globals : List GlobalDef
  funs    : List FunDef
  locals  : List (Ident × ValTy)
  /-- The host functions in scope (local change). -/
  hosts   : List HostDecl := []
  /-- The read-only globals in scope (`Program.ro`). -/
  ro      : List GlobalDef := []

def Ctx.host? (c : Ctx) (n : Ident) : Option HostDecl :=
  c.hosts.find? (fun h => h.name == n)

def Ctx.struct? (c : Ctx) (n : Ident) : Option StructDef :=
  c.structs.find? (fun sd => sd.name == n)

def Ctx.global? (c : Ctx) (n : Ident) : Option GlobalDef :=
  match c.globals.find? (fun g => g.name == n) with
  | some g => some g
  | none   => c.ro.find? (fun g => g.name == n)

def Ctx.fun? (c : Ctx) (n : Ident) : Option FunDef :=
  c.funs.find? (fun f => f.name == n)

def Ctx.local? (c : Ctx) (n : Ident) : Option ValTy :=
  (c.locals.find? (fun lv => lv.1 == n)).map Prod.snd

def Ctx.field? (c : Ctx) (sn : Ident) (f : Ident) : Option Ty := do
  let sd ← c.struct? sn
  let fv ← sd.fields.find? (fun fv => fv.1 == f)
  some fv.2

/-! ## Type inference

`none` means ill-typed. The statement checker turns that into a message. -/

/-- Obligation 6: a subscript is a literal or a `u32` local. -/
def indexOk (c : Ctx) : Index → Bool
  | .lit _ => true
  | .var x => c.local? x == some (.scalar .u32)

/-- Obligations 5 and 6. -/
def inferLVal (c : Ctx) : LVal → Option Ty
  | .var x   => (c.local? x).map ValTy.toTy
  | .glob g  => (c.global? g).map GlobalDef.ty
  | .deref p =>
    match c.local? p with
    | some (.ptr t)  => some t
    | some (.cptr t) => some t
    | _              => none
  | .fld l f =>
    match inferLVal c l with
    | some (.strct n) => c.field? n f
    | _               => none
  | .idx l i =>
    if indexOk c i then
      match inferLVal c l with
      | some (.arr t _) => some t
      | _               => none
    else none

/-- The root of an lvalue, as `LVal.root`, but as the tag obligation 7 tests. -/
def rootIsLocal : LVal → Bool
  | .var _   => true
  | .glob _  => false
  | .deref _ => false
  | .fld l _ => rootIsLocal l
  | .idx l _ => rootIsLocal l

/-- Whether an lvalue is rooted at a read-only global (`Program.ro`) or a
`const T *` local (`ValTy.cptr`). Assignments to such lvalues are rejected by
`checkStmt`. -/
@[simp] def rootIsRo (c : Ctx) : LVal → Bool
  | .var _   => false
  | .glob g  =>
    match c.globals.find? (fun d => d.name == g) with
    | some _ => false
    | none   => (c.ro.find? (fun d => d.name == g)).isSome
  | .deref p =>
    match (c.locals.find? (fun lv => lv.1 == p)).map Prod.snd with
    | some (.cptr _) => true
    | _              => false
  | .fld l _ => rootIsRo c l
  | .idx l _ => rootIsRo c l

/-- Whether a value type is `const T *` (`ValTy.cptr`). -/
@[simp] def _root_.CSubset.ValTy.isCptr : ValTy → Bool
  | .cptr _ => true
  | _       => false

/-- Whether a destination of type `dst` can receive a value of type `src`:
identical types, or `T *` (`ValTy.ptr t`) converted to `const T *`
(`ValTy.cptr t`). The reverse (`const T *` to `T *`) is refused. -/
@[simp] def _root_.CSubset.ValTy.canAccept : ValTy → ValTy → Bool
  | .cptr t, .ptr u => t == u
  | a,       b      => a == b

/-- Whether a pointer-valued expression produces a `const T *`: reading a
`const T *` local (`ValTy.cptr`), taking `&l` of a read-only lvalue
(`rootIsRo c l`), or a conditional with a `const T *` arm. -/
@[simp] def exprIsRoPtr (c : Ctx) : Expr → Bool
  | .rd (.var x) =>
    match (c.locals.find? (fun lv => lv.1 == x)).map Prod.snd with
    | some (.cptr _) => true
    | _              => false
  | .addr l      => rootIsRo c l
  | .cond _ a b  => exprIsRoPtr c a || exprIsRoPtr c b
  | _            => false

/-- Whether an assignment target lvalue has type `const T *`. Only a local/param
variable can have `ValTy.cptr` (struct fields have `Ty`). -/
@[simp] def lvalIsCptr (c : Ctx) : LVal → Bool
  | .var x =>
    match (c.locals.find? (fun lv => lv.1 == x)).map Prod.snd with
    | some (.cptr _) => true
    | _              => false
  | _ => false

def litTy : Lit → Ty
  | .u8 _   => .scalar .u8
  | .u32 _  => .scalar .u32
  | .u64 _  => .scalar .u64
  | .bool _ => .scalar .bool

def unTy : UnOp → Ty → Option Ty
  | .lnot,  .scalar .bool => some (.scalar .bool)
  | .bnot,  t             => if isWord t then some t else none
  | .isNeg, .scalar .u64  => some (.scalar .bool)
  | _, _                  => none

/-- Obligation 9, one line per operator group. -/
def binTy : BinOp → Ty → Ty → Option Ty
  | .add, a, b | .sub, a, b | .mul, a, b
  | .band, a, b | .bor, a, b | .bxor, a, b | .div, a, b | .mod, a, b | .shr, a, b | .shl, a, b =>
    if isWord a && a == b then some a else none
  | .lt, a, b | .le, a, b =>
    if isWord a && a == b then some (.scalar .bool) else none
  | .slt, a, b | .sle, a, b | .addOvf, a, b | .subOvf, a, b | .mulOvf, a, b =>
    if a == Ty.scalar .u64 && b == Ty.scalar .u64 then some (.scalar .bool) else none
  | .eq, a, b | .ne, a, b =>
    if a == b && (isWord a || a == Ty.scalar .bool || isPtrTy a)
    then some (.scalar .bool) else none
  | .land, a, b | .lor, a, b =>
    if a == Ty.scalar .bool && b == Ty.scalar .bool then some (.scalar .bool) else none

def inferExpr (c : Ctx) : Expr → Option Ty
  | .lit l => some (litTy l)
  | .null t => some (.ptr t)
  | .rd l  =>
    match inferLVal c l with
    | some t => if isValTy t then some t else none
    | none   => none
  | .un o e => do unTy o (← inferExpr c e)
  | .bin o e₁ e₂ => do binTy o (← inferExpr c e₁) (← inferExpr c e₂)
  | .cast t e => do
    let s ← inferExpr c e
    if isWord s || s == Ty.scalar .bool then some (.scalar t) else none
  -- Obligation 7 lives here: `&` is rejected on a local-rooted lvalue, which
  -- is what keeps every pointer value global-rooted and therefore non-dangling.
  | .addr l => do
    let t ← inferLVal c l
    if rootIsLocal l then none else some (.ptr t)
  | .cond e a b => do
    let tc ← inferExpr c e
    let ta ← inferExpr c a
    let tb ← inferExpr c b
    if tc == Ty.scalar .bool && ta == tb && isValTy ta then some ta else none
  -- Spans (card `csubset-bytespan`): `spanOf`'s lvalue is a `u8` array not
  -- rooted at a local (obligation 7, reused); offsets and lengths are `u32`.
  | .spanOf l o n => do
    let t ← inferLVal c l
    let to ← inferExpr c o
    let tn ← inferExpr c n
    match t with
    | .arr (.scalar .u8) _ =>
      if !rootIsLocal l && to == Ty.scalar .u32 && tn == Ty.scalar .u32
      then some .span else none
    | _ => none
  | .spanLen e => do
    if (← inferExpr c e) == Ty.span then some (.scalar .u32) else none
  | .spanAt e i => do
    let te ← inferExpr c e
    let ti ← inferExpr c i
    if te == Ty.span && ti == Ty.scalar .u32 then some (.scalar .u8) else none
  | .spanSub e o n => do
    let te ← inferExpr c e
    let to ← inferExpr c o
    let tn ← inferExpr c n
    if te == Ty.span && to == Ty.scalar .u32 && tn == Ty.scalar .u32
    then some .span else none

/-- Obligation 7, reported separately from type inference.

`inferExpr` already rejects `&local` by returning `none`, but "ill-typed
expression" is a poor thing to tell a code generator about the one rule that
keeps every pointer non-dangling. This pass names it.

Lvalues contain no expressions — `Index` is a literal or a variable — so there
is nothing to recurse into on the `rd` and `addr` branches. -/
def addrChecks : Expr → List String
  | .lit _      => []
  | .null _     => []
  | .rd _       => []
  | .un _ e     => addrChecks e
  | .cast _ e   => addrChecks e
  | .bin _ a b  => addrChecks a ++ addrChecks b
  | .cond c a b => addrChecks c ++ addrChecks a ++ addrChecks b
  | .addr l     =>
    if rootIsLocal l then
      [s!"& applied to a local-rooted lvalue: obligation 7 forbids taking the address of a frame"]
    else []
  | .spanOf l o n =>
    (if rootIsLocal l then
      [s!"span of a local-rooted lvalue: obligation 7 forbids taking the address of a frame"]
    else []) ++ addrChecks o ++ addrChecks n
  | .spanLen e     => addrChecks e
  | .spanAt e i    => addrChecks e ++ addrChecks i
  | .spanSub e o n => addrChecks e ++ addrChecks o ++ addrChecks n

/-! ## Statements -/

/-- Names a statement may assign to — used by obligation 8 to check that a loop
body leaves its loop variable alone. -/
def Stmt.assigns : Stmt → List Ident
  | .skip              => []
  | .assign (.var x) _ => [x]
  | .assign _ _        => []
  | .seq a b           => Stmt.assigns a ++ Stmt.assigns b
  | .cond _ a b        => Stmt.assigns a ++ Stmt.assigns b
  | .forN x _ b        => x :: Stmt.assigns b
  | .forW x _ _ b      => x :: Stmt.assigns b
  | .call (some x) _ _ => [x]
  | .call none _ _     => []
  | .ret _             => []
  | .trap _            => []
  | .host (some x) _ _ => [x]
  | .host none _ _     => []
  | .alloc x _ _       => [x]
  | .free _ _          => []

/-- Obligation 11: does every path through this statement end in a `return`?

A `forN` never counts — its trip count may be zero — which is why the generated
`find` ends with an unconditional `return CAP` after its loop. -/
def Stmt.alwaysReturns : Stmt → Bool
  | .ret _      => true
  -- `me_trap` does not return, so no path falls off the end through it.
  | .trap _     => true
  | .seq a b    => Stmt.alwaysReturns a || Stmt.alwaysReturns b
  | .cond _ a b => Stmt.alwaysReturns a && Stmt.alwaysReturns b
  | _           => false

/-- Check a statement. `ret` is the enclosing function's return type. -/
def checkStmt (c : Ctx) (ret : Option ValTy) : Stmt → List String
  | .skip => []
  | .assign l e =>
    addrChecks e ++
    match inferLVal c l, inferExpr c e with
    | some tl, some te =>
      if rootIsRo c l then [s!"assignment to read-only location"]
      else if !isValTy tl then [s!"assignment to non-scalar location"]
      else if tl == te && (!exprIsRoPtr c e || lvalIsCptr c l) then [] else [s!"assignment type mismatch"]
    | none, _ => [s!"ill-typed assignment target"]
    | _, none => [s!"ill-typed assigned expression"]
  | .seq a b => checkStmt c ret a ++ checkStmt c ret b
  | .cond e a b =>
    addrChecks e
      ++ (if inferExpr c e == some (Ty.scalar .bool) then [] else [s!"if condition is not bool"])
      ++ checkStmt c ret a ++ checkStmt c ret b
  | .forN x b body =>
    (if c.local? x == some (.scalar .u32) then [] else [s!"loop variable {x} is not a u32 local"])
      ++ (if indexOk c b then [] else [s!"loop bound is not a literal or a u32 local"])
      ++ (match b with
          | .lit n => if n < u32Bound then [] else [s!"loop bound {n} does not fit in u32"]
          | .var _ => [])
      ++ (if (Stmt.assigns body).contains x then [s!"loop body assigns to loop variable {x}"] else [])
      ++ checkStmt c ret body
  | .forW x b g body =>
    -- Local change: `forN`'s obligations, a `bool` guard, and (because the
    -- printed C re-reads a variable bound on every iteration) a body that
    -- leaves the bound alone.
    (if c.local? x == some (.scalar .u32) then [] else [s!"loop variable {x} is not a u32 local"])
      ++ (if indexOk c b then [] else [s!"loop bound is not a literal or a u32 local"])
      ++ (match b with
          | .lit n => if n < u32Bound then [] else [s!"loop bound {n} does not fit in u32"]
          | .var n => if (Stmt.assigns body).contains n then [s!"loop body assigns to loop bound {n}"] else [])
      ++ (if (Stmt.assigns body).contains x then [s!"loop body assigns to loop variable {x}"] else [])
      ++ addrChecks g
      ++ (if inferExpr c g == some (Ty.scalar .bool) then [] else [s!"loop guard is not bool"])
      ++ checkStmt c ret body
  | .ret none =>
    if ret.isNone then [] else [s!"bare return in a value-returning function"]
  | .ret (some e) =>
    addrChecks e ++
    match ret, inferExpr c e with
    | some rt, some te =>
      if rt.toTy == te && (!exprIsRoPtr c e || rt.isCptr) then [] else [s!"return type mismatch"]
    | none, _          => [s!"value returned from a void function"]
    | _, none          => [s!"ill-typed return expression"]
  | .trap k =>
    if k < 2 ^ 31 then [] else [s!"trap code {k} does not fit in int"]
  | .call dst f args =>
    match c.fun? f with
    -- Obligation 4: not found means not declared earlier, so this also rejects
    -- recursion and any call cycle.
    | none => [s!"call to {f}: not declared before this function"]
    | some fd =>
      let argChecks :=
        args.flatMap addrChecks ++
        if args.length != fd.params.length then [s!"call to {f}: wrong number of arguments"]
        else (List.zip args fd.params).flatMap (fun ap =>
          if inferExpr c ap.1 == some ap.2.2.toTy && (!exprIsRoPtr c ap.1 || ap.2.2.isCptr) then []
          else [s!"call to {f}: argument type mismatch"])
      let dstChecks :=
        match dst, fd.ret with
        | none,   _        => []
        | some x, some rt  =>
          match c.local? x with
          | some lt =>
            if lt.canAccept rt then [] else [s!"call to {f}: destination {x} has the wrong type"]
          | none => [s!"call to {f}: destination {x} has the wrong type"]
        | some _, none     => [s!"call to {f}: void function used as a value"]
      argChecks ++ dstChecks
  | .alloc x t n =>
    -- The target is a local of type `t *`; `t` has a zero value (its sizes
    -- are positive and its structs exist); a count goes with an array type,
    -- and an array type with a count, so the type tells a row from an array.
    (if c.local? x == some (.ptr t) then [] else [s!"alloc: {x} is not a local of the allocated pointer type"])
      ++ (if Ty.sizesOk t then [] else [s!"alloc into {x}: bad array size"])
      ++ (Ty.allStructs t).flatMap (fun n =>
          if (c.structs.map StructDef.name).contains n then [] else [s!"alloc into {x}: unknown struct {n}"])
      ++ (match t, n with
          | .arr _ _, some i =>
            if indexOk c i then [] else [s!"alloc into {x}: count is not a literal or a u32 local"]
          | .arr _ _, none => [s!"alloc into {x}: an array needs a count"]
          | _, some _ => [s!"alloc into {x}: a count needs an array type"]
          | _, none => [])
  | .free x t =>
    if c.local? x == some (.ptr t) then [] else [s!"free: {x} is not a local of the freed pointer type"]
  | .host dst f args =>
    -- Local change: a host call is checked against the host's declaration.
    match c.host? f with
    | none => [s!"host call to {f}: not a declared host function"]
    | some hd =>
      let argChecks :=
        args.flatMap addrChecks ++
        if args.length != hd.params.length then [s!"host call to {f}: wrong number of arguments"]
        else (List.zip args hd.params).flatMap (fun ap =>
          if inferExpr c ap.1 == some ap.2.toTy && (!exprIsRoPtr c ap.1 || ap.2.isCptr) then []
          else [s!"host call to {f}: argument type mismatch"])
      let dstChecks :=
        match dst, hd.ret with
        | none,   _        => []
        | some x, some rt  =>
          match c.local? x with
          | some lt =>
            if lt.canAccept rt then [] else [s!"host call to {f}: destination {x} has the wrong type"]
          | none => [s!"host call to {f}: destination {x} has the wrong type"]
        | some _, none     => [s!"host call to {f}: void host function used as a value"]
      argChecks ++ dstChecks

/-! ## Declarations -/

def dups (xs : List Ident) : List Ident :=
  xs.filter (fun x => 1 < xs.countP (fun y => y == x)) |>.eraseDups

/-- Obligation 1 for one list of names. Public (not `private`) because the
`GenWellFormed` proof needs to reason about `check`'s components by name. -/
def distinct (what : String) (xs : List Ident) : List String :=
  (dups xs).map (fun x => s!"duplicate {what}: {x}")

/-- Obligations 2 and 3 for the struct table: each struct's layout may only
depend on structs already declared, which is what makes `zeroTable` and
`Value` well-founded. -/
def checkStructs (structs : List StructDef) : List String :=
  distinct "struct" (structs.map StructDef.name)
    ++ (structs.zipIdx.flatMap (fun sdi =>
      let sd := sdi.1
      let earlier := (structs.take sdi.2).map StructDef.name
      let allNames := structs.map StructDef.name
      distinct s!"field of {sd.name}" (sd.fields.map Prod.fst)
        ++ sd.fields.flatMap (fun fv =>
          (if Ty.sizesOk fv.2 then [] else [s!"{sd.name}.{fv.1}: bad array size"])
            ++ (Ty.allStructs fv.2).flatMap (fun n =>
                if allNames.contains n then [] else [s!"{sd.name}.{fv.1}: unknown struct {n}"])
            ++ (Ty.layoutDeps fv.2).flatMap (fun n =>
                if earlier.contains n then []
                else [s!"{sd.name}.{fv.1}: struct {n} is not declared earlier"]))))

@[simp] def allGlobals (globals ro : List GlobalDef) : List GlobalDef :=
  match ro with
  | [] => globals
  | _  => globals ++ ro

def checkGlobals (structs : List StructDef) (globals : List GlobalDef)
    (ro : List GlobalDef := []) : List String :=
  let all := allGlobals globals ro
  distinct "global" (all.map GlobalDef.name)
    ++ all.flatMap (fun g =>
      (if Ty.sizesOk g.ty then [] else [s!"global {g.name}: bad array size"])
        -- A global of pointer type is fine now: its zero value is NULL.
        ++ (Ty.allStructs g.ty).flatMap (fun n =>
            if (structs.map StructDef.name).contains n then []
            else [s!"global {g.name}: unknown struct {n}"]))

/-- Obligations 1 and 10 for a function, then its body.

Local initialisers are checked in a context holding the parameters and the
*earlier* locals only — the same left-to-right discipline `buildFrame` uses at
run time, so a checked initialiser cannot read a local that has not been
built yet. -/
def checkFun (structs : List StructDef) (globals : List GlobalDef)
    (earlier : List FunDef) (fd : FunDef) (hosts : List HostDecl := [])
    (ro : List GlobalDef := []) : List String :=
  let names := fd.params.map Prod.fst ++ fd.locals.map LocalDef.name
  let base : Ctx := { structs, globals, funs := earlier, locals := fd.params, hosts, ro }
  let initChecks :=
    (fd.locals.zipIdx.flatMap (fun ldi =>
      let ld := ldi.1
      let ctx : Ctx :=
        { base with
          locals := fd.params ++ ((fd.locals.take ldi.2).map (fun l => (l.name, l.ty))) }
      addrChecks ld.init ++
      match inferExpr ctx ld.init with
      | none    => [s!"{fd.name}: initialiser of {ld.name} is ill-typed"]
      | some t  =>
        if ld.ty.toTy == t && (!exprIsRoPtr ctx ld.init || ld.ty.isCptr) then []
        else [s!"{fd.name}: initialiser of {ld.name} has the wrong type"]))
  let full : Ctx :=
    { base with locals := fd.params ++ fd.locals.map (fun l => (l.name, l.ty)) }
  distinct s!"name in {fd.name}" names
    ++ initChecks
    ++ checkStmt full fd.ret fd.body
    ++ (match fd.ret with
        | none   => []
        | some _ =>
          if Stmt.alwaysReturns fd.body then []
          else [s!"{fd.name}: not every path returns a value"])

/-- The whole checker. An empty result means every obligation holds. -/
def check (p : Program) : List String :=
  checkStructs p.structs
    ++ checkGlobals p.structs p.globals p.ro
    ++ distinct "function" (p.funs.map FunDef.name)
    ++ p.funs.zipIdx.flatMap (fun fdi =>
        checkFun p.structs p.globals (p.funs.take fdi.2) fdi.1 p.hosts p.ro)

end Wf

/-! ## `LawfulBEq` for the syntax types

The `deriving` handler registers `BEq` and not the lawfulness, so `t == t`
cannot be discharged and `t₁ == t₂` cannot be turned back into `t₁ = t₂` —
which every well-formedness proof needs, because `checkStmt` compares types
with `==` and the obligations are stated with `=`. Written for the array table
first and moved here when `Llist`'s proof needed the same three; the same gap
`Amcc/CSubset/Value.lean` closes for `PathStep`, `Root` and `Path`. -/

instance : LawfulBEq ScalarTy where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by cases a <;> rfl

private theorem ty_eq_of_beq : ∀ (a b : Ty), (a == b) = true → a = b
  | .scalar x, .scalar y, h => by rw [eq_of_beq (show (x == y) = true from h)]
  | .scalar _, .strct _, h => Bool.noConfusion h
  | .scalar _, .arr _ _, h => Bool.noConfusion h
  | .scalar _, .ptr _, h => Bool.noConfusion h
  | .strct _, .scalar _, h => Bool.noConfusion h
  | .strct m, .strct n, h => by rw [eq_of_beq (show (m == n) = true from h)]
  | .strct _, .arr _ _, h => Bool.noConfusion h
  | .strct _, .ptr _, h => Bool.noConfusion h
  | .arr _ _, .scalar _, h => Bool.noConfusion h
  | .arr _ _, .strct _, h => Bool.noConfusion h
  | .arr t m, .arr u n, h => by
    have h' := Bool.and_eq_true_iff.mp (show ((t == u) && (m == n)) = true from h)
    rw [ty_eq_of_beq t u h'.1, eq_of_beq h'.2]
  | .arr _ _, .ptr _, h => Bool.noConfusion h
  | .ptr _, .scalar _, h => Bool.noConfusion h
  | .ptr _, .strct _, h => Bool.noConfusion h
  | .ptr _, .arr _ _, h => Bool.noConfusion h
  | .ptr t, .ptr u, h => by rw [ty_eq_of_beq t u (show (t == u) = true from h)]
  | .span, .span, _ => rfl
  | .span, .scalar _, h | .span, .strct _, h | .span, .arr _ _, h | .span, .ptr _, h =>
    Bool.noConfusion h
  | .scalar _, .span, h | .strct _, .span, h | .arr _ _, .span, h | .ptr _, .span, h =>
    Bool.noConfusion h

private theorem ty_beq_rfl : ∀ t : Ty, (t == t) = true
  | .scalar x => show (x == x) = true from beq_self_eq_true x
  | .strct n => show (n == n) = true from beq_self_eq_true n
  | .arr t n => show ((t == t) && (n == n)) = true by
      rw [ty_beq_rfl t, beq_self_eq_true n]; rfl
  | .ptr t => ty_beq_rfl t
  | .span => rfl

instance : LawfulBEq Ty where
  eq_of_beq {a b} h := ty_eq_of_beq a b h
  rfl {a} := ty_beq_rfl a

instance : LawfulBEq ValTy where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | exact Bool.noConfusion h
      | rw [eq_of_beq (α := ScalarTy) h]
      | rw [eq_of_beq (α := Ty) h]
  rfl {a} := by cases a with
    | scalar t => exact beq_self_eq_true t
    | ptr t => exact beq_self_eq_true t
    | cptr t => exact beq_self_eq_true t
    | span => rfl


/-! ## Distinctness, characterised

`dups` is the checker's answer to obligation 1 and every generator has to prove
its own name lists clean, so the characterisation belongs here rather than in
whichever template needed it first — which was the array table, from where it
moved when `Layout` and the three ctype-model templates needed the same two
lemmas. -/

private theorem eraseDupsBy_loop_ne_nil {α} (r : α → α → Bool) :
    ∀ (l acc : List α), acc ≠ [] → List.eraseDupsBy.loop r l acc ≠ []
  | [], acc, h => by simpa [List.eraseDupsBy.loop] using h
  | b :: bs, acc, h => by
    cases hb : acc.any (r b) with
    | true => simpa [List.eraseDupsBy.loop, hb] using
        eraseDupsBy_loop_ne_nil r bs acc h
    | false => simpa [List.eraseDupsBy.loop, hb] using
        eraseDupsBy_loop_ne_nil r bs (b :: acc) (by simp)

private theorem eraseDups_ne_nil {α} [BEq α] {a : α} {as : List α} :
    (a :: as).eraseDups ≠ [] := by
  cases ha : ([] : List α).any (BEq.beq a) with
  | true => simp at ha
  | false =>
    show List.eraseDupsBy _ _ ≠ []
    simp only [List.eraseDupsBy, List.eraseDupsBy.loop, ha]
    exact eraseDupsBy_loop_ne_nil _ as [a] (by simp)

private theorem countP_le_one_of_pairwise {xs : List String}
    (h : xs.Pairwise (· ≠ ·)) : ∀ x ∈ xs, xs.countP (fun y => y == x) ≤ 1 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    intro x hx
    rw [List.countP_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hz : l.countP (fun y => y == x) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        simp only [Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq]
        exact fun e => (h.1 b hb) e.symm
      simp [hz]
    · have hne : (a == x) = false := beq_eq_false_iff_ne.mpr (h.1 x hx)
      simpa [hne] using ih h.2 x hx

private theorem pairwise_of_countP_le_one {xs : List String}
    (h : ∀ x ∈ xs, xs.countP (fun y => y == x) ≤ 1) : xs.Pairwise (· ≠ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons]
    refine ⟨fun b hb hab => ?_, ih fun x hx => ?_⟩
    · have hcount : l.countP (fun y => y == a) + 1 ≤ 1 := by
        simpa [List.countP_cons] using h a (by simp)
      have hone : 0 < l.countP (fun y => y == a) :=
        List.countP_pos_iff.mpr ⟨b, hb, by simp [hab.symm]⟩
      omega
    · have htail : l.countP (fun y => y == x)
          ≤ (a :: l).countP (fun y => y == x) := by
        rw [List.countP_cons]; omega
      exact Nat.le_trans htail (h x (List.mem_cons_of_mem a hx))

/-- The `dups`-based distinctness check, characterised. Stated for `Wf.dups`;
`Schema.dups` has the same definition, so `schemaDups_eq_nil_iff` below reuses
this proof verbatim. -/
theorem dups_eq_nil_iff {xs : List Ident} :
    Wf.dups xs = [] ↔ xs.Pairwise (· ≠ ·) := by
  constructor
  · intro h
    rw [Wf.dups] at h
    have hfl : xs.filter (fun x => 1 < xs.countP (fun y => y == x)) = [] := by
      cases hfl : xs.filter (fun x => 1 < xs.countP (fun y => y == x)) with
      | nil => rfl
      | cons a as => rw [hfl] at h; exact absurd h eraseDups_ne_nil
    apply pairwise_of_countP_le_one
    intro x hx
    simpa using List.filter_eq_nil_iff.mp hfl x hx
  · intro h
    rw [Wf.dups]
    have hfl : xs.filter (fun x => 1 < xs.countP (fun y => y == x)) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by
        simpa using countP_le_one_of_pairwise h a ha
    rw [hfl]
    rfl

/-- `Wf.distinct` succeeds exactly on pairwise-distinct names. `what` is
implicit so the lemma can serve as a `simp` rewrite for any message label. -/
theorem distinct_eq_nil {what : String} {xs : List Ident}
    (h : xs.Pairwise (· ≠ ·)) : Wf.distinct what xs = [] := by
  rw [Wf.distinct, dups_eq_nil_iff.mpr h]
  rfl

/-- The Boolean view, for stating theorems. -/
def Program.wf (p : Program) : Bool := (Wf.check p).isEmpty

/-! ## The bridge Phase 3 needs

Stated, not proved. See this file's header: this is a
progress-and-preservation argument over `Step`, and it is the first item on
Phase 3's budget rather than something the checker gives for free.

With it, three of `Err`'s four constructors become unreachable for accepted
programs and the only obligation left on generated code is freedom from
`Err.oob` — which is the shape the milestone's simulation proof wants. -/
def TypeSound : Prop :=
  ∀ (p : Program) (f : Ident) (args : List Value) (e : Err),
    p.wf = true → runProgram p f args = .error e → e = .oob

end CSubset
