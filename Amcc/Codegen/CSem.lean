import Amcc.Codegen.Parse
import Amcc.Codegen.IntC
import Amcc.Codegen.SpanC

/-!
# Formal ISO C17 operational semantics for AMCC's printed C dialect (`CSem`)

`IntC` models C17's integer promotion and conversion rules; `SpanC` models
C17's byte-array pointer arithmetic (`amcc_span_of`, `amcc_span_sub`, `s.p[i]`,
`s.n`). This module integrates both into a complete big-step ISO C17
operational semantics directly over the **raw C AST parsed from printed C
text** (`Parse.PLVal`, `Parse.PExpr`, `Parse.PStmt`), *before* `Parse.resolve*`
recovers `CSubset.Program`.

## What is genuinely C17 here (not a copy of `CSubset.Eval`)

1. **Integer promotions & usual arithmetic conversions (`IntC`):** every
   stored scalar carries its C type (`_Bool`, `uint8_t`, `int`, `uint32_t`,
   `uint64_t`) and mathematical `Int`. Bare arithmetic/bitwise operators run
   raw `IntC.cBin` / `IntC.cUn` — `uint8_t` promotes to 32-bit signed `int`
   (C17 6.3.1.1p2), signed overflow is UB (`none`, 6.5p5), division/modulo by
   zero is UB (`none`, 6.5.5p5), and shift ≥ width is UB (`none`, 6.5.7p3).
   A `uint8_t` operation only wraps modulo 256 when the printed C carries an
   explicit `(uint8_t)` cast (`PExpr.cast .u8`, C17 6.3.1.3p2).
2. **Integer constants (C17 6.4.4.1 & `<stdbool.h>` 7.18p3):** `Nu` has type
   `unsigned int` (`CTy.uint`), `Null` has type `unsigned long long`
   (`CTy.ull`), and `true`/`false` have type `int` (`1`/`0`).
3. **Storage conversions (C17 6.5.16.1p2, 6.5.2.2p7, 6.7.9, 6.8.6.4p3):**
   assigning into a scalar lvalue, passing a parameter, initializing a local,
   or returning from a value-returning function converts the rvalue to the
   destination's declared C type (`IntC.conv`).
4. **Lexical name lookup & arrow (C17 6.2.1, 6.5.2.3p4):** `PLVal.name x`
   resolves innermost-first (current frame local/param, else global, else
   read-only global); `p->f` (`PLVal.arrow p f`) is `(*p).f`.
5. **Truthiness (C17 6.5.13, 6.5.14, 6.5.15, 6.8.4.1):** `&&`, `||`, `!`,
   `?:`, `if`, and `forW` test `c.v ≠ 0` on any scalar (`_Bool` or `int`),
   producing `int` `0`/`1`.
6. **Byte spans (`SpanC`):** `amcc_span_of`, `amcc_span_sub`, `s.p[i]`, `s.n`
   use C17 array pointer arithmetic (6.5.6p8, 6.5.3.2p4), checking live
   arrays and one-past-the-end bounds.
7. **Signed-word `static inline` helpers (`cs_*`):** `cs_is_neg`, `cs_slt`,
   `cs_sle`, `cs_add_ovf`, `cs_sub_ovf`, `cs_mul_ovf` are evaluated by
   executing their actual C17 unsigned 64-bit expressions.
8. **True C17 `for` loops (C17 6.8.5.3):** `for (x = 0u; x < b; ++x)` and
   `for (x = 0u; (x < b) && g; ++x)` **re-evaluate the bound `b` on every
   iteration** and increment `x` with `IntC.cBin .add x 1u`.
9. **Undefined behaviour = stuck:** every C17 UB condition has no derivation
   in `CEvalStmt` / `CCallFun`. Proving existence of a `CCallFun` derivation
   therefore establishes freedom from all modelled C17 UB.

## Two-stage factorization of `Parse.program2`

`parseC` runs Stage 1 of `Parse.program2` (lexing + grammar parsing into
`CProgram`), and `resolveC` runs Stage 2 (resolving `CProgram` to
`CSubset.Program`). `program2_eq_parseC_bind_resolveC` proves they compose
to `Parse.program2` identically.
-/

namespace Codegen
namespace CSem

open CSubset Parse IntC SpanC

/-! ## Raw parsed C17 program (Stage 1 output of `Parse.program2`) -/

/-- A parsed C function definition before name/type resolution. -/
structure CFunDef where
  sig    : Parse.Sig
  locals : List (Ident × ValTy × Parse.PExpr)
  body   : Parse.PStmt
  deriving Repr

instance : Inhabited Parse.Sig := ⟨⟨"", [], none⟩⟩
instance : Inhabited CFunDef := ⟨⟨default, [], .skip⟩⟩

/-- A parsed C translation unit (split header + implementation) before
resolution back to `CSubset.Program`. -/
structure CProgram where
  structs  : List StructDef
  globals  : List GlobalDef
  ro       : List GlobalDef := []
  consts   : List ConstDef := []
  funs     : List CFunDef
  hosts    : List HostDecl := []
  hasTrap  : Bool := false
  hasAlloc : Bool := false
  hasSpan  : Bool := false
  deriving Repr, Inhabited

/-- Stage 1 of `Parse.program2`: lex and parse the header and implementation
bodies into a raw C17 `CProgram`, checking header/impl consistency. -/
def parseC (hosts : List HostDecl) (h c : String) : Option CProgram := do
  let (ai, his) : Bool × List Item := match ← Parse.items h with
    | .allocInc :: is => (true, is)
    | is => (false, is)
  let (sh, his) : Bool × List Item := match his with
    | .spanHdr :: is => (true, is)
    | is => (false, is)
  let (tp, ss, cs, gs, ros, ps) ← Parse.headerParts his
  let (gs', ros', fs) ← Parse.implParts (← Parse.items c)
  if gs' ≠ gs || ros' ≠ ros then none
  if ps ≠ fs.map (·.1) then none
  pure
    { structs  := ss
    , globals  := gs
    , ro       := ros
    , consts   := cs
    , funs     := fs.map (fun (sg, ls, b) => ⟨sg, ls, b⟩)
    , hosts    := hosts
    , hasTrap  := tp
    , hasAlloc := ai
    , hasSpan  := sh }

/-- Stage 2 of `Parse.program2`: resolve a parsed C17 `CProgram` into a
`CSubset.Program`. -/
def resolveC (cp : CProgram) : Option Program := do
  let ctx : Parse.Ctx :=
    { structs := cp.structs
    , globals := Wf.allGlobals cp.globals cp.ro
    , funs    := cp.funs.map (·.sig)
    , hosts   := cp.hosts
    , scope   := []
    , ret     := none }
  let funs ← cp.funs.mapM fun fd => Parse.resolveFun ctx fd.sig fd.locals fd.body
  if cp.hasTrap ≠ funs.any (fun fd => Print.Stmt.hasTrap fd.body) then none
  if cp.hasAlloc ≠ funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then none
  let p : Program :=
    { structs := cp.structs
    , globals := cp.globals
    , funs    := funs
    , hosts   := cp.hosts
    , ro      := cp.ro
    , consts  := cp.consts }
  if cp.hasSpan ≠ Print.usesSpan (Codegen.header p) then none
  pure p

private theorem mapM_map_cfun (ctx : Parse.Ctx)
    (fs : List (Parse.Sig × List (Ident × ValTy × Parse.PExpr) × Parse.PStmt)) :
    (fs.map (fun (sg, ls, b) => CFunDef.mk sg ls b)).mapM
        (fun fd => Parse.resolveFun ctx fd.sig fd.locals fd.body) =
      fs.mapM (fun (sg, ls, b) => Parse.resolveFun ctx sg ls b) := by
  induction fs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨sg, ls, b⟩
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind]
    cases Parse.resolveFun ctx sg ls b with
    | none => rfl
    | some fd => simp only [ih]

private theorem program2_tail (hosts : List HostDecl) (c : String) (ai sh : Bool) (his : List Item) :
    (Option.bind (Parse.headerParts his) fun ⟨tp, ss, cs, gs, ros, ps⟩ =>
      Option.bind (Parse.items c) fun cis =>
      Option.bind (Parse.implParts cis) fun ⟨gs', ros', fs⟩ =>
        if (decide (gs' ≠ gs) || decide (ros' ≠ ros)) = true then none
        else if ps ≠ fs.map (·.1) then none
        else Option.bind
          (fs.mapM fun (x : Parse.Sig × List (Ident × ValTy × Parse.PExpr) × Parse.PStmt) =>
            Parse.resolveFun
              { structs := ss, globals := Wf.allGlobals gs ros, funs := ps,
                hosts := hosts, scope := [], ret := none } x.1 x.2.1 x.2.2) fun funs =>
          if tp ≠ funs.any (fun fd => Print.Stmt.hasTrap fd.body) then none
          else if ai ≠ funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then none
          else
            let p : Program := { structs := ss, globals := gs, funs := funs, hosts := hosts, ro := ros, consts := cs }
            if sh ≠ Print.usesSpan (Codegen.header p) then none
            else some p)
    =
    Option.bind
      (Option.bind (Parse.headerParts his) fun ⟨tp, ss, cs, gs, ros, ps⟩ =>
        Option.bind (Parse.items c) fun cis =>
        Option.bind (Parse.implParts cis) fun ⟨gs', ros', fs⟩ =>
          if (decide (gs' ≠ gs) || decide (ros' ≠ ros)) = true then none
          else if ps ≠ fs.map (·.1) then none
          else some (CProgram.mk ss gs ros cs
            (fs.map fun (x : Parse.Sig × List (Ident × ValTy × Parse.PExpr) × Parse.PStmt) =>
              CFunDef.mk x.1 x.2.1 x.2.2) hosts tp ai sh))
      resolveC := by
  cases Parse.headerParts his with
  | none => rfl
  | some r =>
    rcases r with ⟨tp, ss, cs, gs, ros, ps⟩
    simp only [Option.bind_some]
    cases Parse.items c with
    | none => rfl
    | some cis =>
      simp only [Option.bind_some]
      cases Parse.implParts cis with
      | none => rfl
      | some r' =>
        rcases r' with ⟨gs', ros', fs⟩
        simp only [Option.bind_some]
        by_cases h1 : (decide (gs' ≠ gs) || decide (ros' ≠ ros)) = true
        · rw [if_pos h1, if_pos h1]; rfl
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : ps ≠ fs.map (·.1)
          · rw [if_pos h2, if_pos h2]; rfl
          · rw [if_neg h2, if_neg h2]
            simp only [resolveC, bind, Option.bind, Option.pure_def]
            have hps : fs.map Prod.fst = ps := (Classical.not_not.mp h2).symm
            have hsig : (List.map (fun x : Parse.Sig × List (Ident × ValTy × Parse.PExpr) × Parse.PStmt =>
                CFunDef.mk x.1 x.2.1 x.2.2) fs).map CFunDef.sig = ps := by
              rw [List.map_map]; exact hps
            rw [hsig, mapM_map_cfun]

/-- **`Parse.program2` factors identically into `parseC` followed by `resolveC`.** -/
theorem program2_eq_parseC_bind_resolveC (hosts : List HostDecl) (h c : String) :
    Parse.program2 hosts h c = (parseC hosts h c).bind resolveC := by
  unfold Parse.program2 parseC
  simp only [bind, Option.pure_def]
  cases Parse.items h with
  | none => rfl
  | some his0 =>
    simp only [Option.bind_some]
    cases his0 with
    | nil => exact program2_tail hosts c false false []
    | cons x xs =>
      cases x with
      | allocInc =>
        cases xs with
        | nil => exact program2_tail hosts c true false []
        | cons y ys =>
          cases y with
          | spanHdr => exact program2_tail hosts c true true ys
          | _ => exact program2_tail hosts c true false (_ :: ys)
      | spanHdr => exact program2_tail hosts c false true xs
      | _ => exact program2_tail hosts c false false (_ :: xs)

/-! ## ISO C17 values, memory, and storage conversions -/

/-- A runtime value in the C17 operational model. -/
inductive Val where
  | scalar : IntC.CVal → Val
  | null   : Val
  | ptr    : Path → Val
  | span   : SpanC.CSpan → Val
  | strct  : List (Ident × Val) → Val
  | arr    : List Val → Val
  deriving Inhabited

/-- Environment mapping names to C17 values. -/
abbrev CEnv := List (Ident × Val)

/-- Heap mapping monotone block identities to C17 object values. -/
abbrev CHeap := List (Nat × Val)

/-- Lookup in a `CEnv` (first matching entry). -/
def CEnv.get? : CEnv → Ident → Option Val
  | [], _ => none
  | (k, v) :: rest, x => if x == k then some v else CEnv.get? rest x

/-- Update an existing binding in a `CEnv`. -/
def CEnv.set : CEnv → Ident → Val → CEnv
  | [], _, _ => []
  | (k, v) :: rest, x, w => if x == k then (k, w) :: rest else (k, v) :: CEnv.set rest x w

/-- Lookup in a `CHeap`. -/
def CHeap.get? : CHeap → Nat → Option Val
  | [], _ => none
  | (b, v) :: rest, n => if n == b then some v else CHeap.get? rest n

/-- Update an existing block in a `CHeap`. -/
def CHeap.set : CHeap → Nat → Val → CHeap
  | [], _, _ => []
  | (b, v) :: rest, n, w => if n == b then (b, w) :: rest else (b, v) :: CHeap.set rest n w

/-- One structural step inside a C17 aggregate value. -/
def Val.getStep : Val → PathStep → Option Val
  | .strct fs, .fld f => CEnv.get? fs f
  | .arr vs,   .idx i => vs[i]?
  | _,         _      => none

/-- Follow a sequence of path steps inside a C17 value. -/
def Val.getPath : Val → List PathStep → Option Val
  | v, []      => some v
  | v, s :: ss => (v.getStep s).bind (·.getPath ss)

/-- Update one structural step inside a C17 aggregate value. -/
def Val.setStep : Val → PathStep → Val → Option Val
  | .strct fs, .fld f, w =>
    match CEnv.get? fs f with
    | some _ => some (.strct (CEnv.set fs f w))
    | none   => none
  | .arr vs, .idx i, w =>
    if i < vs.length then some (.arr (vs.set i w)) else none
  | _, _, _ => none

/-- Update at a path inside a C17 value. -/
def Val.setPath : Val → List PathStep → Val → Option Val
  | _, [],      w => some w
  | v, s :: ss, w =>
    (v.getStep s).bind fun sub =>
      (sub.setPath ss w).bind fun sub' =>
        v.setStep s sub'

/-- A host call event recorded in C17 execution. -/
abbrev CEvent := Ident × List Val

/-- The host's reply to a C17 host call. -/
inductive CHostReply where
  | ret   : Option Val → CHostReply
  | trap  : Nat → CHostReply
  | stuck : CHostReply
  deriving Inhabited

/-- Host environment for C17 host calls. -/
structure CHost where
  reply : Ident → List Val → List CEvent → CHostReply

def CHost.none : CHost := ⟨fun _ _ _ => .stuck⟩

instance : Inhabited CHost := ⟨CHost.none⟩

/-- Full C17 runtime state during statement execution. -/
structure CStore where
  glb  : CEnv
  loc  : CEnv
  hp   : CHeap
  next : Nat
  tr   : List CEvent := []
  host : CHost := CHost.none
  ah   : List AllocEv := []
  al   : Alloc := Alloc.always
  ro   : CEnv := []
  deriving Inhabited

/-- C17 memory that persists across function calls. -/
structure CMem where
  glb  : CEnv
  hp   : CHeap
  next : Nat
  tr   : List CEvent := []
  host : CHost := CHost.none
  ah   : List AllocEv := []
  al   : Alloc := Alloc.always
  ro   : CEnv := []
  deriving Inhabited

def CMem.toStore (m : CMem) (loc : CEnv) : CStore :=
  { glb := m.glb, loc := loc, hp := m.hp, next := m.next,
    tr := m.tr, host := m.host, ah := m.ah, al := m.al, ro := m.ro }

def CStore.toMem (σ : CStore) : CMem :=
  { glb := σ.glb, hp := σ.hp, next := σ.next,
    tr := σ.tr, host := σ.host, ah := σ.ah, al := σ.al, ro := σ.ro }

def CStore.getLocal (σ : CStore) (x : Ident) : Option Val := CEnv.get? σ.loc x

def CStore.setLocal (σ : CStore) (x : Ident) (v : Val) : CStore :=
  { σ with loc := CEnv.set σ.loc x v }

def CStore.rootVal (σ : CStore) : Root → Option Val
  | .glob g => CEnv.get? σ.glb g
  | .blk b  => CHeap.get? σ.hp b
  | .ro g   => CEnv.get? σ.ro g

def CStore.setRoot (σ : CStore) : Root → Val → CStore
  | .glob g, v => { σ with glb := CEnv.set σ.glb g v }
  | .blk b,  v => { σ with hp := CHeap.set σ.hp b v }
  | .ro g,   v => { σ with ro := CEnv.set σ.ro g v }

def CStore.readPath (σ : CStore) (p : Path) : Option Val :=
  (σ.rootVal p.root).bind (·.getPath p.steps)

def CStore.writePath (σ : CStore) (p : Path) (w : Val) : Option CStore :=
  (σ.rootVal p.root).bind fun rv =>
    (rv.setPath p.steps w).map (σ.setRoot p.root)

def CStore.allocBlock (σ : CStore) (v : Val) : CStore × Path :=
  ({ σ with hp := (σ.next, v) :: σ.hp, next := σ.next + 1 }, ⟨.blk σ.next, []⟩)

def CStore.freeBlock (σ : CStore) (b : Nat) : CStore :=
  { σ with hp := σ.hp.filter (fun kv => !(kv.1 == b)) }

/-! ### C17 zero values and storage conversions -/

/-- Zero value of a scalar C type (C17 6.7.9p10). -/
def cZeroScalar : ScalarTy → IntC.CVal
  | .u8   => ⟨.uchar, 0⟩
  | .u32  => ⟨.uint, 0⟩
  | .u64  => ⟨.ull, 0⟩
  | .bool => ⟨.bool, 0⟩

/-- Zero-initialized C17 object of type `t` (C17 6.7.9p10: scalars 0, pointers NULL). -/
def cZeroOfTy (zt : List (Ident × Val)) : Ty → Option Val
  | .scalar s => some (.scalar (cZeroScalar s))
  | .ptr _    => some .null
  | .strct n  => CEnv.get? zt n
  | .arr t n  => (cZeroOfTy zt t).map (fun z => .arr (List.replicate n z))
  | .span     => none

/-- Build the zero-value table for all structs in declaration order. -/
def cZeroTable : List StructDef → List (Ident × Val)
  | [] => []
  | sd :: rest =>
    let tbl := cZeroTable rest
    match sd.fields.mapM (fun fv => (cZeroOfTy tbl fv.2).map (fun v => (fv.1, v))) with
    | some fs => (sd.name, .strct fs) :: tbl
    | none    => tbl

/-- Zero-value table built in forward declaration order (matching `CSubset.zeroTable`). -/
def cZeroTableFwd (ss : List StructDef) : List (Ident × Val) :=
  ss.foldl
    (fun acc sd =>
      match sd.fields.mapM (fun fv => (cZeroOfTy acc fv.2).map (fun v => (fv.1, v))) with
      | some fs => acc ++ [(sd.name, .strct fs)]
      | none    => acc)
    []

/-- Zero-initialize the mutable globals of `cp` (C17 6.7.9p10). -/
def cInitGlobals (cp : CProgram) : Option CEnv :=
  let zt := cZeroTableFwd cp.structs
  cp.globals.mapM (fun g => (cZeroOfTy zt g.ty).map (fun v => (g.name, v)))

/-- Zero-initialize the read-only globals of `cp`. -/
def cInitRo (cp : CProgram) : Option CEnv :=
  let zt := cZeroTableFwd cp.structs
  cp.ro.mapM (fun g => (cZeroOfTy zt g.ty).map (fun v => (g.name, v)))

/-- C17 scalar conversion to type `t` (C17 6.3.1.2, 6.3.1.3). -/
def cConvScalar (t : IntC.CTy) : Val → Option Val
  | .scalar c => (IntC.conv t c.v).map (fun x => .scalar ⟨t, x⟩)
  | _         => none

/-- C17 conversion to a declared value type `vt` (parameters, local initializers,
return values: C17 6.5.2.2p7, 6.7.9, 6.8.6.4p3). -/
def cConvertValTy : ValTy → Val → Option Val
  | .scalar s, v         => cConvScalar (IntC.cTy s) v
  | .ptr _,    .null     => some .null
  | .ptr _,    .ptr p    => some (.ptr p)
  | .cptr _,   .null     => some .null
  | .cptr _,   .ptr p    => some (.ptr p)
  | .span,     .span s   => some (.span s)
  | _,         _         => none

/-- C17 assignment conversion (C17 6.5.16.1p2): converts the rvalue `newV` to the
declared storage type already held in the target cell `oldV`. -/
def cConvertAssign : Val → Val → Option Val
  | .scalar c₀, .scalar c => (IntC.conv c₀.ty c.v).map (fun x => .scalar ⟨c₀.ty, x⟩)
  | .null,      .null     => some .null
  | .null,      .ptr p    => some (.ptr p)
  | .ptr _,     .null     => some .null
  | .ptr _,     .ptr p    => some (.ptr p)
  | .span _,    .span s   => some (.span s)
  | _,          _         => none

/-! ## ISO C17 expression evaluation on `Parse.PLVal` and `Parse.PExpr` -/

/-- Evaluate a C17 subscript index (`Nu` or a `uint32_t` local variable). -/
def cEvalIndex (σ : CStore) : Index → Option Nat
  | .lit n => if n < 2 ^ 32 then some n else none
  | .var x =>
    match σ.getLocal x with
    | some (.scalar c) =>
      if c.ty = .uint ∧ 0 ≤ c.v ∧ c.v < 2 ^ 32 then some c.v.toNat else none
    | _ => none

/-- Resolve a raw parsed C17 lvalue (`Parse.PLVal`).
* `PLVal.name x`: C17 lexical lookup — innermost local/param first, else global,
  else read-only global (C17 6.2.1).
* `PLVal.arrow p f`: `(*p).f` (C17 6.5.2.3p4).
* Out-of-range array subscript, null dereference, and use-after-free return
  `none` (C17 UB). -/
def cResolveLVal (σ : CStore) : PLVal → Option Loc
  | .name x =>
    match σ.getLocal x with
    | some _ => some (.lcl x)
    | none   =>
      match CEnv.get? σ.glb x with
      | some _ => some (.glb ⟨.glob x, []⟩)
      | none   =>
        match CEnv.get? σ.ro x with
        | some _ => some (.glb ⟨.ro x, []⟩)
        | none   => none
  | .deref p =>
    match σ.getLocal p with
    | some (.ptr path) =>
      match σ.rootVal path.root with
      | some _ => some (.glb path)
      | none   => none
    | _ => none
  | .arrow p f =>
    match σ.getLocal p with
    | some (.ptr path) =>
      match σ.rootVal path.root with
      | some _ =>
        let path' : Path := ⟨path.root, path.steps ++ [.fld f]⟩
        match σ.readPath path' with
        | some _ => some (.glb path')
        | none   => none
      | none => none
    | _ => none
  | .fld l f => do
    match ← cResolveLVal σ l with
    | .lcl _ => none
    | .glb path =>
      let path' : Path := ⟨path.root, path.steps ++ [.fld f]⟩
      match σ.readPath path' with
      | some _ => some (.glb path')
      | none   => none
  | .idx l i => do
    let n ← cEvalIndex σ i
    match ← cResolveLVal σ l with
    | .lcl _ => none
    | .glb path =>
      match σ.readPath path with
      | some (.arr vs) =>
        if n < vs.length then some (.glb ⟨path.root, path.steps ++ [.idx n]⟩)
        else none
      | _ => none

/-- Read from a resolved C17 location. -/
def cReadLoc (σ : CStore) : Loc → Option Val
  | .lcl x => σ.getLocal x
  | .glb p => σ.readPath p

/-- Write to a resolved C17 location with C17 assignment conversion (6.5.16.1p2).
Writing to a read-only root is UB (`none`). -/
def cWriteLoc (σ : CStore) : Loc → Val → Option CStore
  | .lcl x, v => do
    let oldV ← σ.getLocal x
    let v' ← cConvertAssign oldV v
    pure (σ.setLocal x v')
  | .glb p, v =>
    if p.root.isRo then none
    else do
      let oldV ← σ.readPath p
      let v' ← cConvertAssign oldV v
      σ.writePath p v'

/-- C17 scalar truthiness (6.5.13, 6.5.14, 6.5.15, 6.8.4.1): nonzero is true. -/
def cIsTrue : Val → Option Bool
  | .scalar c => some (c.v != 0)
  | _         => none

/-- C17 pointer equality / inequality (`==`, `!=`, C17 6.5.9p6), returning `int` `0`/`1`. -/
def cPtrEq (isEq : Bool) : Val → Val → Option Val
  | .ptr p, .ptr q => some (.scalar (IntC.cmp (if isEq then p == q else p != q)))
  | .null,  .null  => some (.scalar (IntC.cmp isEq))
  | .ptr _, .null  => some (.scalar (IntC.cmp (!isEq)))
  | .null,  .ptr _ => some (.scalar (IntC.cmp (!isEq)))
  | _,      _      => none

/-- Extract a `uint32_t` value for span offsets/lengths/indices. -/
def cAsU32 : Val → Option UInt32
  | .scalar c =>
    if c.ty = .uint ∧ 0 ≤ c.v ∧ c.v < 2 ^ 32 then some (UInt32.ofNat c.v.toNat) else none
  | _ => none

/-- C17 byte-array pointer load `*(s.p + i)` (6.5.6p8 + 6.5.3.2p4) in `CStore`. -/
def cSpanLoad (σ : CStore) (N : Nat) (q : SpanC.CPtr) : Option Val :=
  if q.k < N then
    match σ.rootVal q.arr.root with
    | none   => none
    | some _ =>
      match σ.readPath q.arr with
      | some (.arr vs) =>
        match vs[q.k]? with
        | some (.scalar c) =>
          if c.ty = .uchar ∧ 0 ≤ c.v ∧ c.v < 256 then some (.scalar c) else none
        | _ => none
      | _ => none
  else none

/-- C17 `amcc_span_of(l, off, len)`: array decays to pointer to element 0 (6.3.2.1p3),
pointer arithmetic `a + off` checked by `SpanC.cSpanOf` (6.5.6p8). -/
def cEvalSpanOf (σ : CStore) (loc : Loc) (vo vn : Val) : Option Val := do
  let o ← cAsU32 vo
  let n ← cAsU32 vn
  match loc with
  | .glb p =>
    match σ.readPath p with
    | some (.arr vs) =>
      if o.toNat + n.toNat ≤ vs.length then
        (SpanC.cSpanOf vs.length p o n).map .span
      else none
    | _ => none
  | .lcl _ => none

/-- C17 `amcc_span_sub(s, off, len)`: checks live underlying array and C17
pointer arithmetic `s.p + off` via `SpanC.cSpanSub` (6.5.6p8). -/
def cEvalSpanSub (σ : CStore) (vs vo vn : Val) : Option Val := do
  let o ← cAsU32 vo
  let n ← cAsU32 vn
  match vs with
  | .span s =>
    match σ.readPath s.p.arr with
    | some (.arr elems) =>
      if o.toNat + n.toNat ≤ s.n.toNat then
        (SpanC.cSpanSub elems.length s o n).map .span
      else none
    | _ => none
  | _ => none

/-- C17 `(s).p[i]` (`*(s.p + i)`, 6.5.2.1p2 + 6.5.6p8 + 6.5.3.2p4). -/
def cEvalSpanAt (σ : CStore) (vs vi : Val) : Option Val := do
  let i ← cAsU32 vi
  match vs with
  | .span s =>
    if i.toNat < s.n.toNat then
      match σ.readPath s.p.arr with
      | some (.arr elems) =>
        (s.p.add elems.length i.toNat).bind (cSpanLoad σ elems.length)
      | _ => none
    else none
  | _ => none

/-- C17 `(s).n`. -/
def cEvalSpanLen : Val → Option Val
  | .span s => some (.scalar ⟨.uint, (SpanC.cSpanLen s).toNat⟩)
  | _       => none

/-! ### C17 evaluation of the `static inline` `cs_*` signed-word helpers

These execute the exact unsigned `uint64_t` C17 expressions printed in
`Print.usedHelpers` (`cs_is_neg`, `cs_slt`, `cs_sle`, `cs_add_ovf`,
`cs_sub_ovf`, `cs_mul_ovf`), using only `IntC.cBin` and `IntC.cCast`. -/

def cSignBit64 : IntC.CVal := ⟨.ull, (0x8000000000000000 : UInt64).toNat⟩
def cMaxInt64  : IntC.CVal := ⟨.ull, (0x7FFFFFFFFFFFFFFF : UInt64).toNat⟩
def cZero64    : IntC.CVal := ⟨.ull, 0⟩

/-- C17 execution of `static inline bool cs_is_neg(uint64_t a)`. -/
def cEvalCsIsNeg (ca : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull then none
  let r ← IntC.cBin .le cSignBit64 ca
  IntC.cCast .bool r

/-- C17 execution of `static inline bool cs_slt(uint64_t a, uint64_t b)`. -/
def cEvalCsSlt (ca cb : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull ∨ cb.ty ≠ .ull then none
  let a' ← IntC.cBin .add ca cSignBit64
  let b' ← IntC.cBin .add cb cSignBit64
  let r ← IntC.cBin .lt a' b'
  IntC.cCast .bool r

/-- C17 execution of `static inline bool cs_sle(uint64_t a, uint64_t b)`. -/
def cEvalCsSle (ca cb : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull ∨ cb.ty ≠ .ull then none
  let a' ← IntC.cBin .add ca cSignBit64
  let b' ← IntC.cBin .add cb cSignBit64
  let r ← IntC.cBin .le a' b'
  IntC.cCast .bool r

/-- C17 execution of `static inline bool cs_add_ovf(uint64_t a, uint64_t b)`. -/
def cEvalCsAddOvf (ca cb : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull ∨ cb.ty ≠ .ull then none
  let r ← IntC.cBin .add ca cb
  let aPos ← IntC.cBin .lt ca cSignBit64
  let bPos ← IntC.cBin .lt cb cSignBit64
  let rNeg ← IntC.cBin .le cSignBit64 r
  let posOvf := (aPos.v != 0) && (bPos.v != 0) && (rNeg.v != 0)
  let aNeg ← IntC.cBin .le cSignBit64 ca
  let bNeg ← IntC.cBin .le cSignBit64 cb
  let rPos ← IntC.cBin .lt r cSignBit64
  let negOvf := (aNeg.v != 0) && (bNeg.v != 0) && (rPos.v != 0)
  IntC.cCast .bool (IntC.cmp (posOvf || negOvf))

/-- C17 execution of `static inline bool cs_sub_ovf(uint64_t a, uint64_t b)`. -/
def cEvalCsSubOvf (ca cb : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull ∨ cb.ty ≠ .ull then none
  let r ← IntC.cBin .sub ca cb
  let aPos ← IntC.cBin .lt ca cSignBit64
  let bNeg ← IntC.cBin .le cSignBit64 cb
  let rNeg ← IntC.cBin .le cSignBit64 r
  let posOvf := (aPos.v != 0) && (bNeg.v != 0) && (rNeg.v != 0)
  let aNeg ← IntC.cBin .le cSignBit64 ca
  let bPos ← IntC.cBin .lt cb cSignBit64
  let rPos ← IntC.cBin .lt r cSignBit64
  let negOvf := (aNeg.v != 0) && (bPos.v != 0) && (rPos.v != 0)
  IntC.cCast .bool (IntC.cmp (posOvf || negOvf))

/-- C17 execution of `static inline bool cs_mul_ovf(uint64_t a, uint64_t b)`. -/
def cEvalCsMulOvf (ca cb : IntC.CVal) : Option IntC.CVal := do
  if ca.ty ≠ .ull ∨ cb.ty ≠ .ull then none
  let na ← IntC.cBin .le cSignBit64 ca
  let nb ← IntC.cBin .le cSignBit64 cb
  let ua ← if na.v != 0 then IntC.cBin .sub cZero64 ca else some ca
  let ub ← if nb.v != 0 then IntC.cBin .sub cZero64 cb else some cb
  let diffSign ← IntC.cBin .ne na nb
  let diffU64 ← IntC.cCast .u64 diffSign
  let lim ← IntC.cBin .add cMaxInt64 diffU64
  let nz ← IntC.cBin .ne ub cZero64
  if nz.v == 0 then IntC.cCast .bool (IntC.cmp false)
  else do
    let q ← IntC.cBin .div lim ub
    let ovf ← IntC.cBin .lt q ua
    IntC.cCast .bool ovf

/-- C17 binary operator evaluation (infix operators via `IntC.cBin`, pointer
`==`/`!=` via `cPtrEq`, and `cs_*` helpers via their C17 bodies). -/
def cEvalBinOp (o : BinOp) (va vb : Val) : Option Val :=
  match o with
  | .slt => match va, vb with | .scalar ca, .scalar cb => (cEvalCsSlt ca cb).map .scalar | _, _ => none
  | .sle => match va, vb with | .scalar ca, .scalar cb => (cEvalCsSle ca cb).map .scalar | _, _ => none
  | .addOvf => match va, vb with | .scalar ca, .scalar cb => (cEvalCsAddOvf ca cb).map .scalar | _, _ => none
  | .subOvf => match va, vb with | .scalar ca, .scalar cb => (cEvalCsSubOvf ca cb).map .scalar | _, _ => none
  | .mulOvf => match va, vb with | .scalar ca, .scalar cb => (cEvalCsMulOvf ca cb).map .scalar | _, _ => none
  | .eq => match va, vb with
    | .scalar ca, .scalar cb => (IntC.cBin .eq ca cb).map .scalar
    | _, _ => cPtrEq true va vb
  | .ne => match va, vb with
    | .scalar ca, .scalar cb => (IntC.cBin .ne ca cb).map .scalar
    | _, _ => cPtrEq false va vb
  | o => match va, vb with
    | .scalar ca, .scalar cb => (IntC.cBin o ca cb).map .scalar
    | _, _ => none

/-- **Evaluate a raw parsed C17 expression (`Parse.PExpr`)** under ISO C17 rules.
No `wrapU8` magic: raw `uint8_t` operations promote to `int` via `IntC.cBin`/`cUn`,
and only wrap modulo 256 when the printed C contains an explicit `.cast .u8`. -/
def cEvalExpr (σ : CStore) : PExpr → Option Val
  | .null => some .null
  | .numU k => if k < 2 ^ 32 then some (.scalar ⟨.uint, k⟩) else none
  | .numULL k => if k < 2 ^ 64 then some (.scalar ⟨.ull, k⟩) else none
  | .bool b => some (.scalar ⟨.int, if b then 1 else 0⟩)
  | .rd l => (cResolveLVal σ l).bind (cReadLoc σ)
  | .addr l =>
    match cResolveLVal σ l with
    | some (.glb p) => some (.ptr p)
    | _             => none
  | .un .isNeg e => do
    match ← cEvalExpr σ e with
    | .scalar ca => (cEvalCsIsNeg ca).map .scalar
    | _ => none
  | .un o e => do
    match ← cEvalExpr σ e with
    | .scalar ca => (IntC.cUn o ca).map .scalar
    | _ => none
  | .bin .land e₁ e₂ => do
    let b₁ ← cIsTrue (← cEvalExpr σ e₁)
    if !b₁ then some (.scalar (IntC.cmp false))
    else do
      let b₂ ← cIsTrue (← cEvalExpr σ e₂)
      some (.scalar (IntC.cmp b₂))
  | .bin .lor e₁ e₂ => do
    let b₁ ← cIsTrue (← cEvalExpr σ e₁)
    if b₁ then some (.scalar (IntC.cmp true))
    else do
      let b₂ ← cIsTrue (← cEvalExpr σ e₂)
      some (.scalar (IntC.cmp b₂))
  | .bin o e₁ e₂ => do
    let v₁ ← cEvalExpr σ e₁
    let v₂ ← cEvalExpr σ e₂
    cEvalBinOp o v₁ v₂
  | .cast t e => do
    match ← cEvalExpr σ e with
    | .scalar ca => (IntC.cCast t ca).map .scalar
    | _ => none
  | .cond c a b => do
    let bc ← cIsTrue (← cEvalExpr σ c)
    if bc then cEvalExpr σ a else cEvalExpr σ b
  | .spanOf l o n => do
    let loc ← cResolveLVal σ l
    let vo ← cEvalExpr σ o
    let vn ← cEvalExpr σ n
    cEvalSpanOf σ loc vo vn
  | .spanLen e => (cEvalExpr σ e).bind cEvalSpanLen
  | .spanAt e i => do
    let vs ← cEvalExpr σ e
    let vi ← cEvalExpr σ i
    cEvalSpanAt σ vs vi
  | .spanSub e o n => do
    let vs ← cEvalExpr σ e
    let vo ← cEvalExpr σ o
    let vn ← cEvalExpr σ n
    cEvalSpanSub σ vs vo vn

/-! ## ISO C17 statement & call big-step operational semantics (`CEvalStmt`, `CCallFun`) -/

/-- Outcome of a defined C17 statement execution (no UB). -/
inductive CResult where
  | normal : CStore → CResult
  | ret    : CStore → Option Val → CResult
  | trap   : Nat → CResult
  deriving Inhabited

/-- Outcome of a defined C17 function call (no UB). -/
inductive CCallRes where
  | ok   : CMem → Option Val → CCallRes
  | trap : Nat → CCallRes
  deriving Inhabited

/-- Lookup a function definition in `CProgram`. -/
def cLookupFun (cp : CProgram) (f : Ident) : Option CFunDef :=
  cp.funs.find? (fun fd => fd.sig.name == f)

/-- Lookup a host declaration in `CProgram`. -/
def cLookupHost (cp : CProgram) (f : Ident) : Option HostDecl :=
  cp.hosts.find? (fun hd => hd.name == f)

/-- Bind function arguments to parameters with C17 parameter conversion (6.5.2.2p7). -/
def cBindParams : List (Ident × ValTy) → List Val → Option CEnv
  | [], [] => some []
  | (x, vt) :: ps, v :: vs => do
    let v' ← cConvertValTy vt v
    let rest ← cBindParams ps vs
    pure ((x, v') :: rest)
  | _, _ => none

/-- Build a callee's C17 frame: bind parameters, then evaluate each local's
initializer left-to-right with C17 initialization conversion (6.7.9). -/
def cBuildFrame (m : CMem) (fd : CFunDef) (vs : List Val) : Option CEnv := do
  let params ← cBindParams fd.sig.params vs
  fd.locals.foldlM
    (fun acc (x, vt, initE) => do
      let v ← cEvalExpr (m.toStore acc) initE
      let v' ← cConvertValTy vt v
      pure (acc ++ [(x, v')]))
    params

/-- Lookup a local's declared `ValTy` in a function's parameter/local table
(used by `amcc_alloc_n` to know the declared array upper bound `k` of `x : E(*)[k]`,
and by `return e;` for C17 return-type conversion 6.8.6.4p3). -/
def CFunDef.localTy (fd : CFunDef) (x : Ident) : Option ValTy :=
  let sc := fd.sig.params ++ fd.locals.map (fun (n, vt, _) => (n, vt))
  (sc.find? (·.1 == x)).map (·.2)

/-- C17 allocation request for `x = amcc_alloc(sizeof(T));` or
`x = amcc_alloc_n(i, sizeof(E));`, matching `CSubset.allocReq`. -/
def cAllocReq (cp : CProgram) (fd : CFunDef) (σ : CStore) (x : Ident) (t : Ty) :
    Option Index → Option (AllocReq × Val)
  | none =>
    match fd.localTy x with
    | some (.ptr t') =>
      if t' = t then
        (cZeroOfTy (cZeroTableFwd cp.structs) t).map (fun z => (⟨t, none⟩, z))
      else none
    | _ => none
  | some i => do
    let k ← cEvalIndex σ i
    match fd.localTy x with
    | some (.ptr (.arr e bound)) =>
      if e = t ∧ k ≤ bound then
        (cZeroOfTy (cZeroTableFwd cp.structs) e).map (fun z => (⟨e, some k⟩, .arr (List.replicate k z)))
      else none
    | _ => none

/-- Evaluate a C17 `Index` as a `uint32_t` `IntC.CVal` for `x < b` loop tests. -/
def cIndexVal (σ : CStore) : Index → Option IntC.CVal
  | .lit n => if n < 2 ^ 32 then some ⟨.uint, n⟩ else none
  | .var x =>
    match σ.getLocal x with
    | some (.scalar c) => if c.ty = .uint then some c else none
    | _ => none

/-- Read loop variable `x` as a `CVal` and compute `++x` via `IntC.cBin .add`. -/
def cIncrU32 (σ : CStore) (x : Ident) : Option CStore := do
  match σ.getLocal x with
  | some (.scalar c) =>
    let c' ← IntC.cBin .add c ⟨.uint, 1⟩
    cWriteLoc σ (.lcl x) (.scalar c')
  | _ => none

/-- Test `x < b` in C17 (`IntC.cBin .lt` on the current values of `x` and `b`). -/
def cLoopCond (σ : CStore) (x : Ident) (b : Index) : Option Bool := do
  match σ.getLocal x with
  | some (.scalar cx) =>
    let cb ← cIndexVal σ b
    let cmpV ← IntC.cBin .lt cx cb
    pure (cmpV.v != 0)
  | _ => none

mutual
/-- **ISO C17 big-step operational semantics** on a raw parsed `CProgram` (`PStmt`).
`CEvalStmt cp fd σ s r` means executing C statement `s` inside function `fd` of
`cp` starting in C state `σ` has **defined C17 behaviour** (no UB) and finishes
with result `r`.

Notice that `forN` and `forW` re-evaluate the bound `b` on **every** iteration
and increment `x` using `IntC.cBin .add` — exact ISO C17 6.8.5.3 semantics! -/
inductive CEvalStmt (cp : CProgram) : CFunDef → CStore → PStmt → CResult → Prop where
  | skip {fd σ} :
      CEvalStmt cp fd σ .skip (.normal σ)
  | assign {fd σ l e loc v σ'} :
      cResolveLVal σ l = some loc →
      cEvalExpr σ e = some v →
      cWriteLoc σ loc v = some σ' →
      CEvalStmt cp fd σ (.assign l e) (.normal σ')
  | seq_normal {fd σ s₁ s₂ σ₁ r} :
      CEvalStmt cp fd σ s₁ (.normal σ₁) →
      CEvalStmt cp fd σ₁ s₂ r →
      CEvalStmt cp fd σ (.seq s₁ s₂) r
  | seq_ret {fd σ s₁ s₂ σ₁ v} :
      CEvalStmt cp fd σ s₁ (.ret σ₁ v) →
      CEvalStmt cp fd σ (.seq s₁ s₂) (.ret σ₁ v)
  | seq_trap {fd σ s₁ s₂ k} :
      CEvalStmt cp fd σ s₁ (.trap k) →
      CEvalStmt cp fd σ (.seq s₁ s₂) (.trap k)
  | cond_true {fd σ c a b cv r} :
      cEvalExpr σ c = some cv →
      cIsTrue cv = some true →
      CEvalStmt cp fd σ a r →
      CEvalStmt cp fd σ (.cond c a b) r
  | cond_false {fd σ c a b cv r} :
      cEvalExpr σ c = some cv →
      cIsTrue cv = some false →
      CEvalStmt cp fd σ b r →
      CEvalStmt cp fd σ (.cond c a b) r
  | forN {fd σ x b body σ₀ r} :
      cWriteLoc σ (.lcl x) (.scalar ⟨.uint, 0⟩) = some σ₀ →
      CForNLoop cp fd x b body σ₀ r →
      CEvalStmt cp fd σ (.forN x b body) r
  | forW {fd σ x b g body σ₀ r} :
      cWriteLoc σ (.lcl x) (.scalar ⟨.uint, 0⟩) = some σ₀ →
      CForWLoop cp fd x b g body σ₀ r →
      CEvalStmt cp fd σ (.forW x b g body) r
  | ret_none {fd σ} :
      fd.sig.ret = none →
      CEvalStmt cp fd σ (.ret none) (.ret σ none)
  | ret_some {fd σ e rt v v'} :
      fd.sig.ret = some rt →
      cEvalExpr σ e = some v →
      cConvertValTy rt v = some v' →
      CEvalStmt cp fd σ (.ret (some e)) (.ret σ (some v'))
  | trap {fd σ k} :
      k < 2 ^ 31 →
      CEvalStmt cp fd σ (.trap k) (.trap k)
  | alloc_grant {fd σ x t n req obj σ'} :
      cAllocReq cp fd σ x t n = some (req, obj) →
      σ.al.grant σ.ah req = true →
      cWriteLoc { (σ.allocBlock obj).1 with ah := .alloc req σ.next :: σ.ah } (.lcl x) (.ptr ⟨.blk σ.next, []⟩) = some σ' →
      CEvalStmt cp fd σ (.alloc x t n) (.normal σ')
  | alloc_refuse {fd σ x t n req obj σ'} :
      cAllocReq cp fd σ x t n = some (req, obj) →
      σ.al.grant σ.ah req = false →
      cWriteLoc { σ with ah := .refuse req :: σ.ah } (.lcl x) .null = some σ' →
      CEvalStmt cp fd σ (.alloc x t n) (.normal σ')
  | free {fd σ x ot b v} :
      (match ot, fd.localTy x with
       | none, some (.ptr (.arr _ _)) => True
       | some t, some (.ptr t') => t' = t
       | _, _ => False) →
      σ.getLocal x = some (.ptr ⟨.blk b, []⟩) →
      CHeap.get? σ.hp b = some v →
      CEvalStmt cp fd σ (.free x ot) (.normal { σ.freeBlock b with ah := .free b :: σ.ah })
  | call_host_none {fd σ f args hd vs r} :
      cLookupHost cp f = some hd →
      args.mapM (cEvalExpr σ) = some vs →
      σ.host.reply f vs σ.tr = .ret r →
      CEvalStmt cp fd σ (.call none f args) (.normal { σ with tr := σ.tr ++ [(f, vs)] })
  | call_host_some {fd σ x f args hd vs v σ'} :
      cLookupHost cp f = some hd →
      args.mapM (cEvalExpr σ) = some vs →
      σ.host.reply f vs σ.tr = .ret (some v) →
      cWriteLoc { σ with tr := σ.tr ++ [(f, vs)] } (.lcl x) v = some σ' →
      CEvalStmt cp fd σ (.call (some x) f args) (.normal σ')
  | call_host_trap {fd σ dst f args hd vs k} :
      cLookupHost cp f = some hd →
      args.mapM (cEvalExpr σ) = some vs →
      σ.host.reply f vs σ.tr = .trap k →
      CEvalStmt cp fd σ (.call dst f args) (.trap k)
  | call_fun_none {fd σ f args callee vs frame m' rv} :
      cLookupHost cp f = none →
      cLookupFun cp f = some callee →
      args.mapM (cEvalExpr σ) = some vs →
      cBuildFrame σ.toMem callee vs = some frame →
      CCallBody cp callee (σ.toMem.toStore frame) (.ok m' rv) →
      CEvalStmt cp fd σ (.call none f args) (.normal (m'.toStore σ.loc))
  | call_fun_some {fd σ x f args callee vs frame m' v σ'} :
      cLookupHost cp f = none →
      cLookupFun cp f = some callee →
      args.mapM (cEvalExpr σ) = some vs →
      cBuildFrame σ.toMem callee vs = some frame →
      CCallBody cp callee (σ.toMem.toStore frame) (.ok m' (some v)) →
      cWriteLoc (m'.toStore σ.loc) (.lcl x) v = some σ' →
      CEvalStmt cp fd σ (.call (some x) f args) (.normal σ')
  | call_fun_trap {fd σ dst f args callee vs frame k} :
      cLookupHost cp f = none →
      cLookupFun cp f = some callee →
      args.mapM (cEvalExpr σ) = some vs →
      cBuildFrame σ.toMem callee vs = some frame →
      CCallBody cp callee (σ.toMem.toStore frame) (.trap k) →
      CEvalStmt cp fd σ (.call dst f args) (.trap k)

/-- C17 loop execution for `for (x = 0u; x < b; ++x) body` after initialization `x = 0u`. -/
inductive CForNLoop (cp : CProgram) : CFunDef → Ident → Index → PStmt → CStore → CResult → Prop where
  | done {fd x b body σ} :
      cLoopCond σ x b = some false →
      CForNLoop cp fd x b body σ (.normal σ)
  | step_normal {fd x b body σ σ₁ σ₂ r} :
      cLoopCond σ x b = some true →
      CEvalStmt cp fd σ body (.normal σ₁) →
      cIncrU32 σ₁ x = some σ₂ →
      CForNLoop cp fd x b body σ₂ r →
      CForNLoop cp fd x b body σ r
  | step_ret {fd x b body σ σ₁ v} :
      cLoopCond σ x b = some true →
      CEvalStmt cp fd σ body (.ret σ₁ v) →
      CForNLoop cp fd x b body σ (.ret σ₁ v)
  | step_trap {fd x b body σ k} :
      cLoopCond σ x b = some true →
      CEvalStmt cp fd σ body (.trap k) →
      CForNLoop cp fd x b body σ (.trap k)

/-- C17 loop execution for `for (x = 0u; (x < b) && g; ++x) body` after `x = 0u`. -/
inductive CForWLoop (cp : CProgram) : CFunDef → Ident → Index → PExpr → PStmt → CStore → CResult → Prop where
  | done_bound {fd x b g body σ} :
      cLoopCond σ x b = some false →
      CForWLoop cp fd x b g body σ (.normal σ)
  | done_guard {fd x b g body σ gv} :
      cLoopCond σ x b = some true →
      cEvalExpr σ g = some gv →
      cIsTrue gv = some false →
      CForWLoop cp fd x b g body σ (.normal σ)
  | step_normal {fd x b g body σ gv σ₁ σ₂ r} :
      cLoopCond σ x b = some true →
      cEvalExpr σ g = some gv →
      cIsTrue gv = some true →
      CEvalStmt cp fd σ body (.normal σ₁) →
      cIncrU32 σ₁ x = some σ₂ →
      CForWLoop cp fd x b g body σ₂ r →
      CForWLoop cp fd x b g body σ r
  | step_ret {fd x b g body σ gv σ₁ v} :
      cLoopCond σ x b = some true →
      cEvalExpr σ g = some gv →
      cIsTrue gv = some true →
      CEvalStmt cp fd σ body (.ret σ₁ v) →
      CForWLoop cp fd x b g body σ (.ret σ₁ v)
  | step_trap {fd x b g body σ gv k} :
      cLoopCond σ x b = some true →
      cEvalExpr σ g = some gv →
      cIsTrue gv = some true →
      CEvalStmt cp fd σ body (.trap k) →
      CForWLoop cp fd x b g body σ (.trap k)

/-- Executing a function body to its call-level outcome. -/
inductive CCallBody (cp : CProgram) : CFunDef → CStore → CCallRes → Prop where
  | normal {fd σ σ'} :
      fd.sig.ret = none →
      CEvalStmt cp fd σ fd.body (.normal σ') →
      CCallBody cp fd σ (.ok σ'.toMem none)
  | ret {fd σ σ' v} :
      CEvalStmt cp fd σ fd.body (.ret σ' v) →
      CCallBody cp fd σ (.ok σ'.toMem v)
  | trap {fd σ k} :
      CEvalStmt cp fd σ fd.body (.trap k) →
      CCallBody cp fd σ (.trap k)
end

/-- **Top-level C17 function call**: look up `f` in `cp`, build its C17 frame
(with parameter and local-initializer conversions), and run its body under
ISO C17 semantics. -/
inductive CCallFun (cp : CProgram) (m : CMem) (f : Ident) (args : List Val) : CCallRes → Prop where
  | mk {fd frame res} :
      cLookupFun cp f = some fd →
      cBuildFrame m fd args = some frame →
      CCallBody cp fd (m.toStore frame) res →
      CCallFun cp m f args res

/-- **Top-level C17 program run**: zero-initialize globals and call `f(args)`. -/
inductive CRunProgram (cp : CProgram) (f : Ident) (args : List Val) : CCallRes → Prop where
  | mk {glb ro res} :
      cInitGlobals cp = some glb →
      cInitRo cp = some ro →
      CCallFun cp { glb := glb, hp := [], next := 0, ro := ro } f args res →
      CRunProgram cp f args res

/-- **Multi-call C17 session**: thread a sequence of calls through memory. -/
inductive CRunCalls (cp : CProgram) : CMem → List (Ident × List Val) → CMem → List (Option Val) → Prop where
  | nil {m} :
      CRunCalls cp m [] m []
  | cons {m f args m₁ r rest m₂ rs} :
      CCallFun cp m f args (.ok m₁ r) →
      CRunCalls cp m₁ rest m₂ rs →
      CRunCalls cp m ((f, args) :: rest) m₂ (r :: rs)

/-! ## Determinism of ISO C17 semantics

Combined with forward simulation (`CSubset` → `CSem`), determinism yields full
backward simulation: every defined C17 execution must agree with `CSubset`. -/

private theorem cEval_det_aux {cp : CProgram} :
    (∀ {fd σ s r₁}, CEvalStmt cp fd σ s r₁ → ∀ r₂, CEvalStmt cp fd σ s r₂ → r₁ = r₂) ∧
    (∀ {fd σ r₁}, CCallBody cp fd σ r₁ → ∀ r₂, CCallBody cp fd σ r₂ → r₁ = r₂) := by
  let P1 : ∀ (fd : CFunDef) (σ : CStore) (s : PStmt) (r₁ : CResult), CEvalStmt cp fd σ s r₁ → Prop :=
    fun fd σ s r₁ _ => ∀ r₂, CEvalStmt cp fd σ s r₂ → r₁ = r₂
  let P2 : ∀ (fd : CFunDef) (x : Ident) (b : Index) (body : PStmt) (σ : CStore) (r₁ : CResult),
      CForNLoop cp fd x b body σ r₁ → Prop :=
    fun fd x b body σ r₁ _ => ∀ r₂, CForNLoop cp fd x b body σ r₂ → r₁ = r₂
  let P3 : ∀ (fd : CFunDef) (x : Ident) (b : Index) (g : PExpr) (body : PStmt) (σ : CStore) (r₁ : CResult),
      CForWLoop cp fd x b g body σ r₁ → Prop :=
    fun fd x b g body σ r₁ _ => ∀ r₂, CForWLoop cp fd x b g body σ r₂ → r₁ = r₂
  let P4 : ∀ (fd : CFunDef) (σ : CStore) (r₁ : CCallRes), CCallBody cp fd σ r₁ → Prop :=
    fun fd σ r₁ _ => ∀ r₂, CCallBody cp fd σ r₂ → r₁ = r₂
  have h1 : ∀ {fd σ s r₁} (h : CEvalStmt cp fd σ s r₁), P1 fd σ s r₁ h := fun h =>
    @CEvalStmt.rec cp P1 P2 P3 P4
      (fun _ h₂ => by cases h₂; rfl)
      (fun hl he hw _ h₂ => by
        cases h₂ with | assign hl' he' hw' =>
        rw [hl] at hl'; cases hl'; rw [he] at he'; cases he'; rw [hw] at hw'; cases hw'; rfl)
      (fun _ _ iha ihb _ h₂ => by
        cases h₂ with
        | seq_normal ha' hb' => cases iha _ ha'; exact ihb _ hb'
        | seq_ret ha' => cases iha _ ha'
        | seq_trap ha' => cases iha _ ha')
      (fun _ iha _ h₂ => by
        cases h₂ with
        | seq_normal ha' _ => cases iha _ ha'
        | seq_ret ha' => exact iha _ ha'
        | seq_trap ha' => cases iha _ ha')
      (fun _ iha _ h₂ => by
        cases h₂ with
        | seq_normal ha' _ => cases iha _ ha'
        | seq_ret ha' => cases iha _ ha'
        | seq_trap ha' => exact iha _ ha')
      (fun he ht _ iha _ h₂ => by
        cases h₂ with
        | cond_true _ _ ha' => exact iha _ ha'
        | cond_false he' hf' _ => rw [he] at he'; cases he'; rw [ht] at hf'; cases hf')
      (fun he hf _ ihb _ h₂ => by
        cases h₂ with
        | cond_true he' ht' _ => rw [he] at he'; cases he'; rw [hf] at ht'; cases ht'
        | cond_false _ _ hb' => exact ihb _ hb')
      (fun hw _ ihl _ h₂ => by
        cases h₂ with | forN hw' hl' => rw [hw] at hw'; cases hw'; exact ihl _ hl')
      (fun hw _ ihl _ h₂ => by
        cases h₂ with | forW hw' hl' => rw [hw] at hw'; cases hw'; exact ihl _ hl')
      (fun _ _ h₂ => by cases h₂; rfl)
      (fun hrt he hc _ h₂ => by
        cases h₂ with | ret_some hrt' he' hc' =>
        rw [hrt] at hrt'; cases hrt'; rw [he] at he'; cases he'; rw [hc] at hc'; cases hc'; rfl)
      (fun _ _ h₂ => by cases h₂; rfl)
      (fun hreq hgr hw _ h₂ => by
        cases h₂ with
        | alloc_grant hreq' _ hw' => rw [hreq] at hreq'; cases hreq'; rw [hw] at hw'; cases hw'; rfl
        | alloc_refuse hreq' hrf _ => rw [hreq] at hreq'; cases hreq'; rw [hgr] at hrf; cases hrf)
      (fun hreq hrf hw _ h₂ => by
        cases h₂ with
        | alloc_grant hreq' hgr _ => rw [hreq] at hreq'; cases hreq'; rw [hrf] at hgr; cases hgr
        | alloc_refuse hreq' _ hw' => rw [hreq] at hreq'; cases hreq'; rw [hw] at hw'; cases hw'; rfl)
      (fun _ hx _ _ h₂ => by
        cases h₂ with | free _ hx' _ => rw [hx] at hx'; cases hx'; rfl)
      (fun hh ha hr _ h₂ => by
        cases h₂ with
        | call_host_none _ ha' _ => rw [ha] at ha'; cases ha'; rfl
        | call_host_trap _ ha' hr' => rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'
        | call_fun_none hh' _ _ _ _ => rw [hh] at hh'; cases hh'
        | call_fun_trap hh' _ _ _ _ => rw [hh] at hh'; cases hh')
      (fun hh ha hr hw _ h₂ => by
        cases h₂ with
        | call_host_some _ ha' hr' hw' =>
          rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'; rw [hw] at hw'; cases hw'; rfl
        | call_host_trap _ ha' hr' => rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'
        | call_fun_some hh' _ _ _ _ _ => rw [hh] at hh'; cases hh'
        | call_fun_trap hh' _ _ _ _ => rw [hh] at hh'; cases hh')
      (fun hh ha hr _ h₂ => by
        cases h₂ with
        | call_host_none _ ha' hr' => rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'
        | call_host_some _ ha' hr' _ => rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'
        | call_host_trap _ ha' hr' => rw [ha] at ha'; cases ha'; rw [hr] at hr'; cases hr'; rfl
        | call_fun_none hh' _ _ _ _ => rw [hh] at hh'; cases hh'
        | call_fun_some hh' _ _ _ _ _ => rw [hh] at hh'; cases hh'
        | call_fun_trap hh' _ _ _ _ => rw [hh] at hh'; cases hh')
      (fun hh hf ha hfr _ ihb _ h₂ => by
        cases h₂ with
        | call_host_none hh' _ _ => rw [hh] at hh'; cases hh'
        | call_host_trap hh' _ _ => rw [hh] at hh'; cases hh'
        | call_fun_none _ hf' ha' hfr' hb' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb'; rfl
        | call_fun_trap _ hf' ha' hfr' hb' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb')
      (fun hh hf ha hfr _ hw ihb _ h₂ => by
        cases h₂ with
        | call_host_some hh' _ _ _ => rw [hh] at hh'; cases hh'
        | call_host_trap hh' _ _ => rw [hh] at hh'; cases hh'
        | call_fun_some _ hf' ha' hfr' hb' hw' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb'; rw [hw] at hw'; cases hw'; rfl
        | call_fun_trap _ hf' ha' hfr' hb' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb')
      (fun hh hf ha hfr _ ihb _ h₂ => by
        cases h₂ with
        | call_host_none hh' _ _ => rw [hh] at hh'; cases hh'
        | call_host_some hh' _ _ _ => rw [hh] at hh'; cases hh'
        | call_host_trap hh' _ _ => rw [hh] at hh'; cases hh'
        | call_fun_none _ hf' ha' hfr' hb' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb'
        | call_fun_some _ hf' ha' hfr' hb' _ =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb'
        | call_fun_trap _ hf' ha' hfr' hb' =>
          rw [hf] at hf'; cases hf'; rw [ha] at ha'; cases ha'; rw [hfr] at hfr'; cases hfr'
          cases ihb _ hb'; rfl)
      (fun hc _ h₂ => by
        cases h₂ with
        | done _ => rfl
        | step_normal hc' _ _ _ => rw [hc] at hc'; cases hc'
        | step_ret hc' _ => rw [hc] at hc'; cases hc'
        | step_trap hc' _ => rw [hc] at hc'; cases hc')
      (fun hc _ hi _ ihb ihr _ h₂ => by
        cases h₂ with
        | done hc' => rw [hc] at hc'; cases hc'
        | step_normal _ hb' hi' hr' => cases ihb _ hb'; rw [hi] at hi'; cases hi'; exact ihr _ hr'
        | step_ret _ hb' => cases ihb _ hb'
        | step_trap _ hb' => cases ihb _ hb')
      (fun hc _ ihb _ h₂ => by
        cases h₂ with
        | done hc' => rw [hc] at hc'; cases hc'
        | step_normal _ hb' _ _ => cases ihb _ hb'
        | step_ret _ hb' => exact ihb _ hb'
        | step_trap _ hb' => cases ihb _ hb')
      (fun hc _ ihb _ h₂ => by
        cases h₂ with
        | done hc' => rw [hc] at hc'; cases hc'
        | step_normal _ hb' _ _ => cases ihb _ hb'
        | step_ret _ hb' => cases ihb _ hb'
        | step_trap _ hb' => exact ihb _ hb')
      (fun hc _ h₂ => by
        cases h₂ with
        | done_bound _ => rfl
        | done_guard _ _ _ => rfl
        | step_normal hc' _ _ _ _ _ => rw [hc] at hc'; cases hc'
        | step_ret hc' _ _ _ => rw [hc] at hc'; cases hc'
        | step_trap hc' _ _ _ => rw [hc] at hc'; cases hc')
      (fun hc hg hf _ h₂ => by
        cases h₂ with
        | done_bound _ => rfl
        | done_guard _ _ _ => rfl
        | step_normal _ hg' ht' _ _ _ => rw [hg] at hg'; cases hg'; rw [hf] at ht'; cases ht'
        | step_ret _ hg' ht' _ => rw [hg] at hg'; cases hg'; rw [hf] at ht'; cases ht'
        | step_trap _ hg' ht' _ => rw [hg] at hg'; cases hg'; rw [hf] at ht'; cases ht')
      (fun hc hg ht _ hi _ ihb ihr _ h₂ => by
        cases h₂ with
        | done_bound hc' => rw [hc] at hc'; cases hc'
        | done_guard _ hg' hf' => rw [hg] at hg'; cases hg'; rw [ht] at hf'; cases hf'
        | step_normal _ _ _ hb' hi' hr' => cases ihb _ hb'; rw [hi] at hi'; cases hi'; exact ihr _ hr'
        | step_ret _ _ _ hb' => cases ihb _ hb'
        | step_trap _ _ _ hb' => cases ihb _ hb')
      (fun hc hg ht _ ihb _ h₂ => by
        cases h₂ with
        | done_bound hc' => rw [hc] at hc'; cases hc'
        | done_guard _ hg' hf' => rw [hg] at hg'; cases hg'; rw [ht] at hf'; cases hf'
        | step_normal _ _ _ hb' _ _ => cases ihb _ hb'
        | step_ret _ _ _ hb' => exact ihb _ hb'
        | step_trap _ _ _ hb' => cases ihb _ hb')
      (fun hc hg ht _ ihb _ h₂ => by
        cases h₂ with
        | done_bound hc' => rw [hc] at hc'; cases hc'
        | done_guard _ hg' hf' => rw [hg] at hg'; cases hg'; rw [ht] at hf'; cases hf'
        | step_normal _ _ _ hb' _ _ => cases ihb _ hb'
        | step_ret _ _ _ hb' => cases ihb _ hb'
        | step_trap _ _ _ hb' => exact ihb _ hb')
      (fun _ _ ihb _ h₂ => by
        cases h₂ with
        | normal _ hb' => cases ihb _ hb'; rfl
        | ret hb' => cases ihb _ hb'
        | trap hb' => cases ihb _ hb')
      (fun _ ihb _ h₂ => by
        cases h₂ with
        | normal _ hb' => cases ihb _ hb'
        | ret hb' => cases ihb _ hb'; rfl
        | trap hb' => cases ihb _ hb')
      (fun _ ihb _ h₂ => by
        cases h₂ with
        | normal _ hb' => cases ihb _ hb'
        | ret hb' => cases ihb _ hb'
        | trap hb' => cases ihb _ hb'; rfl)
      _ _ _ _ h
  have h4 : ∀ {fd σ r₁}, CCallBody cp fd σ r₁ → ∀ r₂, CCallBody cp fd σ r₂ → r₁ = r₂ := by
    intro fd σ r₁ hb r₂ hb'
    cases hb with
    | normal _ hs =>
      cases hb' with
      | normal _ hs' => cases h1 hs _ hs'; rfl
      | ret hs' => cases h1 hs _ hs'
      | trap hs' => cases h1 hs _ hs'
    | ret hs =>
      cases hb' with
      | normal _ hs' => cases h1 hs _ hs'
      | ret hs' => cases h1 hs _ hs'; rfl
      | trap hs' => cases h1 hs _ hs'
    | trap hs =>
      cases hb' with
      | normal _ hs' => cases h1 hs _ hs'
      | ret hs' => cases h1 hs _ hs'
      | trap hs' => cases h1 hs _ hs'; rfl
  exact ⟨h1, h4⟩

theorem cEvalStmt_det {cp : CProgram} {fd : CFunDef} {σ : CStore} {s : PStmt} {r₁ r₂ : CResult}
    (h₁ : CEvalStmt cp fd σ s r₁) (h₂ : CEvalStmt cp fd σ s r₂) : r₁ = r₂ :=
  cEval_det_aux.1 h₁ r₂ h₂

theorem cCallBody_det {cp : CProgram} {fd : CFunDef} {σ : CStore} {r₁ r₂ : CCallRes}
    (h₁ : CCallBody cp fd σ r₁) (h₂ : CCallBody cp fd σ r₂) : r₁ = r₂ :=
  cEval_det_aux.2 h₁ r₂ h₂

/-- **Determinism of top-level C17 function calls.** -/
theorem cCallFun_det {cp : CProgram} {m : CMem} {f : Ident} {args : List Val} {r₁ r₂ : CCallRes}
    (h₁ : CCallFun cp m f args r₁) (h₂ : CCallFun cp m f args r₂) : r₁ = r₂ := by
  cases h₁ with | mk hf hfr hb =>
  cases h₂ with | mk hf' hfr' hb' =>
  rw [hf] at hf'; cases hf'
  rw [hfr] at hfr'; cases hfr'
  exact cCallBody_det hb hb'

/-- **Determinism of whole-program C17 execution.** -/
theorem cRunProgram_det {cp : CProgram} {f : Ident} {args : List Val} {r₁ r₂ : CCallRes}
    (h₁ : CRunProgram cp f args r₁) (h₂ : CRunProgram cp f args r₂) : r₁ = r₂ := by
  cases h₁ with | mk hg hr hc =>
  cases h₂ with | mk hg' hr' hc' =>
  rw [hg] at hg'; cases hg'
  rw [hr] at hr'; cases hr'
  exact cCallFun_det hc hc'

/-- **Determinism of multi-call C17 sessions.** -/
theorem cRunCalls_det {cp : CProgram} {m : CMem} {calls : List (Ident × List Val)}
    {m₁ m₂ : CMem} {rs₁ rs₂ : List (Option Val)}
    (h₁ : CRunCalls cp m calls m₁ rs₁) (h₂ : CRunCalls cp m calls m₂ rs₂) :
    m₁ = m₂ ∧ rs₁ = rs₂ := by
  induction h₁ generalizing m₂ rs₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons hc _ ih =>
    cases h₂ with | cons hc' hrest' =>
    have e := cCallFun_det hc hc'
    cases e
    obtain ⟨hm, hrs⟩ := ih hrest'
    exact ⟨hm, congrArg (_ :: ·) hrs⟩

/-! ## Direct AST lowering from `CSubset.Program` to `CProgram` (exact AST printed by `Print`) -/

/-- Lower a `CSubset.LVal` to the raw C17 lvalue `Print.lval` prints. -/
def lowerLVal : LVal → PLVal
  | .var x            => .name x
  | .glob g           => .name g
  | .deref p          => .deref p
  | .fld (.deref p) f => .arrow p f
  | .fld l f          => .fld (lowerLVal l) f
  | .idx l i          => .idx (lowerLVal l) i

/-- Lower a `CSubset.Expr` to the raw C17 expression `Print.expr env` prints,
wrapping `u8` arithmetic/bitwise operators in `PExpr.cast .u8` identically to
`Print.wrapU8`. -/
def lowerExpr (env : Print.Env) : Expr → PExpr
  | .lit (.u8 v)   => .numU v.toNat
  | .lit (.u32 v)  => .numU v.toNat
  | .lit (.u64 v)  => .numULL v.toNat
  | .lit (.bool b) => .bool b
  | .rd l          => .rd (lowerLVal l)
  | .un o e        =>
    let pe := PExpr.un o (lowerExpr env e)
    if Print.wrapU8 env (.un o e) then .cast .u8 pe else pe
  | .bin o a b     =>
    let pe := PExpr.bin o (lowerExpr env a) (lowerExpr env b)
    if Print.wrapU8 env (.bin o a b) then .cast .u8 pe else pe
  | .cast t e      => .cast t (lowerExpr env e)
  | .addr l        => .addr (lowerLVal l)
  | .cond c a b    => .cond (lowerExpr env c) (lowerExpr env a) (lowerExpr env b)
  | .null _        => .null
  | .spanOf l o n  => .spanOf (lowerLVal l) (lowerExpr env o) (lowerExpr env n)
  | .spanLen e     => .spanLen (lowerExpr env e)
  | .spanAt e i    => .spanAt (lowerExpr env e) (lowerExpr env i)
  | .spanSub e o n => .spanSub (lowerExpr env e) (lowerExpr env o) (lowerExpr env n)

/-- Lower a `CSubset.Stmt` to the raw C17 statement `Print.stmt env` prints. -/
def lowerStmt (env : Print.Env) : Stmt → PStmt
  | .skip                      => .skip
  | .assign l e                => .assign (lowerLVal l) (lowerExpr env e)
  | .seq a b                   => .seq (lowerStmt env a) (lowerStmt env b)
  | .cond c a b                => .cond (lowerExpr env c) (lowerStmt env a) (lowerStmt env b)
  | .forN x b body             => .forN x b (lowerStmt env body)
  | .forW x b g body           => .forW x b (lowerExpr env g) (lowerStmt env body)
  | .call dst f args           => .call dst f (args.map (lowerExpr env))
  | .host dst f args           => .call dst f (args.map (lowerExpr env))
  | .ret none                  => .ret none
  | .ret (some e)              => .ret (some (lowerExpr env e))
  | .trap k                    => .trap k
  | .alloc x (.arr e _) (some i) => .alloc x e (some i)
  | .alloc x t _               => .alloc x t none
  | .free x (.arr _ _)         => .free x none
  | .free x t                  => .free x (some t)

/-- Lower a `CSubset.FunDef` to the raw C17 function `Print.funDef env` prints. -/
def lowerFun (env : Print.Env) (fd : FunDef) : CFunDef :=
  let env' := env.forFun fd
  { sig    := Parse.FunDef.sig fd
  , locals := fd.locals.map (fun ld => (ld.name, ld.ty, lowerExpr env' ld.init))
  , body   := lowerStmt env' fd.body }

/-- Lower a `CSubset.Program` to the exact C17 `CProgram` that `Print.splitFiles`
prints. -/
def lowerProgram (p : Program) : CProgram :=
  let env := Print.Env.ofProgram p
  { structs  := p.structs
  , globals  := p.globals
  , ro       := p.ro
  , consts   := p.consts
  , funs     := p.funs.map (lowerFun env)
  , hosts    := p.hosts
  , hasTrap  := p.funs.any (fun fd => Print.Stmt.hasTrap fd.body)
  , hasAlloc := p.funs.any (fun fd => Print.Stmt.hasAlloc fd.body)
  , hasSpan  := Print.usesSpan (Codegen.header p) }

end CSem
end Codegen
