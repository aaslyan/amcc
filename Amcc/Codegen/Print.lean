import Amcc.Codegen.Split

/-!
# AMCC — Phase 4: printing the C subset as C

`Print.program` renders a `Program` as one C translation unit. This module is
the **trusted** half of Phase 4: nothing is proved about it, and it is kept
simple enough to audit by eye. The untrusted half is the differential harness
(`scripts/smoke.sh`), which compiles the printed C and replays the same call
sequences the Lean semantics answers in `ArrayTableChecks` — the two must
agree, which checks the printer and the C compiler's reading of it against
`execStmt` on concrete runs.

Printing decisions, all made for auditability rather than prettiness:

- **Every compound expression is parenthesised.** No precedence table exists
  to be wrong; the output is unambiguous by construction.
- **Every integer literal is suffixed** (`u` / `ull`), so no literal ever has
  a surprising promoted type in a comparison.
- **Declarators are printed by structural recursion** (`declare`): arrays
  append `[n]` to the declarator, pointers wrap it in `(*…)`. This is exactly
  C's inside-out declarator grammar, and it is what makes nested
  array-of-struct and pointer types come out right without special cases.
- **Structs are emitted with a tag *and* a typedef**, and struct types are
  printed using the tag (`struct row *p`). The tag is what makes a field
  pointing at its own struct legal — inside the definition the typedef does
  not exist yet — and intrusive links need exactly that.
- Globals are `static` (zero-initialised, internal linkage); functions are
  extern so a test driver can call them. **In the split output this changes**:
  a global declared in a header cannot be `static`, so `header`/`impl` emit
  `extern T g;` and `T g;` respectively.
- `if (c) { s }` with an absent else prints without an `else` branch:
  `Stmt.when` desugars to `.cond c s .skip`, and printing the `.skip` arm
  would be noise.

## Three entry points

`program` renders one self-contained translation unit — the original mode,
still what `lake exe amcc <schema>` prints. `header` and `impl` render the two
halves `Codegen.split` produces, laid out the way `amc`'s `<ns>_gen.h` and
`<ns>_gen.cpp` are: banner, include guard, declarations in the header;
banner, the header's `#include` as the first line, definitions in the
implementation. Which declarations reach which mode is `Codegen.Split`'s
business and is proved there; these two only render what they are handed.
-/

namespace Codegen
namespace Print

open CSubset

def scalarTy : ScalarTy → String
  | .u8   => "uint8_t"
  | .u32  => "uint32_t"
  | .u64  => "uint64_t"
  | .bool => "bool"

/-- C declarator syntax, inside out: `declare t x` is the declaration of `x`
at type `t`, so arrays extend the declarator and pointers wrap it. -/
def declare : Ty → String → String
  | .scalar t, x => s!"{scalarTy t} {x}"
  -- The *tag*, not the typedef name: a struct with a pointer to itself
  -- refers to its own type before the typedef exists.
  | .strct n,  x => s!"struct {n} {x}"
  | .arr t k,  x => declare t s!"{x}[{k}]"
  -- Pointer *to an array* is the one case C's grammar needs parenthesised:
  -- without them `T *x[n]` would bind as an array of pointers.
  | .ptr (.arr t k), x => declare (.arr t k) s!"(*{x})"
  | .ptr t,    x => declare t s!"*{x}"
  | .span,     x => s!"amcc_span {x}"

def declareVal : ValTy → String → String
  | .cptr t, x => "const " ++ declare (.ptr t) x
  | vt,      x => declare vt.toTy x

/-- A type name, as `sizeof` takes it: the declarator with no name. -/
def tyName (t : Ty) : String := (declare t "").trimRight

def lit : Lit → String
  -- No `uint8_t` literal suffix exists in C: an integer constant is an `int`,
  -- and the assignment or initialisation converts. `u` keeps it unsigned so
  -- the conversion is the defined one and `-Wsign-conversion` stays quiet.
  | .u8 v   => s!"{v}u"
  | .u32 v  => s!"{v}u"
  | .u64 v  =>
    if v == 0x8000000000000000 then "0x8000000000000000ull"
    else if v == 0x7FFFFFFFFFFFFFFF then "0x7fffffffffffffffull"
    else s!"{v}ull"
  | .bool b => if b then "true" else "false"

def unOp : UnOp → String
  | .lnot  => "!"
  | .bnot  => "~"
  | .isNeg => "cs_is_neg"

def binOp : BinOp → String
  | .add => "+"  | .sub => "-"  | .mul => "*"
  | .band => "&" | .bor => "|"  | .bxor => "^"
  | .eq => "=="  | .ne => "!="  | .lt => "<"  | .le => "<="
  | .land => "&&" | .lor => "||"
  | .div => "/"  | .mod => "%"  | .shr => ">>" | .shl => "<<"
  | .slt => "cs_slt" | .sle => "cs_sle"
  | .addOvf => "cs_add_ovf" | .subOvf => "cs_sub_ovf" | .mulOvf => "cs_mul_ovf"

def index : Index → String
  | .lit n => s!"{n}u"
  | .var x => x

def lval : LVal → String
  | .var x   => x
  | .glob g  => g
  | .deref p => s!"(*{p})"
  -- `p->f`, not `(*p).f` — same meaning, and it is what a C reader expects.
  | .fld (.deref p) f => s!"{p}->{f}"
  | .fld l f => s!"{lval l}.{f}"
  | .idx l i => s!"{lval l}[{index i}]"

def isParenUn : UnOp → Bool
  | .lnot | .bnot => true
  | .isNeg        => false

def isParenBin : BinOp → Bool
  | .slt | .sle | .addOvf | .subOvf | .mulOvf => false
  | _                                         => true

/-! ## `uint8_t` results

C promotes a `uint8_t` operand to `int` before any arithmetic (C17
6.3.1.1p2, 6.3.1.8), so `a + b`, `a - b`, `a * b` and `~a` on two `uint8_t`
values do not wrap at 8 bits as the subset's `UInt8` operators do, and their
`int` result then feeds the enclosing operator: `(a + b) >> 1u` or
`a - b < c` mean something else in C. So every `u8`-typed arithmetic or
bitwise result is printed converted back, `((uint8_t)(a + b))` (6.3.1.3p2:
reduction modulo 256), which is exactly the subset's value. `/`, `%`, `&`,
`|`, `^` and `>>` on exact `uint8_t` values already stay below 256; they get
the same cast, so the rule has no exceptions. Comparisons need none: their
operands are then exact. `uint32_t` is not promoted, given a 32-bit `int`
(the target assumption, stated in `IntC`), and `uint64_t` never is.
`Codegen.IntC` reads the printed forms in a model of C's integer rules and
proves they agree with `evalBin`/`evalUn`; `Parse` reads the cast back and
refuses a `uint8_t` operation printed without it.

Deciding needs the operand's type, so the printer carries what names mean
(`Env`): the structs, the globals, and the function's parameters and locals. -/

/-- What the printer knows about names. `castU8 := false` prints the bare
operator, as the printer did before the cast; only the differential test
(`Gen.U8Fuzz`, the planted printer) sets it. -/
structure Env where
  structs : List StructDef := []
  globals : List GlobalDef := []
  vars    : List (Ident × ValTy) := []
  castU8  : Bool := true

def Env.ofProgram (p : Program) : Env :=
  { structs := p.structs, globals := Wf.allGlobals p.globals p.ro }

/-- The environment inside a function: its parameters and locals added. -/
def Env.forFun (env : Env) (fd : FunDef) : Env :=
  { env with vars := fd.params ++ fd.locals.map (fun ld => (ld.name, ld.ty)) }

def Env.var? (env : Env) (x : Ident) : Option Ty :=
  (env.vars.find? (·.1 == x)).map (·.2.toTy)

def Env.lval (env : Env) : LVal → Option Ty
  | .var x   => env.var? x
  | .glob g  => (env.globals.find? (·.name == g)).map (·.ty)
  | .deref p => match env.var? p with | some (.ptr t) => some t | _ => none
  | .fld l f => match env.lval l with
    | some (.strct n) =>
      ((env.structs.find? (·.name == n)).bind fun sd => sd.fields.find? (·.1 == f)).map (·.2)
    | _ => none
  | .idx l _ => match env.lval l with | some (.arr t _) => some t | _ => none

/-- The arithmetic and bitwise operators: the ones whose result has the
operands' type. -/
def arithOp : BinOp → Bool
  | .add | .sub | .mul | .div | .mod | .band | .bor | .bxor | .shr | .shl => true
  | _ => false

/-- An expression's scalar type, as `Wf.inferExpr` gives it on a well-typed
expression (the operands of an arithmetic operator agree; a constant takes
its type from the other one). -/
def exTy (env : Env) : Expr → Option ScalarTy
  | .lit (.u8 _)   => some .u8
  | .lit (.u32 _)  => some .u32
  | .lit (.u64 _)  => some .u64
  | .lit (.bool _) => some .bool
  | .rd l => match env.lval l with | some (.scalar t) => some t | _ => none
  | .un .bnot e => exTy env e
  | .un _ _ => some .bool
  | .bin o a b =>
    if arithOp o then
      match exTy env a with
      | some t => some t
      | none => exTy env b
    else some .bool
  | .cast t _ => some t
  | .cond _ a b =>
    match exTy env a with
    | some t => some t
    | none => exTy env b
  | .spanLen _ => some .u32
  | .spanAt _ _ => some .u8
  | _ => none

/-- Does the printer convert this expression's result back to `uint8_t`? -/
def wrapU8 (env : Env) : Expr → Bool
  | .un .bnot e  => env.castU8 && exTy env e == some .u8
  | .bin o a b   => env.castU8 && arithOp o && exTy env (.bin o a b) == some .u8
  | _            => false

def u8Cast (s : String) : String := s!"((uint8_t){s})"

def expr (env : Env) : Expr → String
  | .lit l            => lit l
  | .rd l             => lval l
  | .un .isNeg e      => s!"cs_is_neg({expr env e})"
  | .un o e           =>
    let s := s!"({unOp o}{expr env e})"
    if wrapU8 env (.un o e) then u8Cast s else s
  | .bin .slt a b     => s!"cs_slt({expr env a}, {expr env b})"
  | .bin .sle a b     => s!"cs_sle({expr env a}, {expr env b})"
  | .bin .addOvf a b  => s!"cs_add_ovf({expr env a}, {expr env b})"
  | .bin .subOvf a b  => s!"cs_sub_ovf({expr env a}, {expr env b})"
  | .bin .mulOvf a b  => s!"cs_mul_ovf({expr env a}, {expr env b})"
  | .bin o a b        =>
    let s := s!"({expr env a} {binOp o} {expr env b})"
    if wrapU8 env (.bin o a b) then u8Cast s else s
  | .cast t e         => s!"(({scalarTy t}){expr env e})"
  | .addr l           => s!"(&{lval l})"
  | .cond c a b       => s!"({expr env c} ? {expr env a} : {expr env b})"
  | .null _           => "NULL"
  -- Spans (card `csubset-bytespan`): the array decays to `const uint8_t *`;
  -- the span operand of `.n` and `.p[i]` is parenthesised, like any other.
  | .spanOf l o n     => s!"amcc_span_of({lval l}, {expr env o}, {expr env n})"
  | .spanLen e        => s!"({expr env e}).n"
  | .spanAt e i       => s!"({expr env e}).p[{expr env i}]"
  | .spanSub e o n    => s!"amcc_span_sub({expr env e}, {expr env o}, {expr env n})"

/-- A condition, its outer parentheses dropped (a `uint8_t` result keeps its
cast; `Wf` makes a condition `bool`, so that is never reached). -/
def condExpr (env : Env) : Expr → String
  | e@(.un o e') =>
    if isParenUn o && !wrapU8 env e then s!"{unOp o}{expr env e'}" else expr env e
  | e@(.bin o a b) =>
    if isParenBin o && !wrapU8 env e then s!"{expr env a} {binOp o} {expr env b}" else expr env e
  | e          => expr env e

def indent (n : Nat) : String := String.join (List.replicate n "  ")

def stmt (env : Env) (ind : Nat) : Stmt → String
  | .skip => s!"{indent ind};\n"
  | .assign l e => s!"{indent ind}{lval l} = {expr env e};\n"
  | .seq a b => stmt env ind a ++ stmt env ind b
  | .cond c a .skip =>
    s!"{indent ind}if ({condExpr env c}) \{\n" ++ stmt env (ind + 1) a
      ++ s!"{indent ind}}\n"
  | .cond c a b =>
    s!"{indent ind}if ({condExpr env c}) \{\n" ++ stmt env (ind + 1) a
      ++ s!"{indent ind}} else \{\n" ++ stmt env (ind + 1) b
      ++ s!"{indent ind}}\n"
  | .forN x b body =>
    s!"{indent ind}for ({x} = 0u; {x} < {index b}; ++{x}) \{\n"
      ++ stmt env (ind + 1) body ++ s!"{indent ind}}\n"
  | .forW x b g body =>
    s!"{indent ind}for ({x} = 0u; ({x} < {index b}) && {expr env g}; ++{x}) \{\n"
      ++ stmt env (ind + 1) body ++ s!"{indent ind}}\n"
  | .call none f args =>
    s!"{indent ind}{f}({String.intercalate ", " (args.map (expr env))});\n"
  | .call (some d) f args =>
    s!"{indent ind}{d} = {f}({String.intercalate ", " (args.map (expr env))});\n"
  | .ret none => s!"{indent ind}return;\n"
  | .ret (some e) => s!"{indent ind}return {expr env e};\n"
  | .trap k => s!"{indent ind}me_trap({k});\n"
  | .host none f args =>
    s!"{indent ind}{f}({String.intercalate ", " (args.map (expr env))});\n"
  | .host (some d) f args =>
    s!"{indent ind}{d} = {f}({String.intercalate ", " (args.map (expr env))});\n"
  -- Allocation goes through the runtime's `amcc_alloc.h`: a row by its size,
  -- an array by its count and element size (`Stmt.alloc`).
  | .alloc x (.arr e _) (some i) =>
    s!"{indent ind}{x} = amcc_alloc_n({index i}, sizeof({tyName e}));\n"
  | .alloc x t _ => s!"{indent ind}{x} = amcc_alloc(sizeof({tyName t}));\n"
  | .free x (.arr _ _) => s!"{indent ind}amcc_free_n({x});\n"
  | .free x t => s!"{indent ind}amcc_free({x}, sizeof({tyName t}));\n"

/-- `typedef struct <name> { … } <name>;` — the tag is what makes a
self-referential pointer field legal, and the typedef is kept so a
hand-written caller can use the bare name. -/
def structDef (sd : StructDef) : String :=
  s!"typedef struct {sd.name} \{\n"
    ++ String.join (sd.fields.map (fun fv => s!"  {declare fv.2 fv.1};\n"))
    ++ s!"} {sd.name};\n"

def globalDef (g : GlobalDef) : String :=
  s!"static {declare g.ty g.name};\n"

/-- The same global with external linkage — what the implementation half
defines, because a `static` cannot be declared in a header. -/
def globalExtDef (g : GlobalDef) : String :=
  s!"{declare g.ty g.name};\n"

/-- And its header declaration. -/
def globalExtern (g : GlobalDef) : String :=
  s!"extern {declare g.ty g.name};\n"

/-- Read-only global declarations (`Program.ro`), printed without `const` so the
kernel can fill them at start without C undefined behaviour, and prefixed with
`// ro` so the parse-back (`Codegen.Parse`) distinguishes them from
`Program.globals` and places them back in `ro`. -/
def roGlobalDef (g : GlobalDef) : String :=
  s!"// ro\nstatic {declare g.ty g.name};\n"

def roGlobalExtDef (g : GlobalDef) : String :=
  s!"// ro\n{declare g.ty g.name};\n"

def roGlobalExtern (g : GlobalDef) : String :=
  s!"// ro\nextern {declare g.ty g.name};\n"

/-- The signature, shared by the prototype and the definition. -/
def funSig (fd : FunDef) : String :=
  let params :=
    match fd.params with
    | [] => "void"
    | ps => String.intercalate ", "
        (ps.map (fun (p : Ident × ValTy) => declareVal p.2 p.1))
  match fd.ret with
  | none    => s!"void {fd.name}({params})"
  | some vt => declareVal vt s!"{fd.name}({params})"

/-- Whether identifier `x` occurs in `t` as a whole word (`atStart`: no
identifier character just before). -/
def occursIdAt (x : List Char) (atStart : Bool) : List Char → Bool
  | [] => false
  | t@(c :: cs) =>
    let isIdC (c : Char) : Bool := c.isAlphanum || c == '_'
    (atStart && t.take x.length == x && !(((t.drop x.length).head?.map isIdC).getD false))
      || occursIdAt x (!isIdC c) cs

def occursId (x t : List Char) : Bool := occursIdAt x true t

/-- A definition. `env` gives the program's structs and globals; the
function's own names are added here. -/
def funDef (env : Env) (fd : FunDef) : String :=
  let env := env.forFun fd
  let body := stmt env 1 fd.body
  -- a local the body never names (an emitter's frame local some instances
  -- don't use) is marked unused, so `-Wall -Werror` accepts it; the parser
  -- reads the mark and drops it
  let unused (x : Ident) : Bool := !(occursId x.toList body.toList)
  funSig fd ++ s!" \{\n"
    ++ String.join (fd.locals.map
        (fun ld => s!"  {declareVal ld.ty ld.name}{if unused ld.name then " __attribute__((unused))" else ""} = {expr env ld.init};\n"))
    ++ body
    ++ s!"}\n"

/-- A prototype: the signature and nothing else. `amc` prefixes each with a
`// func:<...>` marker naming the field the function came from; AMCC's AST
carries only the C name, so the marker carries that. -/
def funProto (fd : FunDef) : String :=
  s!"// func:{fd.name}\n{funSig fd};\n"

/-- Does a statement contain `Stmt.trap`? -/
def Stmt.hasTrap : Stmt → Bool
  | .trap _ => true
  | .seq a b | .cond _ a b => Stmt.hasTrap a || Stmt.hasTrap b
  | .forN _ _ b | .forW _ _ _ b => Stmt.hasTrap b
  | _ => false

/-- Does a statement allocate or free? -/
def Stmt.hasAlloc : Stmt → Bool
  | .alloc _ _ _ | .free _ _ => true
  | .seq a b | .cond _ a b => Stmt.hasAlloc a || Stmt.hasAlloc b
  | .forN _ _ b | .forW _ _ _ b => Stmt.hasAlloc b
  | _ => false

/-- The runtime's allocator, `amcc_alloc.h` (`amcc_alloc`, `amcc_alloc_n`,
`amcc_free`, `amcc_free_n`), included only in a program that allocates, so
a program without allocation prints exactly as before. The client supplies
the header (`runtime/amcc_alloc.h` is a `calloc`-based one). -/
def allocInclude (p : Program) : String :=
  if p.funs.any (fun fd => Stmt.hasAlloc fd.body) then "#include \"amcc_alloc.h\"\n\n" else ""

/-- The runtime's trap, declared only in a program that uses `Stmt.trap`, so
a program without one prints exactly as before. The runtime defines it (for
the matcher, `engine/me_rt.h` declares the same prototype). -/
def trapProto (p : Program) : String :=
  if p.funs.any (fun fd => Stmt.hasTrap fd.body) then "_Noreturn void me_trap(int code);\n\n" else ""

def usesUn (u : UnOp) : Expr → Bool
  | .un o e     => o == u || usesUn u e
  | .bin _ a b  => usesUn u a || usesUn u b
  | .cast _ e   => usesUn u e
  | .cond c a b => usesUn u c || usesUn u a || usesUn u b
  | .spanOf _ a b | .spanSub _ a b => usesUn u a || usesUn u b
  | .spanLen e  => usesUn u e
  | .spanAt e i => usesUn u e || usesUn u i
  | _           => false

def usesBin (op : BinOp) : Expr → Bool
  | .un _ e     => usesBin op e
  | .bin o a b  => o == op || usesBin op a || usesBin op b
  | .cast _ e   => usesBin op e
  | .cond c a b => usesBin op c || usesBin op a || usesBin op b
  | .spanOf _ a b | .spanSub _ a b => usesBin op a || usesBin op b
  | .spanLen e  => usesBin op e
  | .spanAt e i => usesBin op e || usesBin op i
  | _           => false

def anyExprS (p : Expr → Bool) : Stmt → Bool
  | .assign _ e   => p e
  | .seq a b      => anyExprS p a || anyExprS p b
  | .cond c a b   => p c || anyExprS p a || anyExprS p b
  | .forN _ _ b   => anyExprS p b
  | .forW _ _ g b => p g || anyExprS p b
  | .call _ _ as  => as.any p
  | .ret (some e) => p e
  | .host _ _ as  => as.any p
  | _             => false

def anyExprF (p : Expr → Bool) (fd : FunDef) : Bool :=
  fd.locals.any (fun ld => p ld.init) || anyExprS p fd.body

/-- The `static inline` signed-word helpers (`cs_*`) that `fs` uses, in canonical order. -/
def usedHelpers (fs : List FunDef) : List FunDef :=
  (if fs.any (anyExprF (usesUn .isNeg)) then [csIsNegFun] else []) ++
  (if fs.any (anyExprF (usesBin .slt)) then [csSltFun] else []) ++
  (if fs.any (anyExprF (usesBin .sle)) then [csSleFun] else []) ++
  (if fs.any (anyExprF (usesBin .addOvf)) then [csAddOvfFun] else []) ++
  (if fs.any (anyExprF (usesBin .subOvf)) then [csSubOvfFun] else []) ++
  (if fs.any (anyExprF (usesBin .mulOvf)) then [csMulOvfFun] else [])

def csHelpersDef (fs : List FunDef) : String :=
  let hs := usedHelpers fs
  if hs.isEmpty then ""
  else String.join (hs.map fun fd => "static inline " ++ funDef {} fd) ++ "\n"

/-! ## Spans (card `csubset-bytespan`) -/

/-- Does a type mention `amcc_span`? -/
def Ty.hasSpan : Ty → Bool
  | .span     => true
  | .arr t _  => Ty.hasSpan t
  | .ptr t    => Ty.hasSpan t
  | _         => false

/-- Does an expression use a span form? -/
def exprUsesSpan : Expr → Bool
  | .spanOf _ _ _ | .spanLen _ | .spanAt _ _ | .spanSub _ _ _ => true
  | .null t     => Ty.hasSpan t
  | .un _ e     => exprUsesSpan e
  | .bin _ a b  => exprUsesSpan a || exprUsesSpan b
  | .cast _ e   => exprUsesSpan e
  | .cond c a b => exprUsesSpan c || exprUsesSpan a || exprUsesSpan b
  | _           => false

/-- Does a statement allocate a type that mentions a span? (`Wf` refuses
one; the printer still declares the type.) -/
def Stmt.spanTy : Stmt → Bool
  | .alloc _ t _ | .free _ t => Ty.hasSpan t
  | .seq a b | .cond _ a b => Stmt.spanTy a || Stmt.spanTy b
  | .forN _ _ b | .forW _ _ _ b => Stmt.spanTy b
  | _ => false

/-- Does a function mention spans, in a type or an expression? -/
def funUsesSpan (fd : FunDef) : Bool :=
  fd.params.any (fun pv => Ty.hasSpan pv.2.toTy)
    || (match fd.ret with | some vt => Ty.hasSpan vt.toTy | none => false)
    || fd.locals.any (fun ld => Ty.hasSpan ld.ty.toTy)
    || anyExprF exprUsesSpan fd
    || Stmt.spanTy fd.body

/-- Does a program mention spans anywhere it is printed? -/
def usesSpan (p : Program) : Bool :=
  p.funs.any funUsesSpan
    || p.structs.any (fun sd => sd.fields.any (fun fv => Ty.hasSpan fv.2))
    || (Wf.allGlobals p.globals p.ro).any (fun g => Ty.hasSpan g.ty)
    || p.hosts.any (fun hd =>
        hd.params.any (fun vt => Ty.hasSpan vt.toTy)
          || match hd.ret with | some vt => Ty.hasSpan vt.toTy | none => false)

/-- The span header: fixed text, the same in every program that uses spans
(the parser reads it back only verbatim). The two helpers are the only
pointer arithmetic in printed C. Under `-DAMCC_SPAN_CHECK` the two
constructors assert their bounds (`spanAt` is not checked). -/
def spanHeaderText : String :=
  "typedef struct { const uint8_t *p; uint32_t n; } amcc_span;\n"
    ++ "static inline __attribute__((unused)) amcc_span amcc_span_of(const uint8_t *a, uint32_t off, uint32_t len)\n"
    ++ "  { amcc_span s = { a + off, len }; return s; }\n"
    ++ "static inline __attribute__((unused)) amcc_span amcc_span_sub(amcc_span s, uint32_t off, uint32_t len)\n"
    ++ "  { amcc_span r = { s.p + off, len }; return r; }\n"
    ++ "#ifdef AMCC_SPAN_CHECK\n"
    ++ "#include <assert.h>\n"
    ++ "static inline __attribute__((unused)) amcc_span amcc_span_sub_chk(amcc_span s, uint32_t off, uint32_t len)\n"
    ++ "  { assert((uint64_t)off + len <= s.n); return amcc_span_sub(s, off, len); }\n"
    ++ "#define amcc_span_of(a, off, len) \\\n"
    ++ "  (assert((uint64_t)(off) + (len) <= sizeof(a)), amcc_span_of((a), (off), (len)))\n"
    ++ "#define amcc_span_sub amcc_span_sub_chk\n"
    ++ "#endif\n"

/-- The span header, emitted only in a program that uses spans, so every
other program prints exactly as before. -/
def spanHeader (p : Program) : String :=
  if usesSpan p then spanHeaderText ++ "\n" else ""

/-- A host function's prototype (local change): the runtime defines it. -/
def hostProto (hd : HostDecl) : String :=
  let params :=
    match hd.params with
    | [] => "void"
    | ps => String.intercalate ", " (ps.map (fun vt => declareVal vt ""))
  match hd.ret with
  | none    => s!"void {hd.name}({params});\n"
  | some vt => declareVal vt s!"{hd.name}({params})" ++ ";\n"

/-- The host prototypes, empty for a program without host functions, so such
a program prints as before (local change). -/
def hostProtos (p : Program) : String :=
  if p.hosts.isEmpty then "" else String.join (p.hosts.map hostProto) ++ "\n"

/-- card `t5a`: a named constant, `static const T name = v;`. -/
def constDef (c : ConstDef) : String :=
  let t : ScalarTy := match c.val with
    | .u8 _ => .u8 | .u32 _ => .u32 | .u64 _ => .u64 | .bool _ => .bool
  s!"static const {scalarTy t} {c.name} = {lit c.val};"

/-- One translation unit, in declaration order — which obligations 2 and 4
made a topological order, so no forward declarations are needed. -/
def program (p : Program) : String :=
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n"
    ++ allocInclude p
    ++ spanHeader p
    ++ trapProto p
    ++ String.join (p.structs.map (fun sd => structDef sd ++ "\n"))
    ++ hostProtos p
    ++ String.join (p.globals.map (fun g => globalDef g ++ "\n"))
    ++ String.join (p.ro.map (fun g => roGlobalDef g ++ "\n"))
    ++ String.intercalate "\n" (p.funs.map (funDef (Env.ofProgram p)))

/-! ## The two-file layout

`amc`'s banner is four comment lines — a blank one, the path, `Generated by
AMC`, a blank one — followed by the licence and `#pragma once`. AMCC's is the
same shape with the same include-guard mechanism; what the banner says is
different, because what AMCC generates comes with machine-checked statements
about it and that is the fact a reader of the file most needs. -/

/-- The banner `amc` puts at the top of every generated file, naming the file
itself. -/
def banner (file : String) : String :=
  "//\n"
    ++ s!"// {file}\n"
    ++ "// Generated by AMCC. Do not edit.\n"
    ++ "//\n"
    ++ "// What each function below is guaranteed to do is stated in Lean and\n"
    ++ "// machine-checked against this generator, for every accepted schema.\n"
    ++ "// See docs/GOALS.md.\n"
    ++ "//\n\n"

/-- `<name>_gen.h`: the include guard, the struct definitions, the database
global as an `extern`, and one prototype per generated function — `amc`'s
header order, minus the sections AMCC has no analogue for. -/
def header (name : String) (p : Program) : String :=
  banner s!"{name}_gen.h"
    ++ "#pragma once\n"
    ++ "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n"
    ++ allocInclude p
    ++ spanHeader p
    ++ trapProto p
    ++ String.join (p.structs.map (fun sd => structDef sd ++ "\n"))
    ++ String.join (p.consts.map (fun c => constDef c ++ "\n"))
    ++ String.join (p.globals.map (fun g => globalExtern g ++ "\n"))
    ++ String.join (p.ro.map (fun g => roGlobalExtern g ++ "\n"))
    ++ String.intercalate "\n" (p.funs.map funProto)

/-- `<name>_gen.c`: the header's `#include` first, then the database global's
definition, then the bodies. `amc` prefixes each definition with a
`// --- <...>` marker; the AST carries the C name, so that is what the marker
carries. `ss` are the whole program's structs (the implementation half has
none of its own), which the bodies' field types come from. -/
def impl (name : String) (ss : List StructDef) (p : Program) : String :=
  banner s!"{name}_gen.c"
    ++ s!"#include \"{name}_gen.h\"\n\n"
    ++ String.join (p.globals.map (fun g => globalExtDef g ++ "\n"))
    ++ String.join (p.ro.map (fun g => roGlobalExtDef g ++ "\n"))
    ++ String.intercalate "\n"
        (p.funs.map (fun fd => s!"// --- {fd.name}\n"
          ++ funDef { structs := ss, globals := Wf.allGlobals p.globals p.ro } fd))

/-- The two files, from one program: `(header text, implementation text)`.
The partition is `Codegen.split`'s and is proved there. -/
def splitFiles (name : String) (p : Program) : String × String :=
  (header name (Codegen.header p), impl name p.structs (Codegen.impl p))

end Print
end Codegen
