import Amcc.Codegen.Print

/-!
# Reading the printed C back (local addition)

`Print` renders a `Program` as C text and is trusted. This module is the way
back: a parser from the dialect `Print` emits to the C subset's syntax, so a
consumer can check, for the one program it ships, that the text means that
program — `parse (print P) = P`, per instance (translation validation),
instead of a theorem about the printer for every program. Added in the
vendored copy (`README-VENDORED.md`, item 6); nothing upstream depends on it.

What the parser reads is C, read as C reads it, restricted to the dialect:

- **Lexing.** Whitespace and comments (`// …`, `/* … */`) separate tokens and
  are otherwise ignored, as in C. Tokens are identifiers, decimal integer
  constants with no suffix, `u` or `ull` (a multi-digit constant with a
  leading `0` is refused: C reads it as octal), and the punctuators the
  printer uses, by maximal munch. Anything else — a preprocessor line, a
  string, `>`, `?` — is refused, so a `#define` in the text cannot change what
  a name means behind the parser's back.
- **Declarations** by C's inside-out declarator grammar (`*`, `[k]`, a
  parameter list, parentheses), the inverse of `Print.declare`.
- **Expressions** in the printed form: every compound one parenthesised, so
  there is no precedence to get wrong; a parenthesised type is a cast.
- **Names.** C resolves an identifier to the innermost declaration: a
  parameter or local first, else a global. So does the parser (`LVal.var`,
  `LVal.glob`). A call `f(…)` is a host call (`Stmt.host`) when `f` is one of
  the host functions the program declares, else a call (`Stmt.call`).
- **What the text leaves implicit.** `NULL` carries no type in C; the
  subset's `Expr.null t` does, and the parser takes `t` from the context C's
  type checker would use: the other operand of a comparison, the assigned
  location, the callee's parameter, the function's return type, the local
  being initialised. Likewise a constant `Nu` is a `uint8_t` literal where
  the context is `uint8_t` and a `uint32_t` one otherwise. Neither choice
  changes a value the evaluator computes.
- **`uint8_t` arithmetic.** C computes `a + b` on two `uint8_t` in `int`
  (C17 6.3.1.1p2), so the printer writes the subset's 8-bit operator with its
  result cast back, `((uint8_t)(a + b))` (`Print.wrapU8`, `Codegen.IntC`).
  That cast reads back as the operator; a `uint8_t` operator without it is
  refused, since C would read it differently. A cast of anything else stays
  a cast.
- **Spans** (card `csubset-bytespan`). The span header
  (`Print.spanHeaderText`) is read only verbatim, as one token, and only
  where the program uses spans; `amcc_span_of(…)`, `amcc_span_sub(…)`,
  `(s).n` and `(s).p[i]` are the span forms, the operand of `.n` and `.p[i]`
  read back only when it is a span. A lone `(e)` reads as `e`.
- **Statement sequences** are right-nested (`Stmt.block`'s shape); a program
  whose `seq`s nest the other way prints the same text and does not parse back
  to itself — the check then fails, which is the point of a check.

Every function is structural (on the input, on syntax, or on an explicit
fuel bound), so the kernel can evaluate it on a concrete text.
-/

namespace Codegen
namespace Parse

open CSubset

/-! ## Tokens -/

inductive Sfx where
  | none | u | ull
  deriving DecidableEq, Repr

inductive Punct where
  | lp | rp | lb | rb | ls | rs | semi | comma | assign | eq | ne | lt | le
  | land | lor | bang | tilde | amp | bar | caret | plus | minus | star | slash
  | pct | shr | shl | arrow | dot | incr | qmark | colon
  deriving DecidableEq, Repr

inductive Tok where
  | id  : List Char → Tok
  | num : Nat → Sfx → Tok
  | p   : Punct → Tok
  /-- `#include "amcc_alloc.h"`, the one preprocessor line the dialect has. -/
  | allocInc : Tok
  /-- The span header, `Print.spanHeaderText`, read only verbatim. -/
  | spanHdr : Tok
  /-- `// ro\n`, the marker prefixing a `Program.ro` declaration. -/
  | roMark : Tok
  deriving DecidableEq, Repr

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

def spanId : List Char → List Char × List Char
  | c :: cs => if isIdChar c then let r := spanId cs; (c :: r.1, r.2) else ([], c :: cs)
  | [] => ([], [])

def spanDigits : List Char → List Char × List Char
  | c :: cs => if c.isDigit then let r := spanDigits cs; (c :: r.1, r.2) else ([], c :: cs)
  | [] => ([], [])

def digitsVal (ds : List Char) : Nat :=
  ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def spanHex : List Char → List Char × List Char
  | c :: cs => if isHex c then let r := spanHex cs; (c :: r.1, r.2) else ([], c :: cs)
  | [] => ([], [])

def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else 10 + (c.toNat - 'A'.toNat)

def hexVal (ds : List Char) : Nat :=
  ds.foldl (fun n c => 16 * n + hexDigitVal c) 0

def dropLine : List Char → List Char
  | '\n' :: r => r
  | _ :: r => dropLine r
  | [] => []

def dropBlock : List Char → Option (List Char)
  | '*' :: '/' :: r => some r
  | _ :: r => dropBlock r
  | [] => none

def punct2 : Char → Char → Option Punct
  | '-', '>' => some .arrow | '=', '=' => some .eq | '!', '=' => some .ne
  | '<', '=' => some .le | '<', '<' => some .shl | '>', '>' => some .shr | '&', '&' => some .land | '|', '|' => some .lor
  | '+', '+' => some .incr
  | _, _ => none

def punct1 : Char → Option Punct
  | '(' => some .lp | ')' => some .rp | '{' => some .lb | '}' => some .rb
  | '[' => some .ls | ']' => some .rs | ';' => some .semi | ',' => some .comma
  | '=' => some .assign | '<' => some .lt | '!' => some .bang | '~' => some .tilde
  | '&' => some .amp | '|' => some .bar | '^' => some .caret | '+' => some .plus
  | '-' => some .minus | '*' => some .star | '/' => some .slash | '%' => some .pct
  | '.' => some .dot | '?' => some .qmark | ':' => some .colon
  | _ => none

/-- `include "amcc_alloc.h"`, after the `#`. -/
def allocIncChars : List Char := "include \"amcc_alloc.h\"".toList

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- The span header's characters (card `csubset-bytespan`). -/
def spanHdrChars : List Char := Print.spanHeaderText.toList

/-- `/ ro\n`, after the leading `/`. -/
def roMarkChars : List Char := "/ ro\n".toList

/-- The suffix of an integer constant, and what follows it; `none` if an
identifier character follows (another suffix, a hexadecimal constant). -/
def numSfx (r : List Char) : Option (Sfx × List Char) :=
  let (s, r) : Sfx × List Char := match r with
    | 'u' :: 'l' :: 'l' :: r => (.ull, r)
    | 'u' :: r => (.u, r)
    | r => (.none, r)
  match r with
  | c :: _ => if isIdChar c then none else some (s, r)
  | [] => some (s, r)

/-- Lex, with fuel (one unit per step; every step consumes a character),
tail-recursively: `acc` holds the tokens so far, reversed. -/
def lexF : Nat → List Char → List Tok → Option (List Tok)
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | n + 1, c :: cs, acc =>
    if isWs c then lexF n cs acc
    else if c == '/' && roMarkChars.isPrefixOf cs then
      lexF n (cs.drop roMarkChars.length) (Tok.roMark :: acc)
    else if c == '/' && cs.head? == some '/' then lexF n (dropLine cs) acc
    else if c == '/' && cs.head? == some '*' then
      match dropBlock (cs.drop 1) with
      | some r => lexF n r acc
      | none => none
    else if c == 't' && spanHdrChars.isPrefixOf (c :: cs) then
      lexF n (cs.drop (spanHdrChars.length - 1)) (Tok.spanHdr :: acc)
    else if c == '#' then
      if allocIncChars.isPrefixOf cs then lexF n (cs.drop allocIncChars.length) (Tok.allocInc :: acc)
      else none
    else if isIdStart c then
      let (a, r) := spanId cs
      lexF n r (Tok.id (c :: a) :: acc)
    else if c == '0' && cs.head? == some 'x' then
      let (ds, r) := spanHex (cs.drop 1)
      if ds.isEmpty then none else
      match numSfx r with
      | some (s, r) => lexF n r (Tok.num (hexVal ds) s :: acc)
      | none => none
    else if c.isDigit then
      let (ds, r) := spanDigits cs
      if c == '0' && !ds.isEmpty then none else
      match numSfx r with
      | some (s, r) => lexF n r (Tok.num (digitsVal (c :: ds)) s :: acc)
      | none => none
    else
      match cs with
      | d :: r =>
        match punct2 c d with
        | some p => lexF n r (Tok.p p :: acc)
        | none => match punct1 c with
          | some p => lexF n cs (Tok.p p :: acc)
          | none => none
      | [] => match punct1 c with
        | some p => some (Tok.p p :: acc).reverse
        | none => none

def lex (s : String) : Option (List Tok) := let cs := s.toList; lexF (cs.length + 1) cs []

/-! ## The parser, before names and `NULL` are resolved -/

/-- An lvalue as written: a bare name is resolved to a local or a global later. -/
inductive PLVal where
  | name  : Ident → PLVal
  | deref : Ident → PLVal
  | arrow : Ident → Ident → PLVal
  | fld   : PLVal → Ident → PLVal
  | idx   : PLVal → Index → PLVal
  deriving Repr, Inhabited

inductive PExpr where
  | null   : PExpr
  | numU   : Nat → PExpr
  | numULL : Nat → PExpr
  | bool   : Bool → PExpr
  | rd     : PLVal → PExpr
  | un     : UnOp → PExpr → PExpr
  | bin    : BinOp → PExpr → PExpr → PExpr
  | cast   : ScalarTy → PExpr → PExpr
  | addr   : PLVal → PExpr
  | cond   : PExpr → PExpr → PExpr → PExpr
  | spanOf  : PLVal → PExpr → PExpr → PExpr
  | spanLen : PExpr → PExpr
  | spanAt  : PExpr → PExpr → PExpr
  | spanSub : PExpr → PExpr → PExpr → PExpr
  deriving Repr, Inhabited

inductive PStmt where
  | skip   : PStmt
  | assign : PLVal → PExpr → PStmt
  | seq    : PStmt → PStmt → PStmt
  | cond   : PExpr → PStmt → PStmt → PStmt
  | forN   : Ident → Index → PStmt → PStmt
  | forW   : Ident → Index → PExpr → PStmt → PStmt
  | call   : Option Ident → Ident → List PExpr → PStmt
  | ret    : Option PExpr → PStmt
  | trap   : Nat → PStmt
  /-- `x = amcc_alloc(sizeof(T));` (no count) or
  `x = amcc_alloc_n(n, sizeof(E));`: the type `sizeof` names. -/
  | alloc  : Ident → Ty → Option Index → PStmt
  /-- `amcc_free(x, sizeof(T));` (`some T`) or `amcc_free_n(x);`. -/
  | free   : Ident → Option Ty → PStmt
  deriving Repr, Inhabited

/-- A declarator, inside out. -/
inductive Dcl where
  | name : Ident → Dcl
  | ptr  : Dcl → Dcl
  | arr  : Dcl → Nat → Dcl
  /-- A parameter list: each parameter's `const` flag, base type and declarator. -/
  | fn   : Dcl → List (Bool × Ty × Dcl) → Dcl
  deriving Repr, Inhabited

/-- A function signature. -/
structure Sig where
  name   : Ident
  params : List (Ident × ValTy)
  ret    : Option ValTy
  deriving DecidableEq, Repr

def FunDef.sig (fd : FunDef) : Sig := ⟨fd.name, fd.params, fd.ret⟩

/-- Storage class as written. -/
inductive Stor where
  | none | stat | statInline | ext
  deriving DecidableEq, Repr

/-- A top-level item. -/
inductive Item where
  | trapProto : Item
  | allocInc  : Item
  | spanHdr   : Item
  | strct     : StructDef → Item
  | glob      : Stor → GlobalDef → Item
  | roGlob    : Stor → GlobalDef → Item
  | proto     : Stor → Sig → Item
  | fn        : Stor → Sig → List (Ident × ValTy × PExpr) → PStmt → Item
  /-- card `t5a`: `static const T name = v;`, a `Program.consts` entry. -/
  | cnst      : ConstDef → Item
  deriving Repr, Inhabited

abbrev PM (α : Type) := List Tok → Option (α × List Tok)

def str (cs : List Char) : Ident := String.ofList cs

def kw (s : List Char) : Tok := .id s

def tok (t : Tok) : PM Unit := fun ts => match ts with
  | t' :: r => if t' = t then some ((), r) else none
  | [] => none

def pp (p : Punct) : PM Unit := tok (.p p)

def ident : PM Ident := fun ts => match ts with
  | .id x :: r => some (str x, r)
  | _ => none

def scalarKw : List Char → Option ScalarTy
  | ['u','i','n','t','8','_','t'] => some .u8
  | ['u','i','n','t','3','2','_','t'] => some .u32
  | ['u','i','n','t','6','4','_','t'] => some .u64
  | ['b','o','o','l'] => some .bool
  | _ => none

def kwStruct : List Char := ['s','t','r','u','c','t']
def kwVoid : List Char := ['v','o','i','d']
def kwSpan : List Char := "amcc_span".toList
def kwConst : List Char := ['c','o','n','s','t']

/-- A declaration's base type: `none` for `void`. -/
def baseTy : PM (Option Ty) := fun ts => match ts with
  | .id x :: r =>
    match scalarKw x with
    | some s => some (some (.scalar s), r)
    | none =>
      if x = kwVoid then some (none, r)
      else if x = kwSpan then some (some .span, r)
      else if x = kwStruct then match r with
        | .id n :: r' => some (some (.strct (str n)), r')
        | _ => none
      else none
  | _ => none

/-- A base type with an optional leading `const`. -/
def cBaseTy : PM (Bool × Option Ty) := fun ts => match ts with
  | .id c :: r =>
    if c = kwConst then (baseTy r).map fun (b, r) => ((true, b), r)
    else (baseTy ts).map fun (b, r) => ((false, b), r)
  | _ => none

/-- Does the token begin a type? -/
def startsTy : List Tok → Bool
  | .id x :: _ => (scalarKw x).isSome || x = kwStruct || x = kwSpan || x = kwConst
  | _ => false

mutual
/-- `D := '*' D | direct suffix*`. -/
def pDcl : Nat → PM Dcl
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .p .star :: r => (pDcl n r).map fun (d, r) => (.ptr d, r)
    | _ => match pDirect n ts with
      | some (d, r) => pSuffix n d r
      | none => none

def pDirect : Nat → PM Dcl
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .id x :: r => some (.name (str x), r)
    | .p .lp :: r => match pDcl n r with
      | some (d, .p .rp :: r) => some (d, r)
      | _ => none
    | _ => none

def pSuffix : Nat → Dcl → PM Dcl
  | 0, _ => fun _ => none
  | n + 1, d => fun ts => match ts with
    | .p .ls :: .num k .none :: .p .rs :: r => pSuffix n (.arr d k) r
    | .p .lp :: .id v :: .p .rp :: r =>
      if v = kwVoid then pSuffix n (.fn d []) r else none
    | .p .lp :: r => match pParams n r with
      | some (ps, r) => pSuffix n (.fn d ps) r
      | none => none
    | _ => some (d, ts)

/-- `param (',' param)* ')'`. -/
def pParams : Nat → PM (List (Bool × Ty × Dcl))
  | 0 => fun _ => none
  | n + 1 => fun ts => match cBaseTy ts with
    | some ((isC, some b), r) => match pDcl n r with
      | some (d, .p .comma :: r) => (pParams n r).map fun (ps, r) => ((isC, b, d) :: ps, r)
      | some (d, .p .rp :: r) => some ([(isC, b, d)], r)
      | _ => none
    | _ => none
end

/-- The name and type a declarator declares at base type `b`. -/
def tyOf : Ty → Dcl → Option (Ident × Ty)
  | b, .name x => some (x, b)
  | b, .ptr d => tyOf (.ptr b) d
  | b, .arr d k => tyOf (.arr b k) d
  | _, .fn _ _ => none

def toValTy (isC : Bool) : Ty → Option ValTy
  | .scalar s => if isC then none else some (.scalar s)
  | .ptr t    => some (if isC then .cptr t else .ptr t)
  | .span     => if isC then none else some .span
  | _         => none

def param : Bool × Ty × Dcl → Option (Ident × ValTy)
  | (isC, b, d) => do let (x, t) ← tyOf b d; let vt ← toValTy isC t; pure (x, vt)

/-- A function declarator at base type `b` (`none`: `void`): its name, its
parameters and its return type. -/
def funOf (isC : Bool) : Option Ty → Dcl → Option Sig
  | b, .fn (.name f) ps => do
    let ps ← ps.mapM param
    match b with
    | none => if isC then none else pure ⟨f, ps, none⟩
    | some t => do let vt ← toValTy isC t; pure ⟨f, ps, some vt⟩
  | some b, .ptr d => funOf isC (some (.ptr b)) d
  | some b, .arr d k => funOf isC (some (.arr b k)) d
  | _, _ => none

def isFunDcl : Dcl → Bool
  | .fn (.name _) _ => true
  | .ptr d | .arr d _ => isFunDcl d
  | _ => false

/-! ### Expressions and lvalues -/

def pIndex : PM Index := fun ts => match ts with
  | .num k .u :: r => some (.lit k, r)
  | .id x :: r => some (.var (str x), r)
  | _ => none

/-- `.f` and `[i]` after an lvalue. -/
def pPost : Nat → PLVal → PM PLVal
  | 0, _ => fun _ => none
  | n + 1, l => fun ts => match ts with
    | .p .dot :: .id f :: r => pPost n (.fld l (str f)) r
    | .p .ls :: r => match pIndex r with
      | some (i, .p .rs :: r) => pPost n (.idx l i) r
      | _ => none
    | _ => some (l, ts)

/-- An lvalue: `x`, `p->f` or `(*p)`, then `.f` and `[i]`. -/
def pLVal (n : Nat) : PM PLVal := fun ts => match ts with
  | .id x :: .p .arrow :: .id f :: r => pPost n (.arrow (str x) (str f)) r
  | .id x :: r => pPost n (.name (str x)) r
  | .p .lp :: .p .star :: .id p :: .p .rp :: r => pPost n (.deref (str p)) r
  | _ => none

def binOpOf : Punct → Option BinOp
  | .plus => some .add | .minus => some .sub | .star => some .mul
  | .amp => some .band | .bar => some .bor | .caret => some .bxor
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le
  | .land => some .land | .lor => some .lor | .slash => some .div | .pct => some .mod | .shr => some .shr | .shl => some .shl
  | _ => none

def kwTrue : List Char := ['t','r','u','e']
def kwFalse : List Char := ['f','a','l','s','e']
def kwNull : List Char := ['N','U','L','L']
def kwCsIsNeg  : List Char := ['c','s','_','i','s','_','n','e','g']
def kwCsSlt    : List Char := ['c','s','_','s','l','t']
def kwCsSle    : List Char := ['c','s','_','s','l','e']
def kwCsAddOvf : List Char := ['c','s','_','a','d','d','_','o','v','f']
def kwCsSubOvf : List Char := ['c','s','_','s','u','b','_','o','v','f']
def kwCsMulOvf : List Char := ['c','s','_','m','u','l','_','o','v','f']

def kwSpanOf  : List Char := "amcc_span_of".toList
def kwSpanSub : List Char := "amcc_span_sub".toList

def csBinOpOf (x : List Char) : Option BinOp :=
  if x = kwCsSlt then some .slt
  else if x = kwCsSle then some .sle
  else if x = kwCsAddOvf then some .addOvf
  else if x = kwCsSubOvf then some .subOvf
  else if x = kwCsMulOvf then some .mulOvf
  else none

/-- An expression: a constant, `NULL`, an lvalue, a `cs_*` operator call, or a parenthesised compound. -/
def pExpr : Nat → PM PExpr
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .num k .u :: r => some (.numU k, r)
    | .num k .ull :: r => some (.numULL k, r)
    | .id x :: .p .lp :: r =>
      if x = kwCsIsNeg then
        match pExpr n r with
        | some (a, .p .rp :: r') => some (.un .isNeg a, r')
        | _ => none
      else match csBinOpOf x with
        | some op => match pExpr n r with
          | some (a, .p .comma :: r1) => match pExpr n r1 with
            | some (b, .p .rp :: r2) => some (.bin op a b, r2)
            | _ => none
          | _ => none
        | none =>
          -- Spans: `amcc_span_of(l, o, n)`, `amcc_span_sub(s, o, n)`.
          if x = kwSpanOf then match pLVal n r with
            | some (l, .p .comma :: r1) => match pExpr n r1 with
              | some (o, .p .comma :: r2) => match pExpr n r2 with
                | some (k, .p .rp :: r3) => some (.spanOf l o k, r3)
                | _ => none
              | _ => none
            | _ => none
          else if x = kwSpanSub then match pExpr n r with
            | some (s, .p .comma :: r1) => match pExpr n r1 with
              | some (o, .p .comma :: r2) => match pExpr n r2 with
                | some (k, .p .rp :: r3) => some (.spanSub s o k, r3)
                | _ => none
              | _ => none
            | _ => none
          else none
    | .id x :: r =>
      if x = kwTrue then some (.bool true, r)
      else if x = kwFalse then some (.bool false, r)
      else if x = kwNull then some (.null, r)
      else (pLVal n ts).map fun (l, r) => (.rd l, r)
    | .p .lp :: .p .star :: _ => (pLVal n ts).map fun (l, r) => (.rd l, r)
    | .p .lp :: r =>
      -- A compound after `(`; a lone `(e)` is `e`, which is how a span
      -- operand of `.n` and `.p[i]` reads.
      let general : Unit → Option (PExpr × List Tok) := fun _ => match pExpr n r with
        | some (a, .p .qmark :: r) => match pExpr n r with
          | some (b, .p .colon :: r) => (pExpr n r).map fun (c, r) => (.cond a b c, r)
          | _ => none
        | some (a, .p .rp :: r) => some (a, .p .rp :: r)
        | some (a, .p o :: r) => match binOpOf o with
          | some op => (pExpr n r).map fun (b, r) => (.bin op a b, r)
          | none => none
        | _ => none
      let inner : Option (PExpr × List Tok) := match r with
        | .p .bang :: r => (pExpr n r).map fun (e, r) => (.un .lnot e, r)
        | .p .tilde :: r => (pExpr n r).map fun (e, r) => (.un .bnot e, r)
        | .p .amp :: r => (pLVal n r).map fun (l, r) => (.addr l, r)
        | .p .lp :: .id t :: .p .rp :: r' => match scalarKw t with
          | some s => (pExpr n r').map fun (e, r) => (.cast s e, r)
          | none => general ()
        | _ => general ()
      match inner with
      | some (e, .p .rp :: .p .dot :: .id ['n'] :: r) => some (.spanLen e, r)
      | some (e, .p .rp :: .p .dot :: .id ['p'] :: .p .ls :: r) => match pExpr n r with
        | some (i, .p .rs :: r) => some (.spanAt e i, r)
        | _ => none
      | some (e, .p .rp :: r) => some (e, r)
      | _ => none
    | _ => none

/-- `e (',' e)* ')'` or `')'`. -/
def pArgs : Nat → PM (List PExpr)
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .p .rp :: r => some ([], r)
    | _ => match pExpr n ts with
      | some (e, .p .comma :: r) => match pArgs n r with
        | some (es, r) => if es.isEmpty then none else some (e :: es, r)
        | none => none
      | some (e, .p .rp :: r) => some ([e], r)
      | _ => none

/-! ### Statements -/

def kwIf : List Char := ['i','f']
def kwElse : List Char := ['e','l','s','e']
def kwFor : List Char := ['f','o','r']
def kwReturn : List Char := ['r','e','t','u','r','n']
def kwTrap : List Char := ['m','e','_','t','r','a','p']
def kwSizeof : List Char := "sizeof".toList
def kwAlloc : List Char := "amcc_alloc".toList
def kwAllocN : List Char := "amcc_alloc_n".toList
def kwFree : List Char := "amcc_free".toList
def kwFreeN : List Char := "amcc_free_n".toList

/-- A type name as `Print.tyName` writes it: a base type and stars. -/
def pStars : Nat → Ty → PM Ty
  | 0, _ => fun _ => none
  | n + 1, t => fun ts => match ts with
    | .p .star :: r => pStars n (.ptr t) r
    | _ => some (t, ts)

/-- `sizeof(T)`. -/
def pSizeof : PM Ty := fun ts => match ts with
  | .id k :: .p .lp :: r =>
    if k = kwSizeof then match baseTy r with
      | some (some b, r) => match pStars (r.length + 1) b r with
        | some (t, .p .rp :: r) => some (t, r)
        | _ => none
      | _ => none
    else none
  | _ => none

/-- The allocation statements: `x = amcc_alloc(sizeof(T));`,
`x = amcc_alloc_n(n, sizeof(E));`, `amcc_free(x, sizeof(T));`,
`amcc_free_n(x);`. -/
def pAllocStmt : PM PStmt := fun ts => match ts with
  | .id x :: .p .assign :: .id f :: .p .lp :: r =>
    if f = kwAlloc then match pSizeof r with
      | some (t, .p .rp :: .p .semi :: r) => some (.alloc (str x) t none, r)
      | _ => none
    else if f = kwAllocN then match pIndex r with
      | some (i, .p .comma :: r) => match pSizeof r with
        | some (t, .p .rp :: .p .semi :: r) => some (.alloc (str x) t (some i), r)
        | _ => none
      | _ => none
    else none
  | .id f :: .p .lp :: .id x :: r =>
    if f = kwFree then match r with
      | .p .comma :: r => match pSizeof r with
        | some (t, .p .rp :: .p .semi :: r) => some (.free (str x) (some t), r)
        | _ => none
      | _ => none
    else if f = kwFreeN then match r with
      | .p .rp :: .p .semi :: r => some (.free (str x) none, r)
      | _ => none
    else none
  | _ => none

/-- `{ s₁ … sₙ }`, right-nested, as `Stmt.block`. -/
def blockOf : List PStmt → Option PStmt
  | [] => none
  | [s] => some s
  | s :: ss => (blockOf ss).map (.seq s)

/-- `(` cond `)` where `cond` is a top-level unary or binary expression
without its outer brackets, or any non-unary/non-binary expression. -/
def pCond (n : Nat) : PM PExpr := fun ts => match ts with
  | .p .lp :: r =>
    let inner : Option (PExpr × List Tok) := match r with
      | .p .bang :: r => (pExpr n r).map fun (e, r) => (.un .lnot e, r)
      | .p .tilde :: r => (pExpr n r).map fun (e, r) => (.un .bnot e, r)
      | _ => match pExpr n r with
        | some (e, .p .rp :: r') =>
          match e with
          | .un o _ => if Print.isParenUn o then none else some (e, .p .rp :: r')
          | .bin o _ _ => if Print.isParenBin o then none else some (e, .p .rp :: r')
          | _ => some (e, .p .rp :: r')
        | some (a, .p o :: r') => match binOpOf o with
          | some op => (pExpr n r').map fun (b, r'') => (.bin op a b, r'')
          | none => none
        | _ => none
    match inner with
    | some (e, .p .rp :: r) => some (e, r)
    | _ => none
  | _ => none

mutual
def pStmt : Nat → PM PStmt
  | 0 => fun _ => none
  | n + 1 => fun ts => match pAllocStmt ts with
  | some r => some r
  | none => match ts with
    | .p .semi :: r => some (.skip, r)
    | .id k :: .p .lp :: .num c .none :: .p .rp :: .p .semi :: r =>
      if k = kwTrap then some (.trap c, r) else none
    | .id k :: r =>
      if k = kwIf then match pCond n r with
        | some (c, r) => match pBody n r with
          | some (a, .id e :: r') =>
            if e = kwElse then (pBody n r').map fun (b, r) => (.cond c a b, r)
            else some (.cond c a .skip, .id e :: r')
          | some (a, r) => some (.cond c a .skip, r)
          | none => none
        | none => none
      else if k = kwFor then match r with
        | .p .lp :: .id x :: .p .assign :: .num 0 .u :: .p .semi :: r =>
          match r with
          | .p .lp :: .id x' :: .p .lt :: r => match pIndex r with
            | some (b, .p .rp :: .p .land :: r) => match pExpr n r with
              | some (g, .p .semi :: .p .incr :: .id x'' :: .p .rp :: r) =>
                if x' = x && x'' = x then
                  (pBody n r).map fun (body, r) => (.forW (str x) b g body, r)
                else none
              | _ => none
            | _ => none
          | .id x' :: .p .lt :: r => match pIndex r with
            | some (b, .p .semi :: .p .incr :: .id x'' :: .p .rp :: r) =>
              if x' = x && x'' = x then
                (pBody n r).map fun (body, r) => (.forN (str x) b body, r)
              else none
            | _ => none
          | _ => none
        | _ => none
      else if k = kwReturn then match r with
        | .p .semi :: r => some (.ret none, r)
        | _ => match pExpr n r with
          | some (e, .p .semi :: r) => some (.ret (some e), r)
          | _ => none
      else match r with
        | .p .lp :: r =>
          if k = kwCsIsNeg || (csBinOpOf k).isSome || k = kwSpanOf || k = kwSpanSub then none
          else match pArgs n r with
            | some (as, .p .semi :: r) => some (.call none (str k) as, r)
            | _ => none
        | .p .assign :: .id f :: .p .lp :: r =>
          if f = kwCsIsNeg || (csBinOpOf f).isSome || f = kwSpanOf || f = kwSpanSub then
            pAssign n ts
          else match pArgs n r with
            | some (as, .p .semi :: r) => some (.call (some (str k)) (str f) as, r)
            | _ => none
        | _ => pAssign n ts
    | _ => pAssign n ts

def pAssign : Nat → PM PStmt
  | 0 => fun _ => none
  | n + 1 => fun ts => match pLVal n ts with
    | some (l, .p .assign :: r) => match pExpr n r with
      | some (e, .p .semi :: r) => some (.assign l e, r)
      | _ => none
    | _ => none

/-- Statements up to (not including) `}`. -/
def pStmts : Nat → PM (List PStmt)
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .p .rb :: _ => some ([], ts)
    | _ => match pStmt n ts with
      | some (s, r) => (pStmts n r).map fun (ss, r) => (s :: ss, r)
      | none => none

/-- `{ s₁ … sₙ }`. -/
def pBody : Nat → PM PStmt
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .p .lb :: r => match pStmts n r with
      | some (ss, .p .rb :: r) => (blockOf ss).map fun s => (s, r)
      | _ => none
    | _ => none
end

/-! ### Declarations -/

/-- `__attribute__((unused))` after a local's declarator: the printer's mark
on a local the body never names; it carries nothing. -/
def dropUnused : List Tok → List Tok
  | .id ['_','_','a','t','t','r','i','b','u','t','e','_','_'] :: .p .lp :: .p .lp :: .id ['u','n','u','s','e','d'] :: .p .rp :: .p .rp :: r => r
  | r => r

/-- The locals: `T x = e;` while a type begins the line. -/
def pLocals : Nat → PM (List (Ident × ValTy × PExpr))
  | 0 => fun _ => none
  | n + 1 => fun ts =>
    if !startsTy ts then some ([], ts) else
    match cBaseTy ts with
    | some ((isC, some b), r) => match (pDcl n r).map (fun (dr : _ × List Tok) => (dr.1, dropUnused dr.2)) with
      | some (d, .p .assign :: r) => match pExpr n r, param (isC, b, d) with
        | some (e, .p .semi :: r), some (x, vt) =>
          (pLocals n r).map fun (ls, r) => ((x, vt, e) :: ls, r)
        | _, _ => none
      | _ => none
    | _ => none

/-- `T x;` fields up to `}`. -/
def pFields : Nat → PM (List (Ident × Ty))
  | 0 => fun _ => none
  | n + 1 => fun ts => match ts with
    | .p .rb :: _ => some ([], ts)
    | _ => match baseTy ts with
      | some (some b, r) => match pDcl n r with
        | some (d, .p .semi :: r) => match tyOf b d with
          | some f => (pFields n r).map fun (fs, r) => (f :: fs, r)
          | none => none
        | _ => none
      | _ => none

def kwTypedef : List Char := ['t','y','p','e','d','e','f']
def kwStatic : List Char := ['s','t','a','t','i','c']
def kwInline : List Char := ['i','n','l','i','n','e']
def kwExtern : List Char := ['e','x','t','e','r','n']
def kwNoreturn : List Char := ['_','N','o','r','e','t','u','r','n']
def kwInt : List Char := ['i','n','t']
def kwCode : List Char := ['c','o','d','e']

/-- A struct definition, `typedef struct N { fields } N;`. -/
def pStruct (n : Nat) : PM Item := fun ts => match ts with
  | .id t :: .id s :: .id nm :: .p .lb :: r =>
    if t = kwTypedef && s = kwStruct then match pFields n r with
      | some (fs, .p .rb :: .id nm' :: .p .semi :: r) =>
        if nm' = nm then some (.strct ⟨str nm, fs⟩, r) else none
      | _ => none
    else none
  | _ => none

/-- The trap's prototype, `_Noreturn void me_trap(int code);`. -/
def pTrapProto : PM Item := fun ts => match ts with
  | .id nr :: .id v :: .id tp :: .p .lp :: .id i :: .id c :: .p .rp :: .p .semi :: r =>
    if nr = kwNoreturn && v = kwVoid && tp = kwTrap && i = kwInt && c = kwCode then
      some (.trapProto, r)
    else none
  | _ => none

/-- card `t5a`: a named constant's value, as `Print.lit` prints one of type `t`. -/
def constLit : ScalarTy → Tok → Option Lit
  | .u8, .num n .u => if n < 256 then some (.u8 (UInt8.ofNat n)) else none
  | .u32, .num n .u => if n < 4294967296 then some (.u32 (UInt32.ofNat n)) else none
  | .u64, .num n .ull => if n < 18446744073709551616 then some (.u64 (UInt64.ofNat n)) else none
  | .bool, .id x =>
    if x = "true".toList then some (.bool true) else if x = "false".toList then some (.bool false) else none
  | _, _ => none

/-- A global, a prototype or a function definition. -/
def pDecl (n : Nat) : PM Item := fun ts =>
  let (isRo, ts) : Bool × List Tok := match ts with
    | .roMark :: r => (true, r)
    | _ => (false, ts)
  let (st, ts) : Stor × List Tok := match ts with
    | .id k :: .id m :: r =>
      if k = kwStatic && m = kwInline then (.statInline, r)
      else if k = kwStatic then (.stat, .id m :: r)
      else if k = kwExtern then (.ext, .id m :: r)
      else (.none, ts)
    | .id k :: r => if k = kwStatic then (.stat, r) else if k = kwExtern then (.ext, r) else (.none, ts)
    | _ => (.none, ts)
  match cBaseTy ts with
  | some ((isC, b), r) => match pDcl n r with
    | some (d, r) =>
      if isFunDcl d then
        if isRo then none
        else match funOf isC b d with
          | some sg => match r with
            | .p .semi :: r => some (.proto st sg, r)
            | .p .lb :: r => match pLocals n r with
              | some (ls, r) => match pStmts n r with
                | some (ss, .p .rb :: r) => (blockOf ss).map fun body => (.fn st sg ls body, r)
                | _ => none
              | none => none
            | _ => none
          | none => none
      else if isC then
        -- card `t5a`: a named constant
        match st, b, d, r with
        | .stat, some (.scalar t), .name x, .p .assign :: tk :: .p .semi :: r =>
          if isRo then none else (constLit t tk).map fun l => (.cnst ⟨x, l⟩, r)
        | _, _, _, _ => none
      else match b, r with
        | some b, .p .semi :: r =>
          (tyOf b d).map fun (x, t) => (if isRo then .roGlob st ⟨x, t⟩ else .glob st ⟨x, t⟩, r)
        | _, _ => none
    | none => none
  | none => none

def pItem (n : Nat) : PM Item := fun ts =>
  match ts with
  | .allocInc :: r => some (.allocInc, r)
  | .spanHdr :: r => some (.spanHdr, r)
  | _ =>
  match pStruct n ts with
  | some r => some r
  | none => match pTrapProto ts with
    | some r => some r
    | none => pDecl n ts

def pItemsF : Nat → Nat → List Tok → Option (List Item)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | k + 1, n, ts => match pItem n ts with
    | some (it, r) => (it :: ·) <$> pItemsF k n r
    | none => none

/-- The items of a text: fuel is the token count, ample for every recursion
(each consumes at least one token). -/
def items (s : String) : Option (List Item) := do
  let ts ← lex s
  pItemsF (ts.length + 1) (4 * (ts.length + 1)) ts

/-! ## Resolution: names, `NULL`, constants -/

/-- What a function body is read against. -/
structure Ctx where
  structs : List StructDef
  globals : List GlobalDef
  /-- Every function a body may call (the program's, declared or defined). -/
  funs    : List Sig
  hosts   : List HostDecl
  /-- The parameters and locals in scope. -/
  scope   : List (Ident × ValTy)
  ret     : Option ValTy

def fieldTy (ss : List StructDef) (n f : Ident) : Option Ty := do
  let sd ← ss.find? (·.name == n)
  (sd.fields.find? (·.1 == f)).map (·.2)

def varTy (c : Ctx) (x : Ident) : Option Ty := (c.scope.find? (·.1 == x)).map (·.2.toTy)

def lvTy (c : Ctx) : LVal → Option Ty
  | .var x => varTy c x
  | .glob g => (c.globals.find? (·.name == g)).map (·.ty)
  | .deref p => match varTy c p with | some (.ptr t) => some t | _ => none
  | .fld l f => match lvTy c l with | some (.strct n) => fieldTy c.structs n f | _ => none
  | .idx l _ => match lvTy c l with | some (.arr t _) => some t | _ => none

def isSignedBin : BinOp → Bool
  | .slt | .sle | .addOvf | .subOvf | .mulOvf => true
  | _ => false

def isCmp : BinOp → Bool
  | .eq | .ne | .lt | .le | .slt | .sle | .addOvf | .subOvf | .mulOvf | .land | .lor => true
  | _ => false

def exTy (c : Ctx) : Expr → Option Ty
  | .lit (.u8 _) => some (.scalar .u8)
  | .lit (.u32 _) => some (.scalar .u32)
  | .lit (.u64 _) => some (.scalar .u64)
  | .lit (.bool _) => some (.scalar .bool)
  | .rd l => lvTy c l
  | .un .lnot _ | .un .isNeg _ => some (.scalar .bool)
  | .un .bnot e => exTy c e
  | .bin o a _ => if isCmp o then some (.scalar .bool) else exTy c a
  | .cast t _ => some (.scalar t)
  | .addr l => (lvTy c l).map .ptr
  | .cond _ a _ => exTy c a
  | .null t => some (.ptr t)
  | .spanOf _ _ _ | .spanSub _ _ _ => some .span
  | .spanLen _ => some (.scalar .u32)
  | .spanAt _ _ => some (.scalar .u8)

def resolveL (c : Ctx) : PLVal → Option LVal
  | .name x =>
    if c.scope.any (·.1 == x) then some (.var x)
    else if c.globals.any (·.name == x) then some (.glob x)
    else none
  | .deref p => some (.deref p)
  | .arrow p f => some (.fld (.deref p) f)
  | .fld l f => (resolveL c l).map (.fld · f)
  | .idx l i => (resolveL c l).map (.idx · i)

/-- `NULL` and `Nu` take no type of their own. -/
def PExpr.flex : PExpr → Bool
  | .null | .numU _ => true
  | _ => false

def orElse (a b : Option Ty) : Option Ty := match a with | some t => some t | none => b

def boolTy : Option Ty := some (.scalar .bool)
def u64Ty  : Option Ty := some (.scalar .u64)
def u32Ty  : Option Ty := some (.scalar .u32)
def spanTy : Option Ty := some .span

def u8Ty : Option Ty := some (.scalar .u8)

/-- A binary operator's operands, resolved by `ra`/`rb` against the type the
context expects: a constant or `NULL` takes its type from the other operand. -/
def binWith (c : Ctx) (o : BinOp) (aflex bflex : Bool) (ra rb : Option Ty → Option Expr)
    (exp : Option Ty) : Option Expr :=
  if o = .land || o = .lor then do
    let a' ← ra boolTy
    let b' ← rb boolTy
    pure (.bin o a' b')
  else if isSignedBin o then do
    let a' ← ra u64Ty
    let b' ← rb u64Ty
    pure (.bin o a' b')
  else
    let hint := if isCmp o then none else exp
    if aflex && !bflex then do
      let b' ← rb hint
      let a' ← ra (orElse (exTy c b') hint)
      pure (.bin o a' b')
    else do
      let a' ← ra hint
      let b' ← rb (orElse (exTy c a') hint)
      pure (.bin o a' b')

/-- Resolve an expression against the type its context expects. -/
def resolveE (c : Ctx) : PExpr → Option Ty → Option Expr
  | .null, some (.ptr t) => some (.null t)
  | .null, _ => none
  | .numU k, exp =>
    if exp = some (.scalar .u8) && k < 2 ^ 8 then some (.lit (.u8 (UInt8.ofNat k)))
    else if k < 2 ^ 32 then some (.lit (.u32 (UInt32.ofNat k)))
    else none
  | .numULL k, _ => if k < 2 ^ 64 then some (.lit (.u64 (UInt64.ofNat k))) else none
  | .bool b, _ => some (.lit (.bool b))
  | .rd l, _ => (resolveL c l).map .rd
  | .addr l, _ => (resolveL c l).map .addr
  | .un .lnot e, _ => (resolveE c e boolTy).map (.un .lnot)
  | .un .isNeg e, _ => (resolveE c e u64Ty).map (.un .isNeg)
  | .un .bnot e, exp => do
    let r ← (resolveE c e exp).map (.un .bnot)
    if exTy c r = u8Ty then none else pure r
  -- `((uint8_t)(a op b))` with `a op b` a `uint8_t` operation is how the
  -- printer writes the subset's 8-bit operation (`Print.wrapU8`): the cast is
  -- C's reduction modulo 256 that the subset's operator includes, so it reads
  -- back as the operation. Otherwise a cast is a cast.
  | .cast .u8 (.bin o a b), _ =>
    if Print.arithOp o then
      match binWith c o a.flex b.flex (resolveE c a) (resolveE c b) u8Ty with
      | some r => if exTy c r = u8Ty then some r else (resolveE c (.bin o a b) none).map (.cast .u8)
      | none => (resolveE c (.bin o a b) none).map (.cast .u8)
    else (resolveE c (.bin o a b) none).map (.cast .u8)
  | .cast .u8 (.un .bnot e), _ =>
    match resolveE c e u8Ty with
    | some e' => if exTy c e' = u8Ty then some (.un .bnot e')
                 else (resolveE c (.un .bnot e) none).map (.cast .u8)
    | none => (resolveE c (.un .bnot e) none).map (.cast .u8)
  | .cast t e, _ => (resolveE c e none).map (.cast t)
  -- Spans. The operand of `.n` and `.p[i]` must be a span: `(g).n` on a
  -- struct is C's field access, which the printer never writes; refused.
  | .spanOf l o k, _ => do
    pure (.spanOf (← resolveL c l) (← resolveE c o u32Ty) (← resolveE c k u32Ty))
  | .spanLen e, _ => do
    let e' ← resolveE c e spanTy
    if exTy c e' = spanTy then pure (.spanLen e') else none
  | .spanAt e i, _ => do
    let e' ← resolveE c e spanTy
    if exTy c e' = spanTy then pure (.spanAt e' (← resolveE c i u32Ty)) else none
  | .spanSub e o k, _ => do
    let e' ← resolveE c e spanTy
    if exTy c e' = spanTy then
      pure (.spanSub e' (← resolveE c o u32Ty) (← resolveE c k u32Ty))
    else none
  | .cond e a b, exp => do
    let e' ← resolveE c e boolTy
    if a.flex && !b.flex then do
      let b' ← resolveE c b exp
      let a' ← resolveE c a (orElse (exTy c b') exp)
      pure (.cond e' a' b')
    else do
      let a' ← resolveE c a exp
      let b' ← resolveE c b (orElse (exTy c a') exp)
      pure (.cond e' a' b')
  | .bin o a b, exp => do
    let r ← binWith c o a.flex b.flex (resolveE c a) (resolveE c b) exp
    -- C would compute a `uint8_t` operation in `int`: refused without its cast.
    if Print.arithOp o && exTy c r = u8Ty then none else pure r

def resolveArgs (c : Ctx) : List PExpr → List ValTy → Option (List Expr)
  | [], [] => some []
  | e :: es, t :: ts => do
    let e' ← resolveE c e (some t.toTy)
    let es' ← resolveArgs c es ts
    pure (e' :: es')
  | _, _ => none

def resolveS (c : Ctx) : PStmt → Option Stmt
  | .skip => some .skip
  | .assign l e => do
    let l' ← resolveL c l
    let e' ← resolveE c e (lvTy c l')
    pure (.assign l' e')
  | .seq a b => do pure (.seq (← resolveS c a) (← resolveS c b))
  | .cond e a b => do pure (.cond (← resolveE c e boolTy) (← resolveS c a) (← resolveS c b))
  | .forN x i s => (resolveS c s).map (.forN x i)
  | .forW x i g s => do pure (.forW x i (← resolveE c g boolTy) (← resolveS c s))
  | .call d f as =>
    match c.hosts.find? (·.name == f) with
    | some hd => (resolveArgs c as hd.params).map (.host d f)
    | none => match c.funs.find? (·.name == f) with
      | some sg => (resolveArgs c as (sg.params.map (·.2))).map (.call d f)
      | none => none
  | .ret none => some (.ret none)
  | .ret (some e) => (resolveE c e (c.ret.map ValTy.toTy)).map (.ret ∘ some)
  | .trap k => some (.trap k)
  -- The allocated type is `x`'s pointee type, which `sizeof` names (a row)
  -- or whose elements it names (an array, with a count).
  | .alloc x t n =>
    match varTy c x, n with
    | some (.ptr (.arr e k)), some i => if e = t then some (.alloc x (.arr e k) (some i)) else none
    | some (.ptr t'), none => if t' = t then some (.alloc x t none) else none
    | _, _ => none
  | .free x ot =>
    match varTy c x, ot with
    | some (.ptr (.arr e k)), none => some (.free x (.arr e k))
    | some (.ptr t'), some t => if t' = t then some (.free x t) else none
    | _, _ => none

def resolveLocals (c : Ctx) : List (Ident × ValTy) → List (Ident × ValTy × PExpr) →
    Option (List LocalDef)
  | _, [] => some []
  | sc, (x, vt, e) :: ls => do
    let e' ← resolveE { c with scope := sc } e (some vt.toTy)
    let rest ← resolveLocals c (sc ++ [(x, vt)]) ls
    pure ({ name := x, ty := vt, init := e' } :: rest)

/-- A function definition, read against the program's declarations. -/
def resolveFun (c : Ctx) (sg : Sig) (ls : List (Ident × ValTy × PExpr)) (body : PStmt) :
    Option FunDef := do
  let locals ← resolveLocals { c with ret := sg.ret } sg.params ls
  let sc := sg.params ++ ls.map fun (x, vt, _) => (x, vt)
  let body ← resolveS { c with scope := sc, ret := sg.ret } body
  pure { name := sg.name, params := sg.params, ret := sg.ret, locals, body }

/-! ## The two printed layouts -/

/-- Whether a function name is a `cs_*` signed-word helper or a `st_*` store
helper. -/
def isCsName (s : Ident) : Bool := s.startsWith "cs_"
def isStName (s : Ident) : Bool := s.startsWith "st_"

/-- Which kind of item: struct, global, prototype, definition, trap prototype,
or `static inline` `cs_*` helper definition. -/
def Item.kind : Item → Nat
  | .strct _ => 0 | .glob _ _ => 1 | .roGlob _ _ => 9 | .proto _ _ => 2
  | .fn .statInline sg _ _ => if isCsName sg.name then 5 else if isStName sg.name then 3 else 6
  | .fn .stat sg _ _ => if isStName sg.name then 6 else 3
  | .fn _ _ _ _ => 3 | .trapProto => 4 | .allocInc => 7 | .spanHdr => 8 | .cnst _ => 10

/-- Split items into the header's parts, in the header's order: the trap
prototype (if any), the structs, the `extern` globals, the `extern const`
read-only globals, the prototypes. -/
def headerParts : List Item →
    Option (Bool × List StructDef × List ConstDef × List GlobalDef × List GlobalDef × List Sig)
  | .trapProto :: is => do
    let (b, r) ← headerParts is
    if b then none else pure (true, r)
  | .allocInc :: _ => none
  | .spanHdr :: _ => none
  | is =>
    let ss := is.filterMap fun | .strct sd => some sd | _ => none
    let cs := is.filterMap fun | .cnst c => some c | _ => none
    let gs := is.filterMap fun | .glob .ext g => some g | _ => none
    let ros := is.filterMap fun | .roGlob .ext g => some g | _ => none
    let ps := is.filterMap fun | .proto .none sg => some sg | _ => none
    if is.length = ss.length + cs.length + gs.length + ros.length + ps.length &&
       is.map Item.kind =
         List.replicate ss.length 0 ++ List.replicate cs.length 10 ++ List.replicate gs.length 1 ++
         List.replicate ros.length 9 ++ List.replicate ps.length 2
    then some (false, ss, cs, gs, ros, ps) else none

/-- The implementation's parts: the globals' definitions, the read-only globals'
definitions, then the functions. -/
def implParts (is : List Item) :
    Option (List GlobalDef × List GlobalDef × List (Sig × List (Ident × ValTy × PExpr) × PStmt)) :=
  let gs := is.filterMap fun | .glob .none g => some g | _ => none
  let ros := is.filterMap fun | .roGlob .none g => some g | _ => none
  let fs : List (Sig × List (Ident × ValTy × PExpr) × PStmt) :=
    is.filterMap fun | .fn .none sg ls b => some (sg, ls, b) | _ => none
  if is.length = gs.length + ros.length + fs.length &&
     is.map Item.kind =
       List.replicate gs.length 1 ++ List.replicate ros.length 9 ++ List.replicate fs.length 3
  then some (gs, ros, fs) else none

/-- **A program, read back from its two printed halves** (`Print.header`
and `Print.impl` after their fixed heads, `headerBody`, `implBody`): the
structs from the header, the globals declared there and defined in the
implementation (the same), one prototype per definition (the same
signatures), the trap prototype exactly when a function traps, and every body
read against all of it. `hosts` is the program's host declarations, which
neither half prints. -/
def program2 (hosts : List HostDecl) (h c : String) : Option Program := do
  let (ai, his) : Bool × List Item := match ← items h with
    | .allocInc :: is => (true, is)
    | is => (false, is)
  let (sh, his) : Bool × List Item := match his with
    | .spanHdr :: is => (true, is)
    | is => (false, is)
  let (tp, ss, cs, gs, ros, ps) ← headerParts his
  let (gs', ros', fs) ← implParts (← items c)
  if gs' ≠ gs || ros' ≠ ros then none
  if ps ≠ fs.map (·.1) then none
  let ctx : Ctx := { structs := ss, globals := Wf.allGlobals gs ros, funs := ps, hosts, scope := [], ret := none }
  let funs ← fs.mapM fun (sg, ls, b) => resolveFun ctx sg ls b
  if tp ≠ funs.any (fun fd => Print.Stmt.hasTrap fd.body) then none
  if ai ≠ funs.any (fun fd => Print.Stmt.hasAlloc fd.body) then none
  let p : Program := { structs := ss, globals := gs, funs, hosts, ro := ros, consts := cs }
  if sh ≠ Print.usesSpan (Codegen.header p) then none
  pure p

/-- **Functions printed `static`, read back** (the layout `matcher.c` uses
for its compiled part): the `static inline` signed-word helpers (`cs_*`) that
the functions use, one `static` prototype per function, then the `static`
definitions in the same order, every body read against the declarations of
`base` (its structs, globals, functions and host functions) and the functions
themselves. -/
def staticFuns (base : Program) (s : String) : Option (List FunDef) := do
  let is ← items s
  let hs : List (Sig × List (Ident × ValTy × PExpr) × PStmt) :=
    is.filterMap fun | .fn .statInline sg ls b => if isCsName sg.name then some (sg, ls, b) else none | _ => none
  let ps : List Sig := is.filterMap fun | .proto .stat sg => some sg | _ => none
  let fs : List (Sig × List (Ident × ValTy × PExpr) × PStmt) :=
    is.filterMap fun
      | .fn .statInline sg ls b => if isStName sg.name then some (sg, ls, b) else none
      | .fn .stat sg ls b => if !isStName sg.name then some (sg, ls, b) else none
      | _ => none
  if is.length ≠ hs.length + ps.length + fs.length then none
  if is.map Item.kind ≠ List.replicate hs.length 5 ++ List.replicate ps.length 2 ++ List.replicate fs.length 3 then none
  if ps ≠ fs.map (·.1) then none
  let emptyCtx : Ctx := { structs := [], globals := [], funs := [], hosts := [], scope := [], ret := none }
  let hFuns ← hs.mapM fun (sg, ls, b) => resolveFun emptyCtx sg ls b
  let ctx : Ctx := { structs := base.structs, globals := Wf.allGlobals base.globals base.ro,
                     funs := base.funs.map FunDef.sig ++ ps, hosts := base.hosts,
                     scope := [], ret := none }
  let funs ← fs.mapM fun (sg, ls, b) => resolveFun ctx sg ls b
  if hFuns ≠ Print.usedHelpers funs then none
  pure funs

/-! ## What is parsed: the printed bodies, after the fixed heads -/

/-- `Print.header`'s fixed head: the banner, the include guard and the
standard includes. -/
def headerHead (name : String) : String :=
  Print.banner s!"{name}_gen.h" ++ "#pragma once\n"
    ++ "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n"

/-- The rest of `Print.header`: what `program2` reads. -/
def headerBody (p : Program) : String :=
  Print.allocInclude p
    ++ Print.spanHeader p
    ++ Print.trapProto p
    ++ String.join (p.structs.map (fun sd => Print.structDef sd ++ "\n"))
    ++ String.join (p.consts.map (fun c => Print.constDef c ++ "\n"))
    ++ String.join (p.globals.map (fun g => Print.globalExtern g ++ "\n"))
    ++ String.join (p.ro.map (fun g => Print.roGlobalExtern g ++ "\n"))
    ++ String.intercalate "\n" (p.funs.map Print.funProto)

/-- `Print.impl`'s fixed head: the banner and the header's include. -/
def implHead (name : String) : String :=
  Print.banner s!"{name}_gen.c" ++ s!"#include \"{name}_gen.h\"\n\n"

/-- The rest of `Print.impl`. -/
def implBody (ss : List StructDef) (p : Program) : String :=
  String.join (p.globals.map (fun g => Print.globalExtDef g ++ "\n"))
    ++ String.join (p.ro.map (fun g => Print.roGlobalExtDef g ++ "\n"))
    ++ String.intercalate "\n"
        (p.funs.map (fun fd => s!"// --- {fd.name}\n"
          ++ Print.funDef { structs := ss, globals := Wf.allGlobals p.globals p.ro } fd))

theorem header_eq (name : String) (p : Program) :
    Print.header name p = headerHead name ++ headerBody p := by
  simp only [Print.header, headerHead, headerBody, String.append_assoc]

theorem impl_eq (name : String) (ss : List StructDef) (p : Program) :
    Print.impl name ss p = implHead name ++ implBody ss p := by
  simp only [Print.impl, implHead, implBody, String.append_assoc]

end Parse
end Codegen
