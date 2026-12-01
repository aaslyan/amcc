import Valloc.C.Syntax

/-!
# Printing the C

Turns the Lean terms of `alloc.h`'s functions into C text. The generated
section of `alloc.h` (between `BEGIN GENERATED` and `END GENERATED`) is the
output of `printProg`; `scripts/check.sh` fails if they differ.

Binary operands that are themselves operators are parenthesised, so the
text never relies on C's precedence table.
-/

namespace Valloc.C

def Ty.c : Ty → String
  | .u32 => "uint32_t"
  | .u64 => "size_t"
  | .bytes => "unsigned char*"
  | .voidp => "void*"
  | .heap => "tlsf_t*"
  | .pool => "pool_t*"
  | .srcfn => "tlsf_source_fn"
  | .void => "void"

def W.c : W → String
  | .w32 => "uint32_t"
  | .w64 => "size_t"

def Field.c : Field → String
  | .fl_bitmap => "fl_bitmap" | .sl_bitmap => "sl_bitmap" | .heads => "heads"
  | .src => "src" | .src_ctx => "src_ctx" | .grow_bytes => "grow_bytes"
  | .src_alloc => "src.alloc" | .src_free => "src.free" | .ctx => "src.ctx"
  | .free_head => "free_head" | .cur => "cur" | .next => "next" | .chunks => "chunks"
  | .nchunks => "nchunks" | .row_size => "row_size"
  | .row_align => "row_align" | .rows => "rows"

def BinOp.c : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .band => "&" | .bor => "|" | .bxor => "^" | .shl => "<<" | .shr => ">>"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .land => "&&" | .lor => "||"

def litC : W → Nat → String
  | .w32, n => s!"{n}u"
  | .w64, n => s!"{n}ul"

mutual

partial def Exp.c : Exp → String
  | .var x => x
  | .lit w n => litC w n
  | .named x _ _ => x
  | .null => "NULL"
  | .bin op a b => s!"{a.cArg} {op.c} {b.cArg}"
  | .un .bnot a => s!"~{a.cArg}"
  | .un .lnot a => s!"!{a.cArg}"
  | .cast w a => s!"({w.c}){a.cArg}"
  | .cond c a b => s!"{c.cArg} ? {a.cArg} : {b.cArg}"
  | .field o f => s!"{o.c}->{f.c}"
  | .elem o f i => s!"{o.c}->{f.c}[{i.c}]"
  | .ld p o => s!"va_ld({p.c}, {o.c})"
  | .ldp p o => s!"va_ldp({p.c}, {o.c})"
  | .low p m => s!"va_addr_low({p.c}, {m.c})"
  | .fls a => s!"va_fls({a.c})"
  | .ffs a => s!"va_ffs({a.c})"
  | .padd p e => s!"{p.cArg} + {e.cArg}"
  | .psub p e => s!"{p.cArg} - {e.cArg}"
  | .call f args => s!"{f}({", ".intercalate (args.map Exp.c)})"
  | .pcast t a => s!"({t.c}){a.cArg}"

/-- An operand: parenthesised if it is an operator application. -/
partial def Exp.cArg (e : Exp) : String :=
  match e with
  | .bin .. | .cond .. | .padd .. | .psub .. => s!"({e.c})"
  | _ => e.c

end

/-- A condition: no outer parentheses needed. -/
def Exp.cCond (e : Exp) : String := e.c

def indent (n : Nat) : String := "".pushn ' ' (4 * n)

def dstC : Option (Option Ty × String) → String
  | none => ""
  | some (some t, x) => s!"{t.c} {x} = "
  | some (none, x) => s!"{x} = "

partial def Stmt.lines (d : Nat) : Stmt → List String
  | .skip => []
  | .seq a b => a.lines d ++ b.lines d
  | .decl t x e => [s!"{indent d}{t.c} {x} = {e.c};"]
  | .assign x e => [s!"{indent d}{x} = {e.c};"]
  | .st p o v => [s!"{indent d}va_st({p.c}, {o.c}, {v.c});"]
  | .stp p o v => [s!"{indent d}va_stp({p.c}, {o.c}, {v.c});"]
  | .setf o f v => [s!"{indent d}{o.c}->{f.c} = {v.c};"]
  | .sete o f i v => [s!"{indent d}{o.c}->{f.c}[{i.c}] = {v.c};"]
  | .ite c a .skip =>
    [s!"{indent d}if ({c.cCond}) " ++ "{"] ++ a.lines (d + 1) ++ [indent d ++ "}"]
  | .ite c a b@(.ite ..) =>
    [s!"{indent d}if ({c.cCond}) " ++ "{"] ++ a.lines (d + 1) ++
      (match b.lines d with
       | first :: rest => (indent d ++ "} else " ++ first.trimLeft) :: rest
       | [] => [indent d ++ "}"])
  | .ite c a b =>
    [s!"{indent d}if ({c.cCond}) " ++ "{"] ++ a.lines (d + 1) ++ [indent d ++ "} else {"] ++
      b.lines (d + 1) ++ [indent d ++ "}"]
  | .loop i w n body =>
    [s!"{indent d}for ({w.c} {i} = {litC w 0}; {i} < {n.c}; {i}++) " ++ "{"] ++ body.lines (d + 1) ++
      [indent d ++ "}"]
  | .call dst f args => [s!"{indent d}{dstC dst}{f}({", ".intercalate (args.map Exp.c)});"]
  | .icall dst fp args => [s!"{indent d}{dstC dst}{fp.c}({", ".intercalate (args.map Exp.c)});"]

def Fn.lines (f : Fn) : List String :=
  let params := if f.params.isEmpty then "void" else
    ", ".intercalate (f.params.map fun (t, x) => s!"{t.c} {x}")
  let doc := if f.doc.isEmpty then [] else
    let ls := f.doc.splitOn "\n"
    match ls with
    | [l] => [s!"/* {l} */"]
    | l :: rest => (s!"/* {l}") :: (rest.map (" * " ++ ·)) ++ [" */"]
    | [] => []
  let ret := match f.result with
    | some e => [s!"{indent 1}return {e.c};"]
    | none => []
  doc ++ [s!"static inline {f.ret.c} {f.name}({params})", "{"] ++ f.body.lines 1 ++ ret ++ ["}"]

/-- A section header comment. -/
def banner (title : String) : List String :=
  ["/* ------------------------------------------------------------------------",
   s!" * {title}",
   " * ------------------------------------------------------------------------ */"]

/-- Print a program given as sections of functions. -/
def printSections (secs : List (String × List Fn)) : String :=
  let parts := secs.map fun (title, fs) =>
    "\n".intercalate (banner title ++ [""] ++
      (fs.map fun f => "\n".intercalate f.lines).intersperse "")
  "\n\n".intercalate parts ++ "\n"

end Valloc.C
