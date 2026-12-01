/-!
# The C subset: syntax

Exactly the C that `alloc.h` uses (docs/DESIGN.md §4). The printer
(`Valloc.C.Print`) turns these terms into the generated section of
`alloc.h`; the semantics (`Valloc.C.Sem`) gives them meaning.

* Integers are `uint32_t` or 64-bit (`size_t`); arithmetic wraps; casts
  are explicit.
* Pointers are `unsigned char*` into a region, plus `NULL`; the control
  structs `tlsf_t` and `pool_t` are reached only through their fields.
* Expressions have no side effects; they may call *expression functions*
  (a function whose body is a single expression). Every other call is a
  statement.
* Statements: declaration, assignment, word store, field store, `if`,
  counted `for`, call. Each function returns one expression at its end.
-/

namespace Valloc.C

inductive W where
  | w32
  | w64
  deriving DecidableEq, Repr

def W.bits : W → Nat
  | .w32 => 32
  | .w64 => 64

/-- C types, for declarations and the printer. -/
inductive Ty where
  | u32
  | u64
  | bytes       -- unsigned char*
  | voidp       -- void*
  | heap        -- tlsf_t*
  | pool        -- pool_t*
  | srcfn       -- tlsf_source_fn
  | void
  deriving DecidableEq, Repr

/-- Fields of `tlsf_t` and `pool_t`. -/
inductive Field where
  | fl_bitmap | sl_bitmap | heads | src | src_ctx | grow_bytes
  | src_alloc | src_free | ctx | free_head | cur | next | chunks | nchunks
  | row_size | row_align | rows
  deriving DecidableEq, Repr

inductive BinOp where
  | add | sub | mul | div | mod | band | bor | bxor | shl | shr
  | lt | le | gt | ge | eq | ne | land | lor
  deriving DecidableEq, Repr

inductive UnOp where
  | bnot | lnot
  deriving DecidableEq, Repr

inductive Exp where
  | var (x : String)
  | lit (w : W) (n : Nat)
  /-- A macro constant of `alloc.h`, printed by name. -/
  | named (name : String) (w : W) (n : Nat)
  | null
  | bin (op : BinOp) (a b : Exp)
  | un (op : UnOp) (a : Exp)
  | cast (w : W) (a : Exp)
  | cond (c a b : Exp)
  /-- `o->f` -/
  | field (o : Exp) (f : Field)
  /-- `o->f[i]` -/
  | elem (o : Exp) (f : Field) (i : Exp)
  /-- `va_ld(p, off)`: a 64-bit integer word. -/
  | ld (p off : Exp)
  /-- `va_ldp(p, off)`: a pointer word. -/
  | ldp (p off : Exp)
  /-- `va_addr_low(p, mask)`: low bits of an address. -/
  | low (p mask : Exp)
  /-- `va_fls(x)`, `va_ffs(x)`: bit scans, `x ≠ 0`. -/
  | fls (a : Exp)
  | ffs (a : Exp)
  /-- `p + e`, `p - e` on byte pointers. -/
  | padd (p e : Exp)
  | psub (p e : Exp)
  /-- A call of an expression function. -/
  | call (f : String) (args : List Exp)
  /-- A pointer cast, printed only: `(T)e`. -/
  | pcast (t : Ty) (a : Exp)
  deriving Repr

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `T x = e;` -/
  | decl (t : Ty) (x : String) (e : Exp)
  /-- `x = e;` -/
  | assign (x : String) (e : Exp)
  /-- `va_st(p, off, v)` (64-bit integer word) -/
  | st (p off v : Exp)
  /-- `va_stp(p, off, v)` (pointer word) -/
  | stp (p off v : Exp)
  /-- `o->f = v;` -/
  | setf (o : Exp) (f : Field) (v : Exp)
  /-- `o->f[i] = v;` -/
  | sete (o : Exp) (f : Field) (i v : Exp)
  | ite (c : Exp) (a b : Stmt)
  /-- `for (T i = 0; i < n; i++) body` with `n` evaluated once and `i` not
  assigned in `body`. -/
  | loop (i : String) (w : W) (n : Exp) (body : Stmt)
  /-- `[T x =] f(args);` for a statement function (`T` absent: assignment). -/
  | call (dst : Option (Option Ty × String)) (f : String) (args : List Exp)
  /-- `[T x =] fp(args);` through a function-pointer value (the region
  source and the chunk source). -/
  | icall (dst : Option (Option Ty × String)) (fp : Exp) (args : List Exp)
  deriving Repr

structure Fn where
  doc    : String := ""
  name   : String
  ret    : Ty
  params : List (Ty × String)
  body   : Stmt
  result : Option Exp
  deriving Repr

/-- A function is an expression function if its body is empty. -/
def Fn.isExpr (f : Fn) : Bool :=
  match f.body with
  | .skip => true
  | _ => false

end Valloc.C
