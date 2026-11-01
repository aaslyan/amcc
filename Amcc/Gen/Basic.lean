import Amcc.Dmmeta

/-!
# The schema generator: shared vocabulary

`Amcc/Gen/` turns a whole checked schema into one translation unit: every
field of every ctype is lowered by its reftype's emitter, the way `amc`
dispatches on `dmmeta.reftype`. This module holds what the emitters share:

* **`FieldCtx`** — one indexed field: its owner ctype, its element ctype, and
  the names `amc` gives everything generated for it. The owner is either the
  root (its fields live in the single global `g_<Root>`, and the generated
  functions take no parent, as `amc`'s functions on `_db` take none) or any
  other ctype (the functions take `<Owner> *parent`, `amc`'s `$Parent`).
* **Naming**, `amc`'s: a field added to the owner is `<field>_<x>`; a field
  added to the element is `$xfname_<x>`, where `$xfname` is `<field>` under
  the root and `<owner>_<field>` otherwise, lowercased owner first — which
  is what keeps two lists named `zd_item` on two owners apart on one element
  (`cpp/amc/tclass.cpp`). Functions are `<Owner>_<field>_<Op>`: `amc` relies
  on C++ overloading to tell `zd_item_Insert(FBucket&, …)` from
  `zd_item_Insert(FOwner&, …)`, and C has none.
* **A small statement DSL**, so the emitters read like the C they print.

Generated locals start with `_`, the namespace the checker reserves for them.
-/

namespace Amcc.Gen

open CSubset

/-! ## Expressions and statements -/

def lv (x : Ident) : LVal := .var x
def rv (x : Ident) : Expr := .rd (.var x)
/-- `p->f` -/
def fx (p f : Ident) : LVal := .fld (.deref p) f
/-- the value of `p->f` -/
def rf (p f : Ident) : Expr := .rd (fx p f)
def nul (e : Ident) : Expr := .null (.strct e)
def u32l (n : Nat) : Expr := .lit (.u32 n.toUInt32)
def u64l (n : Nat) : Expr := .lit (.u64 n.toUInt64)
def bl (b : Bool) : Expr := .lit (.bool b)
def eq (a b : Expr) : Expr := .bin .eq a b
def ne (a b : Expr) : Expr := .bin .ne a b
def lt (a b : Expr) : Expr := .bin .lt a b
def le (a b : Expr) : Expr := .bin .le a b
def add (a b : Expr) : Expr := .bin .add a b
def sub (a b : Expr) : Expr := .bin .sub a b
def land (a b : Expr) : Expr := .bin .land a b
def lor (a b : Expr) : Expr := .bin .lor a b
def lnot (a : Expr) : Expr := .un .lnot a
def isNull (x e : Ident) : Expr := eq (rv x) (nul e)
def notNull (x e : Ident) : Expr := ne (rv x) (nul e)

def set (l : LVal) (e : Expr) : Stmt := .assign l e
def blk (ss : List Stmt) : Stmt := Stmt.block ss
def when (c : Expr) (ss : List Stmt) : Stmt := Stmt.when c (blk ss)
def ifte (c : Expr) (a b : List Stmt) : Stmt := .cond c (blk a) (blk b)
def ret (e : Expr) : Stmt := .ret (some e)
def retv : Stmt := .ret none
def call (f : Ident) (args : List Expr) : Stmt := .call none f args
def callTo (x f : Ident) (args : List Expr) : Stmt := .call (some x) f args
/-- `for (i = 0; i < bound && g; ++i) { ss }` — a guarded bounded loop. -/
def loopW (i : Ident) (bound : Index) (g : Expr) (ss : List Stmt) : Stmt := .forW i bound g (blk ss)
/-- The largest `u32` loop bound: a walk that stops by its guard. -/
def maxIt : Index := .lit 4294967295

/-! ## Locals -/

def ptrT (e : Ident) : ValTy := .ptr (.strct e)
def ptrL (x e : Ident) : LocalDef := { name := x, ty := ptrT e, init := nul e }
def u32L (x : Ident) : LocalDef := LocalDef.zeroed x .u32
def u64L (x : Ident) : LocalDef := LocalDef.zeroed x .u64
def boolL (x : Ident) : LocalDef := LocalDef.zeroed x .bool

/-! ## Whether a body names a variable -/

def lvalMentions (x : Ident) : LVal → Bool
  | .var y | .deref y => y == x
  | .glob _ => false
  | .fld l _ => lvalMentions x l
  | .idx l i => lvalMentions x l || (match i with | .var y => y == x | .lit _ => false)

def exprMentions (x : Ident) : Expr → Bool
  | .lit _ | .null _ => false
  | .rd l | .addr l => lvalMentions x l
  | .un _ a | .cast _ a => exprMentions x a
  | .bin _ a b => exprMentions x a || exprMentions x b
  | .cond c a b => exprMentions x c || exprMentions x a || exprMentions x b
  | .spanOf l o n => lvalMentions x l || exprMentions x o || exprMentions x n
  | .spanLen a => exprMentions x a
  | .spanAt a i => exprMentions x a || exprMentions x i
  | .spanSub a o n => exprMentions x a || exprMentions x o || exprMentions x n

def stmtMentions (x : Ident) : Stmt → Bool
  | .skip | .trap _ => false
  | .assign l e => lvalMentions x l || exprMentions x e
  | .seq a b => stmtMentions x a || stmtMentions x b
  | .cond c a b => exprMentions x c || stmtMentions x a || stmtMentions x b
  | .forN y b body => y == x || (match b with | .var z => z == x | .lit _ => false) || stmtMentions x body
  | .forW y b g body => y == x || (match b with | .var z => z == x | .lit _ => false)
      || exprMentions x g || stmtMentions x body
  | .call d _ args | .host d _ args => d == some x || args.any (exprMentions x)
  | .ret e => match e with | some e => exprMentions x e | none => false
  | .alloc y _ n => y == x || (match n with | some (.var z) => z == x | _ => false)
  | .free y _ => y == x

/-! ## One indexed field -/

/-- The largest heap array a generated program may hold, in elements: the
type bound of every heap array (the evaluator checks each subscript against
the block's actual length). -/
def heapBound : Nat := 2147483648

/-- One field and everything named after it. -/
structure FieldCtx where
  /-- The owner ctype's C name. -/
  owner : Ident
  /-- The element ctype's C name. -/
  elem  : Ident
  /-- The field's C name. -/
  fld   : Ident
  /-- `some g` when the owner is the root, whose instance is the global `g`. -/
  glob  : Option Ident
  /-- `amc`'s `$xfname`, the prefix of the fields added to the element:
  `<field>` under the root, `<owner>_<field>` (owner lowercased) otherwise
  (`xfnameOf`). Computed once, when the field is resolved, so that a
  schema's Lean file holds it as a literal and `decide` can compare names
  (`String.map` does not reduce in the kernel). -/
  xf    : String
  deriving Repr, Inhabited, DecidableEq

namespace FieldCtx

variable (c : FieldCtx)

def lower (s : String) : String := String.map Char.toLower s

/-- A generated function: `<Owner>_<field>_<op>`. -/
def fn (op : String) : Ident := s!"{c.owner}_{c.fld}_{op}"
/-- A field added to the owner. -/
def pfN (x : String) : Ident := s!"{c.fld}_{x}"
/-- `amc`'s `$xfname`. -/
def xfname : String := c.xf
/-- A field added to the element. -/
def xfN (x : String) : Ident := s!"{c.xfname}_{x}"
/-- The owner's field `x`: always `parent->x`. Under the root, `parent` is a
local initialised to `&g_Root` (`parentL`), so a body reads and writes its
owner one way whatever the owner is — a global, a row, or an element of an
inline array inside either — and is proved once. -/
def pf (x : String) : LVal := fx "parent" (c.pfN x)
def rpf (x : String) : Expr := .rd (c.pf x)
/-- The parent parameter, if any. -/
def params : List (Ident × ValTy) := match c.glob with
  | some _ => []
  | none   => [("parent", ptrT c.owner)]
/-- Under the root, the local `parent = &g_Root`. -/
def parentL : List LocalDef := match c.glob with
  | some g => [{ name := "parent", ty := ptrT c.owner, init := .addr (.glob g) }]
  | none   => []

/-- The parent argument, if any, when calling another function of the field. -/
def args : List Expr := match c.glob with
  | some _ => []
  | none   => [rv "parent"]
/-- The element pointer type. -/
def eT : ValTy := ptrT c.elem
def enul : Expr := nul c.elem

/-- A function with the parent parameter first. -/
def fnP (op : String) (ps : List (Ident × ValTy)) (r : Option ValTy) (ls : List LocalDef)
    (body : List Stmt) : FunDef :=
  { name := c.fn op, params := c.params ++ ps, ret := r
  , locals := (if stmtMentions "parent" (blk body) then c.parentL else []) ++ ls, body := blk body }
/-- A function on the element alone (`amc`'s `$xfname_Next(row)`). -/
def fnR (op : String) (ps : List (Ident × ValTy)) (r : Option ValTy) (ls : List LocalDef)
    (body : List Stmt) : FunDef :=
  { name := c.fn op, params := ps, ret := r, locals := ls, body := blk body }

end FieldCtx

/-- What one reftype contributes for one field. -/
structure Emit where
  /-- Fields added to the owner struct. -/
  ownerFields : List (Ident × Ty) := []
  /-- Fields added to the element struct. -/
  elemFields  : List (Ident × Ty) := []
  /-- Structs of the field's own (the open `Thash`'s slot), declared first. -/
  structs     : List StructDef := []
  funs        : List FunDef := []

/-! ## Scalars -/

/-- A literal of a scalar type. -/
def litOf : ScalarTy → Nat → Expr
  | .u8, n   => .lit (.u8 n.toUInt8)
  | .u32, n  => .lit (.u32 n.toUInt32)
  | .u64, n  => .lit (.u64 n.toUInt64)
  | .bool, n => .lit (.bool (n != 0))

/-- The zero of a field type, as statements assigning it at `l` (scalars and
pointers; structs field by field; inline arrays element by element, unrolled
— every inline array has a fixed bound), at most `n` types deep. A row taken
off a free list is cleared this way, so nothing of what it held before
survives, inline arrays included (`amc`'s `Alloc` runs the constructor). -/
def zeroAtF (structs : List StructDef) : Nat → LVal → Ty → List Stmt
  | 0, _, _ => []
  | _ + 1, l, .scalar t => [set l (litOf t 0)]
  | _ + 1, l, .ptr (.strct e) => [set l (nul e)]
  | _ + 1, l, .ptr t => [set l (.null t)]
  | n + 1, l, .strct s => match structs.find? (fun d => d.name == s) with
    | some d => d.fields.flatMap (fun (f, t) => zeroAtF structs n (.fld l f) t)
    | none => []
  | n + 1, l, .arr t k => (List.range k).flatMap (fun i => zeroAtF structs n (.idx l (.lit i)) t)
  -- Not a storage type.
  | _ + 1, _, .span => []

/-- The zero of a field type at `l`. A struct nests no deeper than there are
structs (C has no struct containing itself by value), and each level is at
most a struct and an array, so this depth is enough; it is a bound rather
than `partial` recursion so that proofs can see the statements. -/
def zeroAt (structs : List StructDef) (l : LVal) (t : Ty) : List Stmt :=
  zeroAtF structs (2 * structs.length + 2) l t

/-- Copy a value of type `t` from `src` to `dst`, scalar by scalar (inline
arrays element by element, unrolled), at most `n` types deep. -/
def copyAtF (structs : List StructDef) : Nat → LVal → LVal → Ty → List Stmt
  | 0, _, _, _ => []
  | _ + 1, dst, src, .scalar _ | _ + 1, dst, src, .ptr _ => [set dst (.rd src)]
  | n + 1, dst, src, .strct s => match structs.find? (fun d => d.name == s) with
    | some d => d.fields.flatMap (fun (f, t) => copyAtF structs n (.fld dst f) (.fld src f) t)
    | none => []
  | n + 1, dst, src, .arr t k =>
    (List.range k).flatMap (fun i => copyAtF structs n (.idx dst (.lit i)) (.idx src (.lit i)) t)
  | _ + 1, _, _, .span => []

/-- Copy a value of type `t` from `src` to `dst` (`zeroAt`'s depth bound). -/
def copyAt (structs : List StructDef) (dst src : LVal) (t : Ty) : List Stmt :=
  copyAtF structs (2 * structs.length + 2) dst src t

end Amcc.Gen
