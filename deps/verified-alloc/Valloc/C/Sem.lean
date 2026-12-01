import Valloc.C.Syntax

/-!
# The C subset: semantics

A total interpreter. Every undefined behaviour of the subset is the result
`ub`: a shift count at or above the width, division by zero, a word access
that is unaligned, outside its region or of the wrong kind, pointer
arithmetic leaving a region, a bit scan of 0, an array index out of range,
a value of the wrong kind, an uninitialised value used. `oof` means the
fuel ran out; the theorems give enough fuel.

Memory is byte-addressed and word-granular: region `r` has a base address
(from the region source) and a length; memory holds a value at each
8-aligned absolute address. Regions are disjoint (the oracle's promise), so
a pointer's region and offset determine its address. The control structs
are objects with fields.

External functions (`Val.ext k`) are answered by `Ext`: the region source
and, for the pool proof, the chunk source. They are the oracle; theorems
state what they assume of it.
-/

namespace Valloc.C

inductive Val where
  | int (w : W) (n : Nat)
  | ptr (r o : Nat)
  | null
  | obj (id : Nat)
  | fn (name : String)
  | ext (k : Nat)
  | undef
  | unit
  deriving DecidableEq, Repr, Inhabited

structure Region where
  base : Nat
  len  : Nat
  deriving DecidableEq, Repr

structure St where
  regions : Nat → Option Region
  nreg    : Nat
  word    : Nat → Val
  obj     : Nat → Field → Nat → Val

inductive Res (α : Type) where
  | ok (a : α)
  | ub
  | oof
  deriving Repr

namespace Res

def bind {α β : Type} : Res α → (α → Res β) → Res β
  | ok a, f => f a
  | ub, _ => ub
  | oof, _ => oof

instance : Monad Res where
  pure := ok
  bind := bind

@[simp] theorem bind_ok {α β : Type} (a : α) (f : α → Res β) : (ok a >>= f) = f a := rfl
@[simp] theorem bind_ub {α β : Type} (f : α → Res β) : ((ub : Res α) >>= f) = ub := rfl
@[simp] theorem bind_oof {α β : Type} (f : α → Res β) : ((oof : Res α) >>= f) = oof := rfl
@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : Res α) = ok a := rfl

end Res

/-- What external functions do: given the state and arguments, a result
and a new state, or `none` (undefined behaviour). -/
abbrev Ext := Nat → St → List Val → Option (Val × St)

abbrev Env := String → Val

def Env.empty : Env := fun _ => .undef

def Env.set (e : Env) (x : String) (v : Val) : Env := fun y => if y = x then v else e y

/-- A program: its functions, by name. -/
abbrev Prog := List Fn

def Prog.find (P : Prog) (f : String) : Option Fn := P.find? (·.name == f)

/-- Sizes of the array fields. -/
def Field.size : Field → Nat
  | .sl_bitmap => 24
  | .heads => 768
  | _ => 1

def mask (w : W) (n : Nat) : Nat := n % 2 ^ w.bits

/-- Index of the lowest set bit (for `x ≠ 0`). -/
def ctz (x : Nat) : Nat :=
  if h : x = 0 then 0 else if x % 2 = 1 then 0 else ctz (x / 2) + 1
termination_by x
decreasing_by omega

def truthy : Val → Res Bool
  | .int _ n => .ok (n != 0)
  | _ => .ub

def boolVal (b : Bool) : Val := .int .w32 (if b then 1 else 0)

namespace St

/-- The absolute address of offset `o` in region `r`. -/
def addr (st : St) (r o : Nat) : Nat :=
  match st.regions r with
  | some R => R.base + o
  | none => 0

def wordOk (st : St) (r o : Nat) : Bool :=
  match st.regions r with
  | some R => (R.base + o) % 8 == 0 && o + 8 ≤ R.len
  | none => false

def write (st : St) (a : Nat) (v : Val) : St :=
  { st with word := fun a' => if a' = a then v else st.word a' }

def setObj (st : St) (id : Nat) (f : Field) (i : Nat) (v : Val) : St :=
  { st with obj := fun id' f' i' => if id' = id ∧ f' = f ∧ i' = i then v else st.obj id' f' i' }

end St

def binop (st : St) (op : BinOp) (a b : Val) : Res Val :=
  match op, a, b with
  | .add, .int w x, .int w' y => if w = w' then .ok (.int w (mask w (x + y))) else .ub
  | .sub, .int w x, .int w' y => if w = w' then .ok (.int w (mask w (x + 2 ^ w.bits - y))) else .ub
  | .mul, .int w x, .int w' y => if w = w' then .ok (.int w (mask w (x * y))) else .ub
  | .div, .int w x, .int w' y => if w = w' ∧ y ≠ 0 then .ok (.int w (x / y)) else .ub
  | .mod, .int w x, .int w' y => if w = w' ∧ y ≠ 0 then .ok (.int w (x % y)) else .ub
  | .band, .int w x, .int w' y => if w = w' then .ok (.int w (x &&& y)) else .ub
  | .bor, .int w x, .int w' y => if w = w' then .ok (.int w (x ||| y)) else .ub
  | .bxor, .int w x, .int w' y => if w = w' then .ok (.int w (x ^^^ y)) else .ub
  | .shl, .int w x, .int _ y => if y < w.bits then .ok (.int w (mask w (x <<< y))) else .ub
  | .shr, .int w x, .int _ y => if y < w.bits then .ok (.int w (x >>> y)) else .ub
  | .lt, .int w x, .int w' y => if w = w' then .ok (boolVal (x < y)) else .ub
  | .le, .int w x, .int w' y => if w = w' then .ok (boolVal (x ≤ y)) else .ub
  | .gt, .int w x, .int w' y => if w = w' then .ok (boolVal (y < x)) else .ub
  | .ge, .int w x, .int w' y => if w = w' then .ok (boolVal (y ≤ x)) else .ub
  | .eq, .int w x, .int w' y => if w = w' then .ok (boolVal (x = y)) else .ub
  | .ne, .int w x, .int w' y => if w = w' then .ok (boolVal (x ≠ y)) else .ub
  -- pointers: equality only, inside regions (never one past the end of
  -- one region against another)
  | .eq, .ptr r o, .ptr r' o' =>
    if r = r' then .ok (boolVal (o = o')) else
      if st.wordOk r o && st.wordOk r' o' then .ok (boolVal false) else .ub
  | .ne, .ptr r o, .ptr r' o' =>
    if r = r' then .ok (boolVal (o ≠ o')) else
      if st.wordOk r o && st.wordOk r' o' then .ok (boolVal true) else .ub
  | .eq, .ptr _ _, .null => .ok (boolVal false)
  | .eq, .null, .ptr _ _ => .ok (boolVal false)
  | .eq, .null, .null => .ok (boolVal true)
  | .ne, .ptr _ _, .null => .ok (boolVal true)
  | .ne, .null, .ptr _ _ => .ok (boolVal true)
  | .ne, .null, .null => .ok (boolVal false)
  | .eq, .fn f, .null => .ok (boolVal false)
  | .eq, .ext _, .null => .ok (boolVal false)
  | .eq, .null, .fn _ => .ok (boolVal false)
  | .ne, .fn f, .null => .ok (boolVal true)
  | .ne, .ext _, .null => .ok (boolVal true)
  | _, _, _ => .ub

def unop (op : UnOp) (a : Val) : Res Val :=
  match op, a with
  | .bnot, .int w x => .ok (.int w (2 ^ w.bits - 1 - x))
  | .lnot, .int _ x => .ok (boolVal (x = 0))
  | _, _ => .ub

/-- A word of memory, of the kind asked for. -/
def load (st : St) (ptrWord : Bool) (p off : Val) : Res Val :=
  match p, off with
  | .ptr r o, .int .w64 k =>
    if st.wordOk r (o + k) then
      match st.word (st.addr r (o + k)), ptrWord with
      | .int .w64 n, false => .ok (.int .w64 n)
      | .ptr r' o', true => .ok (.ptr r' o')
      | .null, true => .ok .null
      | _, _ => .ub
    else .ub
  | _, _ => .ub

def ptrAdd (st : St) (p e : Val) (neg : Bool) : Res Val :=
  match p, e with
  | .ptr r o, .int .w64 k =>
    match st.regions r with
    | some R =>
      if neg then (if k ≤ o then .ok (.ptr r (o - k)) else .ub)
      else (if o + k ≤ R.len then .ok (.ptr r (o + k)) else .ub)
    | none => .ub
  | _, _ => .ub

def bindArgs : List (Ty × String) → List Val → Option Env
  | [], [] => some Env.empty
  | (_, x) :: ps, v :: vs => (bindArgs ps vs).map fun e => e.set x v
  | _, _ => none

mutual

def eval (P : Prog) (fuel : Nat) (st : St) (env : Env) : Exp → Res Val
  | .var x => match env x with
    | .undef => .ub
    | v => .ok v
  | .lit w n => .ok (.int w (mask w n))
  | .named _ w n => .ok (.int w (mask w n))
  | .null => .ok .null
  | .bin .land a b => do
    let x ← eval P fuel st env a
    if (← truthy x) then do
      let y ← eval P fuel st env b
      return boolVal (← truthy y)
    else return boolVal false
  | .bin .lor a b => do
    let x ← eval P fuel st env a
    if (← truthy x) then return boolVal true
    else do
      let y ← eval P fuel st env b
      return boolVal (← truthy y)
  | .bin op a b => do
    let x ← eval P fuel st env a
    let y ← eval P fuel st env b
    binop st op x y
  | .un op a => do unop op (← eval P fuel st env a)
  | .cast w a => do
    match ← eval P fuel st env a with
    | .int _ n => return .int w (mask w n)
    | _ => .ub
  | .cond c a b => do
    if (← truthy (← eval P fuel st env c)) then eval P fuel st env a else eval P fuel st env b
  | .field o f => do
    match ← eval P fuel st env o with
    | .obj id => match st.obj id f 0 with
      | .undef => .ub
      | v => return v
    | _ => .ub
  | .elem o f i => do
    match ← eval P fuel st env o, ← eval P fuel st env i with
    | .obj id, .int _ k =>
      if k < f.size then
        match st.obj id f k with
        | .undef => .ub
        | v => return v
      else .ub
    | _, _ => .ub
  | .ld p off => do load st false (← eval P fuel st env p) (← eval P fuel st env off)
  | .ldp p off => do load st true (← eval P fuel st env p) (← eval P fuel st env off)
  | .low p m => do
    match ← eval P fuel st env p, ← eval P fuel st env m with
    | .ptr r o, .int .w64 k =>
      match st.regions r with
      | some R => return .int .w64 ((R.base + o) &&& k)
      | none => .ub
    | _, _ => .ub
  | .fls a => do
    match ← eval P fuel st env a with
    | .int .w64 n => if n == 0 then .ub else return .int .w32 (Nat.log2 n)
    | _ => .ub
  | .ffs a => do
    match ← eval P fuel st env a with
    | .int .w32 n => if n == 0 then .ub else return .int .w32 (ctz n)
    | _ => .ub
  | .padd p e => do ptrAdd st (← eval P fuel st env p) (← eval P fuel st env e) false
  | .psub p e => do ptrAdd st (← eval P fuel st env p) (← eval P fuel st env e) true
  | .pcast _ a => eval P fuel st env a
  | .call f args => do
    let vs ← evalArgs P fuel st env args
    match hfuel : fuel, P.find f with
    | fuel' + 1, some fn =>
      if fn.isExpr then
        match bindArgs fn.params vs, fn.result with
        | some env', some r => eval P fuel' st env' r
        | _, _ => .ub
      else .ub
    | 0, _ => .oof
    | _, none => .ub
termination_by e => (fuel, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.right; simp_wf; omega) | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; simp only [Exp.fls.sizeOf_spec, Exp.ffs.sizeOf_spec, Exp.pcast.sizeOf_spec]; omega)

def evalArgs (P : Prog) (fuel : Nat) (st : St) (env : Env) : List Exp → Res (List Val)
  | [] => .ok []
  | a :: as => do
    let v ← eval P fuel st env a
    let vs ← evalArgs P fuel st env as
    return v :: vs
termination_by as => (fuel, sizeOf as)
decreasing_by all_goals (apply Prod.Lex.right; simp_wf; omega)

end

/-- Store a word. -/
def store (st : St) (ptrWord : Bool) (p off v : Val) : Res St :=
  match p, off with
  | .ptr r o, .int .w64 k =>
    if st.wordOk r (o + k) then
      match v, ptrWord with
      | .int .w64 _, false => .ok (st.write (st.addr r (o + k)) v)
      | .ptr _ _, true => .ok (st.write (st.addr r (o + k)) v)
      | .null, true => .ok (st.write (st.addr r (o + k)) v)
      | _, _ => .ub
    else .ub
  | _, _ => .ub

def setDst (env : Env) : Option (Option Ty × String) → Val → Env
  | none, _ => env
  | some (_, x), v => env.set x v

mutual

def exec (P : Prog) (X : Ext) (fuel : Nat) (env : Env) (st : St) : Stmt → Res (Env × St)
  | .skip => .ok (env, st)
  | .seq a b => do
    let (env, st) ← exec P X fuel env st a
    exec P X fuel env st b
  | .decl _ x e => do return (env.set x (← eval P fuel st env e), st)
  | .assign x e => do return (env.set x (← eval P fuel st env e), st)
  | .st p off v => do
    return (env, ← store st false (← eval P fuel st env p) (← eval P fuel st env off)
      (← eval P fuel st env v))
  | .stp p off v => do
    return (env, ← store st true (← eval P fuel st env p) (← eval P fuel st env off)
      (← eval P fuel st env v))
  | .setf o f v => do
    match ← eval P fuel st env o, ← eval P fuel st env v with
    | .obj id, x => if f.size = 1 then return (env, st.setObj id f 0 x) else .ub
    | _, _ => .ub
  | .sete o f i v => do
    match ← eval P fuel st env o, ← eval P fuel st env i, ← eval P fuel st env v with
    | .obj id, .int _ k, x => if k < f.size then return (env, st.setObj id f k x) else .ub
    | _, _, _ => .ub
  | .ite c a b => do
    if (← truthy (← eval P fuel st env c)) then exec P X fuel env st a else exec P X fuel env st b
  | .loop i w n body => do
    match ← eval P fuel st env n with
    | .int w' k => if w = w' then execLoop P X fuel i w body k 0 env st else .ub
    | _ => .ub
  | .call dst f args => do
    let vs ← evalArgs P fuel st env args
    let (v, st) ← callStmt P X fuel f vs st
    return (setDst env dst v, st)
  | .icall dst fp args => do
    let vs ← evalArgs P fuel st env args
    match ← eval P fuel st env fp with
    | .fn f => do
      let (v, st) ← callStmt P X fuel f vs st
      return (setDst env dst v, st)
    | .ext k => match X k st vs with
      | some (v, st) => return (setDst env dst v, st)
      | none => .ub
    | _ => .ub
termination_by s => (fuel, sizeOf s, 0)
decreasing_by all_goals first
  | (apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega)
  | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
  | (apply Prod.Lex.left; omega)

/-- Iterations `j, j+1, ..., k-1` of a counted loop. -/
def execLoop (P : Prog) (X : Ext) (fuel : Nat) (i : String) (w : W) (body : Stmt) (k j : Nat)
    (env : Env) (st : St) : Res (Env × St) :=
  if h : j < k then do
    let (env, st) ← exec P X fuel (env.set i (.int w j)) st body
    execLoop P X fuel i w body k (j + 1) env st
  else .ok (env, st)
termination_by (fuel, sizeOf body, k - j + 1)
decreasing_by all_goals first
  | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
  | (apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega)

/-- Call a statement function. -/
def callStmt (P : Prog) (X : Ext) (fuel : Nat) (f : String) (vs : List Val) (st : St) :
    Res (Val × St) :=
  match fuel with
  | 0 => .oof
  | fuel' + 1 =>
    match P.find f with
    | some fn =>
      match bindArgs fn.params vs with
      | some env => do
        let (env, st) ← exec P X fuel' env st fn.body
        match fn.result with
        | some r => return (← eval P fuel' st env r, st)
        | none => return (.unit, st)
      | none => .ub
    | none => .ub
termination_by (fuel, 0, 0)
decreasing_by all_goals (apply Prod.Lex.left; omega)

end

end Valloc.C
