import Amcc.Containers.Basic
import Amcc.Logic.Loop

/-!
# `Rbtree`: the red-black tree, as a functional model

The tree half of the generated `Rbtree` (`Amcc/Gen/Rbtree.lean`): rotations,
`place`, `ins_fix`, `transplant`, `min`, `del_fix`, `tree_remove` and the
lower-bound walk behind `FirstGe` and `Find`, as functions over an abstract
node heap, with the algorithmic proofs. `Amcc/Gen/RbtreeC.lean` proves that
AMCC's evaluator, run on the generated functions, computes them.

Ported from `Containers/OrdList/Tree.lean` (itself the multi-asset
exchange's `Store/C/Tree.lean`). What changed in the port:
* **equal keys**: `Sorted` is `≤`, not `<`. `place` already sent an equal key
  right, so a new row goes after the rows with its key (`placeF_shape`:
  keys of `pre` `≤`, of `post` `>`), and the hypothesis that the key is
  fresh is gone. Rotations, removal and the fix-ups never looked at keys.
* **lookup**: the exact-match `find` is replaced by the lower-bound walk
  (`lbF`, `lbF_eq`): the first node whose key is at least `k`. With equal
  keys an exact-match walk may stop at any of them; the lower bound is the
  first, and `find_eq_of_lb` makes `Find` from it.

## The node heap

The five tree fields of a row (`key`, `left`, `right`, `parent`, `red`) are
projected into a `Node α`; a heap is `Heap α`: `nodes : α → Option (Node α)`
(`none`: the pointer does not resolve), the tree's `root` and its size `cnt`
(the global `*_n`, read for the loop bound and never written by a tree
function). The same model serves the side trees (`α` = level rows, key =
price, fields `t_*`) and the index (`α` = order rows, key = id, fields
`h_*`): the C program is one generic `Tree` instantiated twice, and so is the
abstraction. A pointer is `Option α` (`none` = `NULL`).

## Faithfulness

Every model function mirrors its C function statement by statement: a field
load `x = y->f` is `H.rd y f`, a store `y->f = v` is `H.wr y f v`, the root
global is `H.root`/`H.setRoot`, `if`/`when` are `if` on the same condition,
and `forN i (cnt + 1) body` with early `return` is `loopN body fin (cnt + 1)`
(`fin` = the statements after the loop). Each model function lives in
`Option`: `none` is exactly a C trap (dereferencing `NULL` or a row that does
not resolve); the theorems below prove the model never returns `none` under
`Shape`. Locals that are dead across loop iterations are not carried in the
loop state. Where C writes `ifte c A [when d B, rest]` the model may write the
equivalent `if c then A else if d then (B; rest) else rest` with `rest` a
shared helper (`insFixFinish`, `delFixEnd`, `removeTwo`, `removeTail`).

`del_fix` is modelled **with the null guards** (the exchange's option A):
`when (w == NULL) return x` right after the first load `w = xp->far` and right
after the red-sibling block (`delFixHand`, `delFixGuard`), as the exchange had them in
`gen/DataLayer.lean`. The third load (after the rotation at `w`) needs
no guard: its result is the old near nephew, proved non-null.

## Shape

`Shape H xs`: the heap holds a binary tree `t : Bt α` hanging from `H.root`,
with parent pointers consistent (`Rep`), whose in-order list is `xs`, with no
node twice and keys non-decreasing along `xs`. Colours are not part of
`Shape`: correctness does not depend on them (red-black balance is a
performance property only, once `del_fix` is guarded).

## Main theorems

All are proved, with no hypotheses beyond the stated ones (axiom audit:
`scripts/statements.sh`). `Frame H H' xs`: `H'` differs from `H` only on the
nodes `xs`, keeps every key and `cnt`. `IsTree H t`: the heap holds the
abstract tree `t` (`Shape H xs = ∃ t, IsTree H t ∧ t.toList = xs`).

* `rotF_spec d : IsTree H (c.fill (mk d A x (mk d B y C))) →
    ∃ H', rotF d H (some x) = some H' ∧ IsTree H' (c.fill (mk d (mk d A x B) y C)) ∧ …`
  — a rotation at `x` (its `!d`-hand child `y` exists) rebuilds the tree in
  place with the same in-order list; nothing outside it changes.
* `placeF_shape ws : Shape H xs → H.nodes x = some nx → x ∉ xs →
    xs.length ≤ H.cnt →
    ∃ H' nb, placeF ws H (some x) = some (H', nb) ∧ ∃ pre post, xs = pre ++ post ∧
      Shape H' (pre ++ x :: post) ∧ (keys of pre ≤ nx.key < keys of post) ∧
      nb = (if ws then post.head? else pre.getLast?) ∧ Frame H H' (x :: xs)`
  — `place` links the fresh node at its sorted position and returns its
  in-order successor (`ws`) or predecessor, within `cnt + 1` iterations.
* `insFixF_shape : Shape H xs → z ∈ xs → ∃ H', insFixF H (some z) = some H' ∧
    Shape H' xs ∧ Frame H H' xs` (any fuel).
* `insertF_shape ws` — the whole insert of `Tree.insertStmts` (`place`;
  `ins_fix`; root black), with the conclusion of `placeF_shape`.
* `transplantF_spec`, `minF_spec`, `lbF_eq : Shape H xs → xs.length ≤ H.cnt →
    lbF H k = some (xs.find? (Ge H k))`.
* `delFixF_shape : Shape H xs → OptMem x xs → OptMem xp xs →
    ∃ H' r, delFixF H x xp = some (H', r) ∧ Shape H' xs ∧ OptMem r xs ∧ Frame H H' xs`
  — the guarded fix-up (any fuel); `OptMem p xs`: `p` is `NULL` or in `xs`.
* `treeRemoveF_shape : Shape H xs → z ∈ xs → xs.length ≤ H.cnt →
    ∃ H', treeRemoveF H (some z) = some H' ∧ Shape H' (xs.erase z) ∧ Frame H H' xs ∧
      (z's left, right, parent are NULL)`.
* `Bt.depth_le_size` — no walk visits more nodes than the tree has, so the
  bound `cnt + 1` always suffices (`loopN_bound`, `loopN_measure`).

Totality (`= some _`) in each theorem is the absence of traps: every pointer
the C code dereferences is non-`NULL` and resolves. The sides
(`Side.lean`) build on these (the order index is a hash since 6b: `Hash.lean`).

## For level (i)

Each `…F` is a straight transcription of its `FunDef`; the loop bodies are
`placeBody`, `insFixBody`, `minBody`, `delFixBody`, `lbBody`, run by
`loopN body fin (cnt + 1)`. Shared blocks are factored as functions, in the
order the C runs them: `relinkF` (the parent-slot update of `rot` and
`transplant`), `insFixHand`/`insFixFinish`, `delFixHand`/`delFixGuard`/
`delFixRest`/`delFixEnd`, `removeTwo`/`removeTail`. `Heap.redOf` is
`Tree.redOf`'s `b = false; if (x) b = x->red`, also used for `ured` in
`ins_fix`. A model `rd`/`wr` on `none` or an unresolved row is `none`,
exactly where `callFun` traps.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Rbtree.Tree

open Amcc.Containers (upd upd_same upd_other)
open Amcc.Exec (Ctl loopN loopN_inv loopN_measure loopN_bound)

variable {α : Type} [DecidableEq α]

/-! ## The node heap -/

/-- A link field. -/
inductive Fld where
  | left
  | right
  | parent
  deriving DecidableEq, Repr

/-- The tree fields of a row. -/
structure Node (α : Type) where
  key : Nat
  left : Option α
  right : Option α
  parent : Option α
  red : Bool

namespace Node

def get (n : Node α) : Fld → Option α
  | .left => n.left
  | .right => n.right
  | .parent => n.parent

def set (n : Node α) : Fld → Option α → Node α
  | .left, v => { n with left := v }
  | .right, v => { n with right := v }
  | .parent, v => { n with parent := v }

@[simp] theorem get_left (n : Node α) : n.get .left = n.left := rfl
@[simp] theorem get_right (n : Node α) : n.get .right = n.right := rfl
@[simp] theorem get_parent (n : Node α) : n.get .parent = n.parent := rfl
@[simp] theorem set_left (n : Node α) v : n.set .left v = { n with left := v } := rfl
@[simp] theorem set_right (n : Node α) v : n.set .right v = { n with right := v } := rfl
@[simp] theorem set_parent (n : Node α) v : n.set .parent v = { n with parent := v } := rfl

end Node

/-- The child field of hand `d` (`true`: left), as `Tree.kid` in C. -/
def kid : Bool → Fld
  | true => .left
  | false => .right

@[simp] theorem kid_true : kid true = .left := rfl
@[simp] theorem kid_false : kid false = .right := rfl

/-- The tree's projection of memory: rows, root, size. -/
structure Heap (α : Type) where
  nodes : α → Option (Node α)
  root : Option α
  cnt : Nat

namespace Heap

/-- The row a pointer resolves to (`none`: `NULL` or unresolved). -/
def node (H : Heap α) : Option α → Option (Node α)
  | none => none
  | some a => H.nodes a

/-- `p->f`. -/
def rd (H : Heap α) (p : Option α) (f : Fld) : Option (Option α) := (H.node p).map (·.get f)
/-- `p->red`. -/
def rdRed (H : Heap α) (p : Option α) : Option Bool := (H.node p).map (·.red)
/-- `p->key`. -/
def rdKey (H : Heap α) (p : Option α) : Option Nat := (H.node p).map (·.key)

/-- Rewrite the row at `p` (trap on `NULL` or unresolved). -/
def modify (H : Heap α) (p : Option α) (g : Node α → Node α) : Option (Heap α) :=
  match p with
  | none => none
  | some a =>
    match H.nodes a with
    | none => none
    | some n => some { H with nodes := upd H.nodes a (some (g n)) }

/-- `p->f = v`. -/
def wr (H : Heap α) (p : Option α) (f : Fld) (v : Option α) : Option (Heap α) :=
  H.modify p (·.set f v)
/-- `p->red = b`. -/
def wrRed (H : Heap α) (p : Option α) (b : Bool) : Option (Heap α) :=
  H.modify p (fun n => { n with red := b })
/-- `root = v`. -/
def setRoot (H : Heap α) (v : Option α) : Heap α := { H with root := v }

/-- `b = (x != NULL && x->red)` (`Tree.redOf`). -/
def redOf (H : Heap α) (x : Option α) : Option Bool :=
  if x = none then pure false else H.rdRed x

end Heap

/-! ## Loops

`forN i bound body`, leaving the function by `return` from the body, then
running the statements after the loop. -/

/-! ## The model of the C functions -/

/-- The block shared by `rot` and `transplant`: the parent `p` of `u` (or the
root, when `p` is `NULL`) now points at `v`:
`if (p == NULL) root = v; else { pl = p->left; if (pl == u) p->left = v; else p->right = v; }` -/
def relinkF (H : Heap α) (p u v : Option α) : Option (Heap α) :=
  if p = none then pure (H.setRoot v) else do
    let pl ← H.rd p .left
    if pl = u then H.wr p .left v else H.wr p .right v

/-- `rot_left` (`d = true`) / `rot_right` (`d = false`) at `x`
(`Tree.rotFn d`): `up` = `kid !d`, `dn` = `kid d`. -/
def rotF (d : Bool) (H : Heap α) (x : Option α) : Option (Heap α) := do
  let y ← H.rd x (kid !d)
  let b ← H.rd y (kid d)
  let H ← H.wr x (kid !d) b
  let H ← if b ≠ none then H.wr b .parent x else pure H
  let p ← H.rd x .parent
  let H ← H.wr y .parent p
  let H ← relinkF H p x y
  let H ← H.wr y (kid d) x
  H.wr x .parent y

/-- The red-uncle-free tail of one `ins_fix` hand: recolour, rotate `gp`,
`return`. -/
def insFixFinish (d : Bool) (H : Heap α) (p gp : Option α) :
    Option (Ctl (Heap α × Option α) (Heap α)) := do
  let H ← H.wrRed p false
  let H ← H.wrRed gp true
  let H ← rotF (!d) H gp
  pure (.ret H)

/-- One hand of the insert fix-up, `p` the `d`-hand child of `gp`
(`Tree.insFixHand`). -/
def insFixHand (d : Bool) (H : Heap α) (z p gp : Option α) :
    Option (Ctl (Heap α × Option α) (Heap α)) := do
  let u ← H.rd gp (kid !d)
  let ured ← H.redOf u
  if ured then do
    let H ← H.wrRed p false
    let H ← H.wrRed u false
    let H ← H.wrRed gp true
    pure (.next (H, gp))
  else do
    let pk ← H.rd p (kid !d)
    if z = pk then do
      -- z = p; rot(d, z); p = z->parent
      let H ← rotF d H p
      let p' ← H.rd p .parent
      insFixFinish d H p' gp
    else insFixFinish d H p gp

/-- One iteration of `ins_fix` on the state `(heap, z)`. -/
def insFixBody : Heap α × Option α → Option (Ctl (Heap α × Option α) (Heap α))
  | (H, z) => do
    let p ← H.rd z .parent
    if p = none then pure (.ret H) else do
    let pr ← H.rdRed p
    if !pr then pure (.ret H) else do
    let gp ← H.rd p .parent
    if gp = none then pure (.ret H) else do
    let gl ← H.rd gp .left
    if p = gl then insFixHand true H z p gp else insFixHand false H z p gp

/-- `ins_fix(z)`. -/
def insFixF (H : Heap α) (z : Option α) : Option (Heap α) :=
  loopN insFixBody (fun s => some s.1) (H.cnt + 1) (H, z)

/-- One iteration of `place`'s descent; the state is `(heap, cur, nb)`. -/
def placeBody (ws : Bool) (x : Option α) :
    Heap α × Option α × Option α →
      Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α))
  | (H, cur, nb) => do
    let kx ← H.rdKey x
    let kc ← H.rdKey cur
    if kx < kc then do
      let nb := if ws then cur else nb
      let nx ← H.rd cur .left
      if nx = none then do
        let H ← H.wr cur .left x
        let H ← H.wr x .parent cur
        pure (.ret (H, nb))
      else pure (.next (H, nx, nb))
    else do
      let nb := if ws then nb else cur
      let nx ← H.rd cur .right
      if nx = none then do
        let H ← H.wr cur .right x
        let H ← H.wr x .parent cur
        pure (.ret (H, nb))
      else pure (.next (H, nx, nb))

/-- `place(x)`: link `x` as a red leaf, return its in-order successor
(`ws`) or predecessor (`Tree.placeFn ws`). -/
def placeF (ws : Bool) (H : Heap α) (x : Option α) : Option (Heap α × Option α) := do
  let H ← H.wr x .left none
  let H ← H.wr x .right none
  let H ← H.wr x .parent none
  let H ← H.wrRed x true
  let cur := H.root
  if cur = none then pure (H.setRoot x, none)
  else loopN (placeBody ws x) (fun s => some (s.1, s.2.2)) (H.cnt + 1) (H, cur, none)

/-- `transplant(u, v)`. -/
def transplantF (H : Heap α) (u v : Option α) : Option (Heap α) := do
  let p ← H.rd u .parent
  let H ← relinkF H p u v
  if v ≠ none then H.wr v .parent p else pure H

/-- One iteration of `min`. -/
def minBody (H : Heap α) (cur : Option α) : Option (Ctl (Option α) (Option α)) := do
  let nx ← H.rd cur .left
  if nx = none then pure (.ret cur) else pure (.next nx)

/-- `min(x)`. -/
def minF (H : Heap α) (x : Option α) : Option (Option α) :=
  loopN (minBody H) (fun cur => some cur) (H.cnt + 1) x

/-- The common end of the second `del_fix` case: recolour, rotate `xp`,
return the root. -/
def delFixEnd (d : Bool) (H : Heap α) (xp w wf : Option α) :
    Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α)) := do
  let xpr ← H.rdRed xp
  let H ← H.wrRed w xpr
  let H ← H.wrRed xp false
  let H ← if wf ≠ none then H.wrRed wf false else pure H
  let H ← rotF d H xp
  pure (.ret (H, H.root))

/-- `del_fix`'s hand after the sibling `w` is known non-null. -/
def delFixRest (d : Bool) (H : Heap α) (xp w : Option α) :
    Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α)) := do
  let wn ← H.rd w (kid d)
  let wf ← H.rd w (kid !d)
  let wnr ← H.redOf wn
  let wfr ← H.redOf wf
  if !wnr && !wfr then do
    let H ← H.wrRed w true
    let x' := xp
    let xp' ← H.rd x' .parent
    pure (.next (H, x', xp'))
  else if !wfr then do
    let H ← H.wrRed wn false
    let H ← H.wrRed w true
    let H ← rotF (!d) H w
    let w ← H.rd xp (kid !d)
    let wf ← H.rd w (kid !d)
    delFixEnd d H xp w wf
  else delFixEnd d H xp w wf

/-- The second guard of `del_fix` :
`when (w == NULL) return x`, then the rest of the hand. -/
def delFixGuard (d : Bool) (H : Heap α) (x xp w : Option α) :
    Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α)) :=
  if w = none then pure (.ret (H, x)) else delFixRest d H xp w

/-- One hand of `del_fix`, `x` the `d`-hand child of `xp`, with the two null
guards on the sibling : one right after the first load of `w`, one
after the red-sibling block. -/
def delFixHand (d : Bool) (H : Heap α) (x xp : Option α) :
    Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α)) := do
  let w ← H.rd xp (kid !d)
  if w = none then pure (.ret (H, x)) else do
  let wr ← H.rdRed w
  if wr then do
    let H ← H.wrRed w false
    let H ← H.wrRed xp true
    let H ← rotF d H xp
    let w ← H.rd xp (kid !d)
    delFixGuard d H x xp w
  else delFixGuard d H x xp w

/-- One iteration of `del_fix` on `(heap, x, xp)`. -/
def delFixBody : Heap α × Option α × Option α →
    Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α))
  | (H, x, xp) =>
    if xp = none then pure (.ret (H, x)) else do
    let xr ← H.redOf x
    if xr then pure (.ret (H, x)) else do
    let xl ← H.rd xp .left
    if x = xl then delFixHand true H x xp else delFixHand false H x xp

/-- `del_fix(x, xp)`: the heap and the node to paint black. -/
def delFixF (H : Heap α) (x xp : Option α) : Option (Heap α × Option α) :=
  loopN delFixBody (fun s => some (s.1, s.2.1)) (H.cnt + 1) (H, x, xp)

/-- The end of `tree_remove`: the fix-up when a black node left, then `z`'s
links cleared. -/
def removeTail (H : Heap α) (z x xp : Option α) (yred : Bool) : Option (Heap α) := do
  let H ← if !yred then do
      let r ← delFixF H x xp
      if r.2 ≠ none then r.1.wrRed r.2 false else pure r.1
    else pure H
  let H ← H.wr z .left none
  let H ← H.wr z .right none
  let H ← H.wr z .parent none
  H.wrRed z false

/-- `y` (the successor) takes `z`'s place. -/
def removeTwo (H : Heap α) (z zl y x xp : Option α) (yred : Bool) : Option (Heap α) := do
  let H ← transplantF H z y
  let H ← H.wr y .left zl
  let H ← H.wr zl .parent y
  let zred ← H.rdRed z
  let H ← H.wrRed y zred
  removeTail H z x xp yred

/-- `tree_remove(z)`. -/
def treeRemoveF (H : Heap α) (z : Option α) : Option (Heap α) := do
  let y := z
  let yred ← H.rdRed y
  let zl ← H.rd z .left
  let zr ← H.rd z .right
  if zl = none then do
    let x := zr
    let xp ← H.rd z .parent
    let H ← transplantF H z zr
    removeTail H z x xp yred
  else if zr = none then do
    let x := zl
    let xp ← H.rd z .parent
    let H ← transplantF H z zl
    removeTail H z x xp yred
  else do
    let y ← minF H zr
    let yred ← H.rdRed y
    let x ← H.rd y .right
    let yp ← H.rd y .parent
    if yp = z then removeTwo H z zl y x y yred
    else do
      let H ← transplantF H y x
      let H ← H.wr y .right zr
      let H ← H.wr zr .parent y
      removeTwo H z zl y x yp yred

/-- One iteration of `FirstGe`: `cur` walks down, `best` is the last node
whose key was at least `k`. -/
def lbBody (H : Heap α) (k : Nat) :
    Option α × Option α → Option (Ctl (Option α × Option α) (Option α))
  | (cur, best) =>
    if cur = none then pure (.ret best) else do
    let kc ← H.rdKey cur
    if kc < k then do
      let c ← H.rd cur .right
      pure (.next (c, best))
    else do
      let c ← H.rd cur .left
      pure (.next (c, cur))

/-- `FirstGe(k)`: the first node, in order, whose key is at least `k`. -/
def lbF (H : Heap α) (k : Nat) : Option (Option α) :=
  loopN (lbBody H k) (fun s => some s.2) (H.cnt + 1) (H.root, none)

/-- Single-pointer descent for `LowerBound`: steps to `right` if `cur.key < k`
else `left`, returning `(cur, cur.key < k)` when that child is `none`. -/
def lbLeafBody (H : Heap α) (k : Nat) (cur : α) : Option (Ctl α (α × Bool)) := do
  let kc ← H.rdKey (some cur)
  if kc < k then
    match ← H.rd (some cur) .right with
    | none => pure (.ret (cur, true))
    | some r => pure (.next r)
  else
    match ← H.rd (some cur) .left with
    | none => pure (.ret (cur, false))
    | some l => pure (.next l)

/-- Single-pointer `LowerBound` walk: `none` on an empty tree, or
`some (cur, goRight)` where the answer is `cur` if `goRight = false` and
`cur`'s in-order successor if `goRight = true`. -/
def lbLeafF (H : Heap α) (k : Nat) : Option (Option (α × Bool)) :=
  match H.root with
  | none => pure none
  | some rt => (loopN (lbLeafBody H k) (fun cur => some (cur, false)) (H.cnt + 1) rt).map some

/-- The insert of `Tree.insertStmts`: `place`, `ins_fix`, root black;
returns `place`'s neighbour. The caller has counted `x` in `cnt`. -/
def insertF (ws : Bool) (H : Heap α) (x : Option α) : Option (Heap α × Option α) := do
  let r ← placeF ws H x
  let H ← insFixF r.1 x
  let rt := H.root
  let H ← H.wrRed rt false
  pure (H, r.2)

/-! ## Heap access lemmas -/

namespace Heap

@[simp] theorem node_none (H : Heap α) : H.node none = none := rfl
@[simp] theorem node_some (H : Heap α) (a : α) : H.node (some a) = H.nodes a := rfl
@[simp] theorem rd_none (H : Heap α) f : H.rd none f = none := rfl
@[simp] theorem rdRed_none (H : Heap α) : H.rdRed none = none := rfl
@[simp] theorem rdKey_none (H : Heap α) : H.rdKey none = none := rfl
@[simp] theorem wr_none (H : Heap α) f v : H.wr none f v = none := rfl
@[simp] theorem wrRed_none (H : Heap α) b : H.wrRed none b = none := rfl
@[simp] theorem setRoot_nodes (H : Heap α) v : (H.setRoot v).nodes = H.nodes := rfl
@[simp] theorem setRoot_root (H : Heap α) v : (H.setRoot v).root = v := rfl
@[simp] theorem setRoot_cnt (H : Heap α) v : (H.setRoot v).cnt = H.cnt := rfl

theorem rd_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) (f : Fld) :
    H.rd (some a) f = some (n.get f) := by simp [rd, h]
theorem rdRed_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) :
    H.rdRed (some a) = some n.red := by simp [rdRed, h]
theorem rdKey_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) :
    H.rdKey (some a) = some n.key := by simp [rdKey, h]

theorem wr_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) (f : Fld)
    (v : Option α) :
    H.wr (some a) f v = some { H with nodes := upd H.nodes a (some (n.set f v)) } := by
  simp [wr, modify, h]
theorem wrRed_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) (b : Bool) :
    H.wrRed (some a) b = some { H with nodes := upd H.nodes a (some { n with red := b }) } := by
  simp [wrRed, modify, h]

theorem redOf_none (H : Heap α) : H.redOf none = some false := rfl
theorem redOf_some {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) :
    H.redOf (some a) = some n.red := by simp [redOf, rdRed, h]

end Heap

/-! ## Abstract trees and contexts -/

/-- A binary tree of node names. -/
inductive Bt (α : Type) where
  | leaf
  | node (l : Bt α) (a : α) (r : Bt α)

namespace Bt

/-- In-order list. -/
def toList : Bt α → List α
  | leaf => []
  | node l a r => l.toList ++ a :: r.toList

/-- The pointer to the subtree's root. -/
def ptr : Bt α → Option α
  | leaf => none
  | node _ a _ => some a

def size : Bt α → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

/-- Nodes on the longest root-to-leaf path. -/
def depth : Bt α → Nat
  | leaf => 0
  | node l _ r => max l.depth r.depth + 1

@[simp] theorem toList_leaf : (leaf : Bt α).toList = [] := rfl
@[simp] theorem toList_node (l : Bt α) a r : (node l a r).toList = l.toList ++ a :: r.toList := rfl
@[simp] theorem ptr_leaf : (leaf : Bt α).ptr = none := rfl
@[simp] theorem ptr_node (l : Bt α) a r : (node l a r).ptr = some a := rfl

theorem size_eq_length : ∀ t : Bt α, t.size = t.toList.length
  | leaf => rfl
  | node l _ r => by simp [size, size_eq_length l, size_eq_length r]; omega

/-- The height never exceeds the size: a walk from the root visits at most
`size` nodes, so `cnt + 1` iterations always suffice. -/
theorem depth_le_size : ∀ t : Bt α, t.depth ≤ t.size
  | leaf => Nat.le_refl _
  | node l _ r => by
    have := depth_le_size l; have := depth_le_size r
    simp only [depth, size]; omega

theorem ptr_eq_none_iff : ∀ t : Bt α, t.ptr = none ↔ t = leaf
  | leaf => by simp
  | node _ _ _ => by simp

theorem ptr_mem : ∀ {t : Bt α} {a : α}, t.ptr = some a → a ∈ t.toList
  | node _ _ _, _, h => by simp at h; simp [h]

end Bt

/-- A one-hole context, innermost step first: `L c a r` — the hole is the
left child of `a`, whose right subtree is `r` and whose own context is `c`. -/
inductive Ctx (α : Type) where
  | top
  | L (c : Ctx α) (a : α) (r : Bt α)
  | R (l : Bt α) (a : α) (c : Ctx α)

namespace Ctx

def fill : Ctx α → Bt α → Bt α
  | top, s => s
  | L c a r, s => c.fill (.node s a r)
  | R l a c, s => c.fill (.node l a s)

/-- The nodes before the hole in in-order. -/
def pre : Ctx α → List α
  | top => []
  | L c _ _ => c.pre
  | R l a c => c.pre ++ l.toList ++ [a]

/-- The nodes after the hole in in-order. -/
def post : Ctx α → List α
  | top => []
  | L c a r => a :: r.toList ++ c.post
  | R _ _ c => c.post

/-- The hole's parent, given the parent `q0` of the whole. -/
def par (q0 : Option α) : Ctx α → Option α
  | top => q0
  | L _ a _ => some a
  | R _ a _ => some a

/-- `comp i o`: the context `i` placed in the hole of `o`. -/
def comp : Ctx α → Ctx α → Ctx α
  | top, o => o
  | L c a r, o => L (comp c o) a r
  | R l a c, o => R l a (comp c o)

/-- Only left steps: the hole is the leftmost subtree. -/
def AllL : Ctx α → Prop
  | top => True
  | L c _ _ => c.AllL
  | R _ _ _ => False

@[simp] theorem fill_top (s : Bt α) : top.fill s = s := rfl
@[simp] theorem fill_L (c : Ctx α) a r s : (L c a r).fill s = c.fill (.node s a r) := rfl
@[simp] theorem fill_R (c : Ctx α) l a s : (R l a c).fill s = c.fill (.node l a s) := rfl
@[simp] theorem pre_top : (top : Ctx α).pre = [] := rfl
@[simp] theorem pre_L (c : Ctx α) a r : (L c a r).pre = c.pre := rfl
@[simp] theorem pre_R (c : Ctx α) l a : (R l a c).pre = c.pre ++ l.toList ++ [a] := rfl
@[simp] theorem post_top : (top : Ctx α).post = [] := rfl
@[simp] theorem post_L (c : Ctx α) a r : (L c a r).post = a :: r.toList ++ c.post := rfl
@[simp] theorem post_R (c : Ctx α) l a : (R l a c).post = c.post := rfl
@[simp] theorem par_top (q0 : Option α) : (top : Ctx α).par q0 = q0 := rfl
@[simp] theorem par_L (q0 : Option α) c a r : (L c a r).par q0 = some a := rfl
@[simp] theorem par_R (q0 : Option α) l a c : (R l a c).par q0 = some a := rfl

theorem toList_fill : ∀ (c : Ctx α) (s : Bt α), (c.fill s).toList = c.pre ++ s.toList ++ c.post
  | top, s => by simp
  | L c a r, s => by simp [toList_fill c]
  | R l a c, s => by simp [toList_fill c]

theorem fill_comp : ∀ (i o : Ctx α) (s : Bt α), (i.comp o).fill s = o.fill (i.fill s)
  | top, _, _ => rfl
  | L c a r, o, s => by simp [comp, fill_comp c]
  | R l a c, o, s => by simp [comp, fill_comp c]

theorem pre_comp : ∀ (i o : Ctx α), (i.comp o).pre = o.pre ++ i.pre
  | top, _ => by simp [comp]
  | L c a r, o => by simp [comp, pre_comp c]
  | R l a c, o => by simp [comp, pre_comp c]

theorem post_comp : ∀ (i o : Ctx α), (i.comp o).post = i.post ++ o.post
  | top, _ => by simp [comp]
  | L c a r, o => by simp [comp, post_comp c]
  | R l a c, o => by simp [comp, post_comp c]

theorem pre_of_allL : ∀ {c : Ctx α}, c.AllL → c.pre = []
  | top, _ => rfl
  | L c _ _, h => pre_of_allL (c := c) h
  | R _ _ _, h => h.elim

/-- The root pointer of a filled context does not depend on the filling,
unless the context is the top. -/
theorem ptr_fill_ne_top : ∀ (c : Ctx α), c ≠ top → ∀ s s' : Bt α, (c.fill s).ptr = (c.fill s').ptr
  | top, h, _, _ => absurd rfl h
  | L c a r, _, s, s' => by
    cases c with
    | top => rfl
    | L c' b r' => exact ptr_fill_ne_top (L c' b r') (by simp) _ _
    | R l' b c' => exact ptr_fill_ne_top (R l' b c') (by simp) _ _
  | R l a c, _, s, s' => by
    cases c with
    | top => rfl
    | L c' b r' => exact ptr_fill_ne_top (L c' b r') (by simp) _ _
    | R l' b c' => exact ptr_fill_ne_top (R l' b c') (by simp) _ _

theorem par_eq_none_iff : ∀ (c : Ctx α), c.par none = none ↔ c = top
  | top => by simp
  | L _ _ _ => by simp
  | R _ _ _ => by simp

/-- The parent of the hole, if any, is a node of the context. -/
theorem par_mem : ∀ {c : Ctx α} {a : α}, c.par none = some a → a ∈ c.pre ++ c.post
  | top, _, h => by simp at h
  | L _ _ _, _, h => by simp at h; simp [h]
  | R _ _ _, _, h => by simp at h; simp [h]

end Ctx

/-- Every node of a tree is reached by a context. -/
theorem exists_fill : ∀ {t : Bt α} {a : α}, a ∈ t.toList →
    ∃ (c : Ctx α) (l r : Bt α), t = c.fill (.node l a r)
  | .leaf, _, h => by simp at h
  | .node l b r, a, h => by
    simp only [Bt.toList_node, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · obtain ⟨c, l', r', e⟩ := exists_fill h
      exact ⟨c.comp (.L .top b r), l', r', by rw [Ctx.fill_comp, ← e]; rfl⟩
    · exact ⟨.top, l, r, by subst h; rfl⟩
    · obtain ⟨c, l', r', e⟩ := exists_fill h
      exact ⟨c.comp (.R l b .top), l', r', by rw [Ctx.fill_comp, ← e]; rfl⟩

/-! ## Representation: the heap holds a tree -/

/-- The links a correctness argument reads: key and the three pointers. -/
def Node.lk (n : Node α) : Nat × Option α × Option α × Option α :=
  (n.key, n.left, n.right, n.parent)

/-- `Rep N t q`: the rows hold subtree `t`, hanging from parent `q`. -/
def Rep (N : α → Option (Node α)) : Bt α → Option α → Prop
  | .leaf, _ => True
  | .node l a r, q => ∃ n, N a = some n ∧ n.parent = q ∧ n.left = l.ptr ∧ n.right = r.ptr ∧
      Rep N l (some a) ∧ Rep N r (some a)

/-- `CRep N q0 c p`: the rows hold context `c` (whose whole hangs from `q0`),
with the hole's pointer `p` in the hole's parent. -/
def CRep (N : α → Option (Node α)) (q0 : Option α) : Ctx α → Option α → Prop
  | .top, _ => True
  | .L c a r, p => ∃ n, N a = some n ∧ n.parent = c.par q0 ∧ n.left = p ∧ n.right = r.ptr ∧
      Rep N r (some a) ∧ CRep N q0 c (some a)
  | .R l a c, p => ∃ n, N a = some n ∧ n.parent = c.par q0 ∧ n.left = l.ptr ∧ n.right = p ∧
      Rep N l (some a) ∧ CRep N q0 c (some a)

@[simp] theorem rep_leaf (N : α → Option (Node α)) q : Rep N .leaf q := trivial
theorem rep_node (N : α → Option (Node α)) l a r q :
    Rep N (.node l a r) q ↔ ∃ n, N a = some n ∧ n.parent = q ∧ n.left = l.ptr ∧
      n.right = r.ptr ∧ Rep N l (some a) ∧ Rep N r (some a) := Iff.rfl

/-- Splitting a representation at a context. -/
theorem rep_fill (N : α → Option (Node α)) (q0 : Option α) :
    ∀ (c : Ctx α) (s : Bt α), Rep N (c.fill s) q0 ↔ CRep N q0 c s.ptr ∧ Rep N s (c.par q0)
  | .top, s => by simp [CRep]
  | .L c a r, s => by
    rw [Ctx.fill_L, rep_fill N q0 c, rep_node]
    simp only [CRep, Ctx.par_L, Bt.ptr_node]
    constructor
    · rintro ⟨hc, n, h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨n, h1, h2, h3, h4, h6, hc⟩, h5⟩
    · rintro ⟨⟨n, h1, h2, h3, h4, h6, hc⟩, h5⟩; exact ⟨hc, n, h1, h2, h3, h4, h5, h6⟩
  | .R l a c, s => by
    rw [Ctx.fill_R, rep_fill N q0 c, rep_node]
    simp only [CRep, Ctx.par_R, Bt.ptr_node]
    constructor
    · rintro ⟨hc, n, h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨n, h1, h2, h3, h4, h5, hc⟩, h6⟩
    · rintro ⟨⟨n, h1, h2, h3, h4, h5, hc⟩, h6⟩; exact ⟨hc, n, h1, h2, h3, h4, h5, h6⟩

theorem lk_eq {N N' : α → Option (Node α)} {a : α} {n : Node α} (h1 : N a = some n)
    (ha : (N' a).map Node.lk = (N a).map Node.lk) :
    ∃ n', N' a = some n' ∧ n'.key = n.key ∧ n'.left = n.left ∧ n'.right = n.right ∧
      n'.parent = n.parent := by
  rw [h1] at ha
  cases h : N' a with
  | none => simp [h] at ha
  | some n' =>
    simp only [h, Option.map_some, Option.some.injEq, Node.lk, Prod.mk.injEq] at ha
    exact ⟨n', rfl, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩

/-- Rows with the same links represent the same subtrees. -/
theorem rep_congr {N N' : α → Option (Node α)} :
    ∀ (t : Bt α) (q : Option α), (∀ a ∈ t.toList, (N' a).map Node.lk = (N a).map Node.lk) →
      Rep N t q → Rep N' t q
  | .leaf, _, _, _ => trivial
  | .node l a r, q, hag, ⟨n, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨n', h1', -, e3, e4, e2⟩ := lk_eq h1 (hag a (by simp))
    exact ⟨n', h1', e2 ▸ h2, e3 ▸ h3, e4 ▸ h4,
      rep_congr l _ (fun b hb => hag b (by simp [hb])) h5,
      rep_congr r _ (fun b hb => hag b (by simp [hb])) h6⟩

theorem crep_congr {N N' : α → Option (Node α)} (q0 : Option α) :
    ∀ (c : Ctx α) (p : Option α),
      (∀ a ∈ c.pre ++ c.post, (N' a).map Node.lk = (N a).map Node.lk) →
      CRep N q0 c p → CRep N' q0 c p
  | .top, _, _, _ => trivial
  | .L c a r, p, hag, ⟨n, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨n', h1', -, e3, e4, e2⟩ := lk_eq h1 (hag a (by simp))
    exact ⟨n', h1', e2 ▸ h2, e3 ▸ h3, e4 ▸ h4,
      rep_congr r _ (fun b hb => hag b (by simp [hb])) h5,
      crep_congr q0 c _ (fun b hb => hag b (by simp at hb ⊢; rcases hb with hb | hb <;> simp [hb])) h6⟩
  | .R l a c, p, hag, ⟨n, h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨n', h1', -, e3, e4, e2⟩ := lk_eq h1 (hag a (by simp))
    exact ⟨n', h1', e2 ▸ h2, e3 ▸ h3, e4 ▸ h4,
      rep_congr l _ (fun b hb => hag b (by simp [hb])) h5,
      crep_congr q0 c _ (fun b hb => hag b (by simp at hb ⊢; rcases hb with hb | hb <;> simp [hb])) h6⟩

/-- Every node of a represented tree has a row. -/
theorem rep_mem {N : α → Option (Node α)} :
    ∀ {t : Bt α} {q : Option α} {a : α}, Rep N t q → a ∈ t.toList → ∃ n, N a = some n
  | .leaf, _, _, _, h => by simp at h
  | .node l b r, _, a, ⟨n, h1, _, _, _, h5, h6⟩, h => by
    simp only [Bt.toList_node, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact rep_mem h5 h
    · exact ⟨n, h ▸ h1⟩
    · exact rep_mem h6 h

theorem crep_mem {N : α → Option (Node α)} {q0 : Option α} :
    ∀ {c : Ctx α} {p : Option α} {a : α}, CRep N q0 c p → a ∈ c.pre ++ c.post →
      ∃ n, N a = some n
  | .top, _, _, _, h => by simp at h
  | .L c b r, _, a, ⟨n, h1, _, _, _, h5, h6⟩, h => by
    by_cases hc : a ∈ c.pre ++ c.post
    · exact crep_mem h6 hc
    by_cases hb : a = b
    · exact ⟨n, hb ▸ h1⟩
    · apply rep_mem h5
      simp only [List.mem_append, List.mem_cons, Ctx.pre_L, Ctx.post_L] at h hc
      simp_all
  | .R l b c, _, a, ⟨n, h1, _, _, _, h5, h6⟩, h => by
    by_cases hc : a ∈ c.pre ++ c.post
    · exact crep_mem h6 hc
    by_cases hb : a = b
    · exact ⟨n, hb ▸ h1⟩
    · apply rep_mem h5
      simp only [List.mem_append, List.mem_cons, Ctx.pre_R, Ctx.post_R] at h hc
      simp_all

/-! ## Shape -/

/-- The key of a row (`0` if unresolved; only read on tree nodes). -/
def keyOf (N : α → Option (Node α)) (a : α) : Nat := ((N a).map (·.key)).getD 0

/-- Keys never decrease along `xs` (equal keys allowed: an `Rbtree` keeps
rows with equal sort keys, in insertion order). -/
def Sorted (N : α → Option (Node α)) (xs : List α) : Prop :=
  xs.Pairwise (fun a b => keyOf N a ≤ keyOf N b)

/-- The heap holds the abstract tree `t`. -/
structure IsTree (H : Heap α) (t : Bt α) : Prop where
  rep : Rep H.nodes t none
  root : H.root = t.ptr
  nodup : t.toList.Nodup
  sorted : Sorted H.nodes t.toList

/-- **Shape.** The heap holds a parent-consistent binary tree with no node
twice, keys non-decreasing in-order, and in-order list `xs`. -/
def Shape (H : Heap α) (xs : List α) : Prop := ∃ t, IsTree H t ∧ t.toList = xs

theorem keyOf_congr {N N' : α → Option (Node α)} {a : α}
    (h : (N' a).map Node.lk = (N a).map Node.lk) : keyOf N' a = keyOf N a := by
  unfold keyOf
  cases h1 : N' a <;> cases h2 : N a <;> simp_all [Node.lk]

theorem sorted_congr {N N' : α → Option (Node α)} {xs : List α}
    (hag : ∀ a ∈ xs, (N' a).map Node.lk = (N a).map Node.lk) (h : Sorted N xs) : Sorted N' xs := by
  unfold Sorted at *
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    refine ⟨fun b hb => ?_, ih (fun a ha => hag a (by simp [ha])) h.2⟩
    rw [keyOf_congr (hag x (by simp)), keyOf_congr (hag b (by simp [hb]))]
    exact h.1 b hb

/-- A heap with the same links on the tree's nodes and the same root holds
the same tree. -/
theorem isTree_congr {H H' : Heap α} {t : Bt α} (ht : IsTree H t)
    (hag : ∀ a ∈ t.toList, (H'.nodes a).map Node.lk = (H.nodes a).map Node.lk)
    (hr : H'.root = H.root) : IsTree H' t :=
  ⟨rep_congr t none hag ht.rep, hr ▸ ht.root, ht.nodup, sorted_congr hag ht.sorted⟩

theorem lk_upd_red {N : α → Option (Node α)} {a : α} {n : Node α} (h : N a = some n) (b : Bool)
    (x : α) : ((upd N a (some { n with red := b })) x).map Node.lk = (N x).map Node.lk := by
  by_cases e : x = a
  · subst e; simp [h, Node.lk]
  · simp [upd_other _ _ e]

/-- Colour writes are invisible to the shape. -/
theorem isTree_wrRed {H : Heap α} {t : Bt α} {a : α} {b : Bool} (ht : IsTree H t)
    {n : Node α} (h : H.nodes a = some n) :
    ∃ H', H.wrRed (some a) b = some H' ∧ IsTree H' t ∧
      (∀ x, (H'.nodes x).map Node.lk = (H.nodes x).map Node.lk) ∧ H'.root = H.root ∧
      H'.cnt = H.cnt :=
  ⟨_, Heap.wrRed_some h b, isTree_congr ht (fun x _ => lk_upd_red h b x) rfl,
    fun x => lk_upd_red h b x, rfl, rfl⟩

/-! ## Writes: keys, frames -/

/-- Two heaps agree on every key. -/
def KeysEq (H H' : Heap α) : Prop := ∀ a, keyOf H'.nodes a = keyOf H.nodes a

theorem KeysEq.refl (H : Heap α) : KeysEq H H := fun _ => rfl
theorem KeysEq.trans {H1 H2 H3 : Heap α} (h12 : KeysEq H1 H2) (h23 : KeysEq H2 H3) :
    KeysEq H1 H3 := fun a => (h23 a).trans (h12 a)

theorem keysEq_upd {H : Heap α} {a : α} {n m : Node α} (h : H.nodes a = some n)
    (hk : m.key = n.key) : KeysEq H { H with nodes := upd H.nodes a (some m) } := by
  intro b
  by_cases e : b = a
  · subst e; simp [keyOf, h, hk]
  · simp [keyOf, upd_other _ _ e]

theorem keysEq_wr {H H' : Heap α} {p : Option α} {f : Fld} {v : Option α}
    (h : H.wr p f v = some H') : KeysEq H H' := by
  cases p with
  | none => simp at h
  | some a =>
    cases ha : H.nodes a with
    | none => simp [Heap.wr, Heap.modify, ha] at h
    | some n =>
      rw [Heap.wr_some ha] at h; cases h
      exact keysEq_upd ha (by cases f <;> rfl)

theorem keysEq_wrRed {H H' : Heap α} {p : Option α} {b : Bool}
    (h : H.wrRed p b = some H') : KeysEq H H' := by
  cases p with
  | none => simp at h
  | some a =>
    cases ha : H.nodes a with
    | none => simp [Heap.wrRed, Heap.modify, ha] at h
    | some n =>
      rw [Heap.wrRed_some ha] at h; cases h
      exact keysEq_upd ha rfl

theorem sorted_keys {N N' : α → Option (Node α)} {xs : List α}
    (hk : ∀ a ∈ xs, keyOf N' a = keyOf N a) (h : Sorted N xs) : Sorted N' xs := by
  unfold Sorted at *
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    refine ⟨fun b hb => ?_, ih (fun a ha => hk a (by simp [ha])) h.2⟩
    rw [hk x (by simp), hk b (by simp [hb])]
    exact h.1 b hb

theorem lk_upd_ne {N : α → Option (Node α)} {a b : α} (v : Option (Node α)) (h : b ≠ a) :
    ((upd N a v) b).map Node.lk = (N b).map Node.lk := by
  rw [upd_other _ _ h]

theorem lk_of_eq {N N' : α → Option (Node α)} {a : α} (h : N' a = N a) :
    (N' a).map Node.lk = (N a).map Node.lk := by rw [h]

/-- `if (p != NULL) p->parent = q'` re-hangs the subtree at `p`. -/
theorem reparent_spec {H : Heap α} {s : Bt α} {q : Option α} (q' : Option α)
    (hs : Rep H.nodes s q) (hnd : s.toList.Nodup) :
    ∃ H', (if s.ptr ≠ none then H.wr s.ptr .parent q' else pure H) = some H' ∧
      Rep H'.nodes s q' ∧ (∀ a, s.ptr ≠ some a → H'.nodes a = H.nodes a) ∧ KeysEq H H' ∧
      H'.root = H.root ∧ H'.cnt = H.cnt := by
  cases s with
  | leaf => exact ⟨H, by simp, trivial, fun _ _ => rfl, KeysEq.refl H, rfl, rfl⟩
  | node l b r =>
    obtain ⟨n, hb, _, hl, hr, hL, hR⟩ := hs
    have hbl : b ∉ l.toList := by simp [List.nodup_append, List.nodup_cons] at hnd; grind
    have hbr : b ∉ r.toList := by simp [List.nodup_append, List.nodup_cons] at hnd; grind
    refine ⟨{ H with nodes := upd H.nodes b (some { n with parent := q' }) },
      by simp [Heap.wr_some hb], ⟨{ n with parent := q' }, upd_same .., rfl, hl, hr,
      rep_congr l _ (fun a ha => lk_upd_ne _ (fun e : a = b => hbl (e ▸ ha))) hL,
      rep_congr r _ (fun a ha => lk_upd_ne _ (fun e : a = b => hbr (e ▸ ha))) hR⟩,
      fun a ha => upd_other _ _ (fun e => ha (by simp [e])), keysEq_upd hb rfl, rfl, rfl⟩

/-- `relink`: the hole's parent (or the root) now points at `v`. -/
theorem relinkF_spec {H : Heap α} {c : Ctx α} {s : Bt α} {u : α} (v : Option α)
    (hs : s.ptr = some u) (hc : CRep H.nodes none c (some u))
    (hnd : (c.pre ++ s.toList ++ c.post).Nodup) (hroot : H.root = (c.fill s).ptr) :
    ∃ H', relinkF H (c.par none) (some u) v = some H' ∧ CRep H'.nodes none c v ∧
      (∀ s' : Bt α, s'.ptr = v → H'.root = (c.fill s').ptr) ∧
      (∀ a, a ∉ c.pre ++ c.post → H'.nodes a = H.nodes a) ∧ KeysEq H H' ∧ H'.cnt = H.cnt := by
  have hu : u ∈ s.toList := Bt.ptr_mem hs
  cases c with
  | top =>
    exact ⟨H.setRoot v, by simp [relinkF], trivial, fun s' h => by simp [h], fun _ _ => rfl,
      KeysEq.refl H, rfl⟩
  | L c1 g r =>
    obtain ⟨n, hg, hgp, hgl, hgr, hr, hc1⟩ := hc
    simp only [Ctx.pre_L, Ctx.post_L, List.nodup_append, List.nodup_cons, List.mem_append,
      List.mem_cons] at hnd
    have hgr' : g ∉ r.toList := by grind
    have hgc : g ∉ c1.pre ++ c1.post := by simp; grind
    refine ⟨{ H with nodes := upd H.nodes g (some { n with left := v }) }, ?_,
      ⟨{ n with left := v }, upd_same .., hgp, rfl, hgr,
        rep_congr r _ (fun a ha => lk_upd_ne _ (fun e : a = g => hgr' (e ▸ ha))) hr,
        crep_congr _ c1 _ (fun a ha => lk_upd_ne _ (fun e : a = g => hgc (e ▸ ha))) hc1⟩,
      fun s' _ => by rw [show (H.root) = _ from hroot]; exact Ctx.ptr_fill_ne_top _ (by simp) _ _,
      fun a ha => upd_other _ _ (fun e => ha (by simp [e])), keysEq_upd hg rfl, rfl⟩
    simp [relinkF, Heap.rd_some hg, hgl, Heap.wr_some hg]
  | R l g c1 =>
    obtain ⟨n, hg, hgp, hgl, hgr, hl, hc1⟩ := hc
    simp only [Ctx.pre_R, Ctx.post_R, List.nodup_append, List.nodup_cons, List.mem_append,
      List.mem_cons] at hnd
    have hgl' : g ∉ l.toList := by grind
    have hgc : g ∉ c1.pre ++ c1.post := by simp; grind
    have hlu : l.ptr ≠ some u := fun e => by have := Bt.ptr_mem e; grind
    refine ⟨{ H with nodes := upd H.nodes g (some { n with right := v }) }, ?_,
      ⟨{ n with right := v }, upd_same .., hgp, hgl, rfl,
        rep_congr l _ (fun a ha => lk_upd_ne _ (fun e : a = g => hgl' (e ▸ ha))) hl,
        crep_congr _ c1 _ (fun a ha => lk_upd_ne _ (fun e : a = g => hgc (e ▸ ha))) hc1⟩,
      fun s' _ => by rw [show (H.root) = _ from hroot]; exact Ctx.ptr_fill_ne_top _ (by simp) _ _,
      fun a ha => upd_other _ _ (fun e => ha (by simp [e])), keysEq_upd hg rfl, rfl⟩
    simp [relinkF, Heap.rd_some hg, hgl, hlu, Heap.wr_some hg]


/-! ## Rotations -/

namespace Node

theorem get_set_self (n : Node α) (f : Fld) (v : Option α) : (n.set f v).get f = v := by
  cases f <;> rfl
theorem get_set_ne (n : Node α) {f g : Fld} (h : f ≠ g) (v : Option α) :
    (n.set f v).get g = n.get g := by
  cases f <;> cases g <;> first | rfl | exact absurd rfl h
@[simp] theorem key_set (n : Node α) (f : Fld) (v : Option α) : (n.set f v).key = n.key := by
  cases f <;> rfl
@[simp] theorem red_set (n : Node α) (f : Fld) (v : Option α) : (n.set f v).red = n.red := by
  cases f <;> rfl
theorem parent_set_kid (n : Node α) (d : Bool) (v : Option α) :
    (n.set (kid d) v).parent = n.parent := by cases d <;> rfl
@[simp] theorem parent_set_parent (n : Node α) (v : Option α) :
    (n.set .parent v).parent = v := rfl
theorem get_kid_set_parent (n : Node α) (d : Bool) (v : Option α) :
    (n.set .parent v).get (kid d) = n.get (kid d) := by cases d <;> rfl

end Node

theorem kid_ne_not (d : Bool) : kid d ≠ kid !d := by cases d <;> simp [kid]
theorem kid_not_ne (d : Bool) : kid (!d) ≠ kid d := by cases d <;> simp [kid]

/-- `mk d l a r`: `l` under hand `d`, `r` under the other hand. -/
def Bt.mk (d : Bool) (l : Bt α) (a : α) (r : Bt α) : Bt α :=
  if d then .node l a r else .node r a l

@[simp] theorem Bt.ptr_mk (d : Bool) (l : Bt α) a r : (Bt.mk d l a r).ptr = some a := by
  cases d <;> rfl

theorem Bt.mk_true (l : Bt α) a r : Bt.mk true l a r = .node l a r := rfl
theorem Bt.mk_false (l : Bt α) a r : Bt.mk false l a r = .node r a l := rfl

theorem rep_mk (N : α → Option (Node α)) (d : Bool) l a r q :
    Rep N (Bt.mk d l a r) q ↔ ∃ n, N a = some n ∧ n.parent = q ∧ n.get (kid d) = l.ptr ∧
      n.get (kid !d) = r.ptr ∧ Rep N l (some a) ∧ Rep N r (some a) := by
  cases d
  · simp only [Bt.mk_false, rep_node, kid, Bool.not_false, Node.get_left, Node.get_right]
    constructor
    · rintro ⟨n, h1, h2, h3, h4, h5, h6⟩; exact ⟨n, h1, h2, h4, h3, h6, h5⟩
    · rintro ⟨n, h1, h2, h3, h4, h5, h6⟩; exact ⟨n, h1, h2, h4, h3, h6, h5⟩
  · simp only [Bt.mk_true, rep_node, kid, Bool.not_true, Node.get_left, Node.get_right]

theorem rot_toList (d : Bool) (A B C : Bt α) (x y : α) :
    (Bt.mk d (Bt.mk d A x B) y C).toList = (Bt.mk d A x (Bt.mk d B y C)).toList := by
  cases d <;> simp [Bt.mk]

theorem rot_nodup (d : Bool) (P Q : List α) (A B C : Bt α) (x y : α)
    (h : (P ++ (Bt.mk d A x (Bt.mk d B y C)).toList ++ Q).Nodup) :
    x ≠ y ∧ x ∉ A.toList ∧ x ∉ B.toList ∧ x ∉ C.toList ∧ y ∉ A.toList ∧ y ∉ B.toList ∧
    y ∉ C.toList ∧ x ∉ P ++ Q ∧ y ∉ P ++ Q ∧ B.toList.Nodup ∧
    (∀ a ∈ A.toList, a ∉ P ++ Q ∧ a ∉ B.toList) ∧ (∀ a ∈ B.toList, a ∉ P ++ Q) ∧
    (∀ a ∈ C.toList, a ∉ P ++ Q ∧ a ∉ B.toList) := by
  cases d <;>
  · simp only [Bt.mk, Bt.toList_node, List.nodup_append, List.nodup_cons, List.mem_append,
      List.mem_cons, if_true, if_false, Bool.false_eq_true] at h
    simp only [List.mem_append, ne_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem ptr_ne_of_not_mem {t : Bt α} {a : α} (h : a ∉ t.toList) : t.ptr ≠ some a :=
  fun e => h (Bt.ptr_mem e)

/-- **Rotation.** At a node `x` whose `!d`-hand child `y` exists, `rot d`
turns `x (A, y (B, C))` into `y (x (A, B), C)` (hands relative to `d`), in
place: the tree keeps its in-order list, and nothing outside it changes. -/
theorem rotF_spec (d : Bool) {H : Heap α} {c : Ctx α} {A B C : Bt α} {x y : α}
    (ht : IsTree H (c.fill (Bt.mk d A x (Bt.mk d B y C)))) :
    ∃ H', rotF d H (some x) = some H' ∧ IsTree H' (c.fill (Bt.mk d (Bt.mk d A x B) y C)) ∧
      (∀ a, a ∉ (c.fill (Bt.mk d A x (Bt.mk d B y C))).toList → H'.nodes a = H.nodes a) ∧
      KeysEq H H' ∧ H'.cnt = H.cnt := by
  obtain ⟨hrep, hroot, hnd, hsort⟩ := ht
  rw [rep_fill, Bt.ptr_mk, rep_mk] at hrep
  obtain ⟨hc, nx, hx, hxp, hxd, hxu, hA, hY⟩ := hrep
  rw [Bt.ptr_mk] at hxu
  rw [rep_mk] at hY
  obtain ⟨ny, hy, hyp, hyd, hyu, hB, hC⟩ := hY
  have hnd0 := hnd
  rw [Ctx.toList_fill] at hnd
  obtain ⟨hxy, hxA, hxB, hxC, hyA, hyB, hyC, hxc, hyc, hBnd, hAd, hBd, hCd⟩ :=
    rot_nodup d c.pre c.post A B C x y hnd
  -- 1. x->up = b
  have hBx : B.ptr ≠ some x := ptr_ne_of_not_mem hxB
  have hBy : B.ptr ≠ some y := ptr_ne_of_not_mem hyB
  let H1 : Heap α := { H with nodes := upd H.nodes x (some (nx.set (kid !d) B.ptr)) }
  have h1 : H.wr (some x) (kid !d) B.ptr = some H1 := Heap.wr_some hx _ _
  -- 2. b->parent = x
  have hB1 : Rep H1.nodes B (some y) :=
    rep_congr B _ (fun a ha => lk_upd_ne _ (fun e : a = x => hxB (e ▸ ha))) hB
  obtain ⟨H2, h2, hB2, hfr2, hk2, hr2, hc2⟩ := reparent_spec (some x) hB1 hBnd
  have hx2 : H2.nodes x = some (nx.set (kid !d) B.ptr) := by
    rw [hfr2 x hBx]; exact upd_same ..
  have hy2 : H2.nodes y = some ny := by
    rw [hfr2 y hBy]; simp only [H1]; rw [upd_other _ _ (Ne.symm hxy)]; exact hy
  -- 3. p = x->parent; y->parent = p
  have h3' : H2.rd (some x) .parent = some (c.par none) := by
    rw [Heap.rd_some hx2]; simp [Node.parent_set_kid, hxp]
  let H3 : Heap α := { H2 with nodes := upd H2.nodes y (some (ny.set .parent (c.par none))) }
  have h3 : H2.wr (some y) .parent (c.par none) = some H3 := Heap.wr_some hy2 _ _
  -- the context is untouched so far
  have hfr3 : ∀ a, a ≠ x → a ≠ y → B.ptr ≠ some a → H3.nodes a = H.nodes a := by
    intro a hax hay hab
    simp only [H3]; rw [upd_other _ _ hay, hfr2 a hab]; simp only [H1]; rw [upd_other _ _ hax]
  have hc3 : CRep H3.nodes none c (some x) := by
    refine crep_congr _ c _ (fun a ha => lk_of_eq (hfr3 a ?_ ?_ ?_)) hc
    · exact fun e : a = x => hxc (e ▸ ha)
    · exact fun e : a = y => hyc (e ▸ ha)
    · intro e; exact hBd a (Bt.ptr_mem e) ha
  -- 4. relink the parent
  obtain ⟨H4, h4, hc4, hr4, hfr4, hk4, hcnt4⟩ :=
    relinkF_spec (s := Bt.mk d A x (Bt.mk d B y C)) (some y) (Bt.ptr_mk ..) hc3 hnd
      (by rw [show H3.root = H.root from hr2]; exact hroot)
  have hy4 : H4.nodes y = some (ny.set .parent (c.par none)) := by
    rw [hfr4 y hyc]; exact upd_same ..
  -- 5. y->dn = x
  let H5 : Heap α :=
    { H4 with nodes := upd H4.nodes y (some ((ny.set .parent (c.par none)).set (kid d) (some x))) }
  have h5 : H4.wr (some y) (kid d) (some x) = some H5 := Heap.wr_some hy4 _ _
  have hx5 : H5.nodes x = some (nx.set (kid !d) B.ptr) := by
    simp only [H5]; rw [upd_other _ _ hxy, hfr4 x hxc]; simp only [H3]
    rw [upd_other _ _ hxy, hx2]
  -- 6. x->parent = y
  let H6 : Heap α :=
    { H5 with nodes := upd H5.nodes x (some ((nx.set (kid !d) B.ptr).set .parent (some y))) }
  have h6 : H5.wr (some x) .parent (some y) = some H6 := Heap.wr_some hx5 _ _
  have hrot : rotF d H (some x) = some H6 := by
    simp only [rotF, Heap.rd_some hx, hxu, Heap.rd_some hy, hyd, h1, Option.bind_eq_bind,
      Option.bind_some]
    by_cases hb : B.ptr ≠ none
    · rw [if_pos hb] at h2 ⊢; simp only [h2, h3', h3, h4, h5, h6, Option.bind_some]
    · rw [if_neg hb] at h2 ⊢; simp only [h2, h3', h3, h4, h5, h6, Option.bind_some]
  -- the final rows
  have hfr6 : ∀ a, a ≠ x → a ≠ y → a ∉ c.pre ++ c.post → H6.nodes a = H2.nodes a := by
    intro a hax hay hac
    simp only [H6, H5, H3]
    rw [upd_other _ _ hax, upd_other _ _ hay, hfr4 a hac]; simp only [H3]; rw [upd_other _ _ hay]
  have hfrH : ∀ a, a ≠ x → a ≠ y → B.ptr ≠ some a → a ∉ c.pre ++ c.post →
      H6.nodes a = H.nodes a := by
    intro a hax hay hab hac
    rw [hfr6 a hax hay hac, hfr2 a hab]; simp only [H1]; rw [upd_other _ _ hax]
  have hx6 : H6.nodes x = some ((nx.set (kid !d) B.ptr).set .parent (some y)) := upd_same ..
  have hy6 : H6.nodes y = some ((ny.set .parent (c.par none)).set (kid d) (some x)) := by
    simp only [H6]; rw [upd_other _ _ (Ne.symm hxy)]; exact upd_same ..
  have hk : KeysEq H H6 :=
    (((keysEq_wr h1).trans hk2).trans (keysEq_wr h3)).trans
      ((hk4.trans (keysEq_wr h5)).trans (keysEq_wr h6))
  refine ⟨H6, hrot, ⟨?_, ?_, ?_, ?_⟩, ?_, hk, ?_⟩
  · rw [rep_fill, Bt.ptr_mk]
    refine ⟨crep_congr _ c _ (fun a ha => lk_of_eq ?_) hc4, ?_⟩
    · simp only [H6, H5]
      rw [upd_other _ _ (fun e : a = x => hxc (e ▸ ha)), upd_other _ _ (fun e : a = y => hyc (e ▸ ha))]
    rw [rep_mk]
    refine ⟨_, hy6, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Node.parent_set_kid]; rfl
    · rw [Node.get_set_self]; simp
    · rw [Node.get_set_ne _ (kid_ne_not d), Node.get_kid_set_parent]; exact hyu
    · rw [rep_mk]
      refine ⟨_, hx6, rfl, ?_, ?_, ?_, ?_⟩
      · rw [Node.get_kid_set_parent, Node.get_set_ne _ (kid_not_ne d)]; exact hxd
      · rw [Node.get_kid_set_parent, Node.get_set_self]
      · refine rep_congr A _ (fun a ha => lk_of_eq (hfrH a ?_ ?_ ?_ (hAd a ha).1)) hA
        · exact fun e : a = x => hxA (e ▸ ha)
        · exact fun e : a = y => hyA (e ▸ ha)
        · intro e; exact (hAd a ha).2 (Bt.ptr_mem e)
      · refine rep_congr B _ (fun a ha => lk_of_eq (hfr6 a ?_ ?_ (hBd a ha))) hB2
        · exact fun e : a = x => hxB (e ▸ ha)
        · exact fun e : a = y => hyB (e ▸ ha)
    · refine rep_congr C _ (fun a ha => lk_of_eq (hfrH a ?_ ?_ ?_ (hCd a ha).1)) hC
      · exact fun e : a = x => hxC (e ▸ ha)
      · exact fun e : a = y => hyC (e ▸ ha)
      · intro e; exact (hCd a ha).2 (Bt.ptr_mem e)
  · exact hr4 _ (Bt.ptr_mk ..)
  · rw [Ctx.toList_fill, rot_toList]; exact hnd
  · rw [Ctx.toList_fill, rot_toList, ← Ctx.toList_fill]
    exact sorted_keys (fun a _ => hk a) hsort
  · intro a ha
    have hm : ∀ b, b ∈ (Bt.mk d A x (Bt.mk d B y C)).toList → b ∈
        (c.fill (Bt.mk d A x (Bt.mk d B y C))).toList := by
      intro b hb; rw [Ctx.toList_fill]; simp [hb]
    have hmc : ∀ b, b ∈ c.pre ++ c.post → b ∈ (c.fill (Bt.mk d A x (Bt.mk d B y C))).toList := by
      intro b hb; rw [Ctx.toList_fill]; simp at hb ⊢; rcases hb with hb | hb <;> simp [hb]
    refine hfrH a (fun e => ha (hm a (by subst e; cases d <;> simp [Bt.mk])))
      (fun e => ha (hm a (by subst e; cases d <;> simp [Bt.mk])))
      (fun e => ha (hm a (by have := Bt.ptr_mem e; cases d <;> simp [Bt.mk, this])))
      (fun h => ha (hmc a h))
  · simp [H6, H5, hcnt4, H3, hc2, H1]


/-! ## Frames and colour writes -/

/-- `H'` differs from `H` only on the nodes `xs`, keeps every key and the size. -/
structure Frame (H H' : Heap α) (xs : List α) : Prop where
  keys : KeysEq H H'
  out : ∀ a, a ∉ xs → H'.nodes a = H.nodes a
  cnt : H'.cnt = H.cnt

theorem Frame.refl (H : Heap α) (xs : List α) : Frame H H xs :=
  ⟨KeysEq.refl H, fun _ _ => rfl, rfl⟩

theorem Frame.trans {H1 H2 H3 : Heap α} {xs : List α} (h12 : Frame H1 H2 xs)
    (h23 : Frame H2 H3 xs) : Frame H1 H3 xs :=
  ⟨h12.keys.trans h23.keys, fun a ha => (h23.out a ha).trans (h12.out a ha),
    h23.cnt.trans h12.cnt⟩

theorem Frame.mono {H H' : Heap α} {xs ys : List α} (h : Frame H H' xs)
    (hs : ∀ a ∈ xs, a ∈ ys) : Frame H H' ys :=
  ⟨h.keys, fun a ha => h.out a (fun h' => ha (hs a h')), h.cnt⟩

/-- A colour write on a tree node keeps the tree and every link. -/
theorem wrRed_tree {H : Heap α} {t : Bt α} {a : α} (b : Bool) (ht : IsTree H t)
    (ha : a ∈ t.toList) :
    ∃ H', H.wrRed (some a) b = some H' ∧ IsTree H' t ∧ Frame H H' t.toList ∧
      (∀ x, (H'.nodes x).map Node.lk = (H.nodes x).map Node.lk) := by
  obtain ⟨n, hn⟩ := rep_mem ht.rep ha
  obtain ⟨H', h, ht', hlk, hr, hc⟩ := isTree_wrRed (b := b) ht hn
  refine ⟨H', h, ht', ⟨keysEq_wrRed h, fun x hx => ?_, hc⟩, hlk⟩
  rw [Heap.wrRed_some hn] at h; cases h
  exact upd_other _ _ (fun e => hx (e ▸ ha))

/-- The rotation theorem, with the frame packaged. -/
theorem rotF_frame (d : Bool) {H : Heap α} {c : Ctx α} {A B C : Bt α} {x y : α}
    (ht : IsTree H (c.fill (Bt.mk d A x (Bt.mk d B y C)))) :
    ∃ H', rotF d H (some x) = some H' ∧ IsTree H' (c.fill (Bt.mk d (Bt.mk d A x B) y C)) ∧
      Frame H H' (c.fill (Bt.mk d A x (Bt.mk d B y C))).toList := by
  obtain ⟨H', h, ht', hfr, hk, hc⟩ := rotF_spec d ht
  exact ⟨H', h, ht', hk, hfr, hc⟩

theorem toList_rot (d : Bool) (c : Ctx α) (A B C : Bt α) (x y : α) :
    (c.fill (Bt.mk d (Bt.mk d A x B) y C)).toList = (c.fill (Bt.mk d A x (Bt.mk d B y C))).toList := by
  rw [Ctx.toList_fill, Ctx.toList_fill, rot_toList]

/-! ## Hand-generic shapes -/

/-- The context step putting the hole under hand `d` of `a`. -/
def Ctx.mkc (d : Bool) (c : Ctx α) (a : α) (r : Bt α) : Ctx α := if d then .L c a r else .R r a c

theorem Ctx.fill_mkc (d : Bool) (c : Ctx α) a r s :
    (Ctx.mkc d c a r).fill s = c.fill (Bt.mk d s a r) := by cases d <;> rfl

theorem Bt.mk_not (d : Bool) (l : Bt α) a r : Bt.mk d l a r = Bt.mk (!d) r a l := by
  cases d <;> rfl

theorem Bt.exists_mk (d : Bool) : ∀ {t : Bt α}, t ≠ .leaf → ∃ l a r, t = Bt.mk d l a r
  | .leaf, h => absurd rfl h
  | .node l a r, _ => by cases d; exact ⟨r, a, l, rfl⟩; exact ⟨l, a, r, rfl⟩

theorem Bt.mem_mk (d : Bool) (l : Bt α) a r b :
    b ∈ (Bt.mk d l a r).toList ↔ b ∈ l.toList ∨ b = a ∨ b ∈ r.toList := by
  cases d <;> simp [Bt.mk] <;> constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

theorem Bt.mk_ne_leaf (d : Bool) (l : Bt α) a r : Bt.mk d l a r ≠ .leaf := by cases d <;> simp [Bt.mk]

theorem mem_fill_of_mem {c : Ctx α} {s : Bt α} {a : α} (h : a ∈ s.toList) :
    a ∈ (c.fill s).toList := by rw [Ctx.toList_fill]; simp [h]

theorem nodup_sub_fill {c : Ctx α} {s : Bt α} (h : (c.fill s).toList.Nodup) : s.toList.Nodup := by
  rw [Ctx.toList_fill] at h
  exact ((List.nodup_append.mp h).1 |> List.nodup_append.mp).2.1

/-! ## Insert fix-up -/

theorem insFixFinish_spec (d : Bool) {H : Heap α} {c : Ctx α} {P U : Bt α} {g p0 : α}
    (ht : IsTree H (c.fill (Bt.mk d P g U))) (hP : P ≠ .leaf)
    (hp : p0 ∈ (c.fill (Bt.mk d P g U)).toList) :
    ∃ H', insFixFinish d H (some p0) (some g) = some (.ret H') ∧
      (∃ t', IsTree H' t' ∧ t'.toList = (c.fill (Bt.mk d P g U)).toList) ∧
      Frame H H' (c.fill (Bt.mk d P g U)).toList := by
  have hg : g ∈ (c.fill (Bt.mk d P g U)).toList := mem_fill_of_mem (by simp [Bt.mem_mk])
  obtain ⟨H1, h1, ht1, hf1, -⟩ := wrRed_tree false ht hp
  obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree true ht1 hg
  obtain ⟨B, y, C, hPe⟩ := Bt.exists_mk (!d) hP
  have e : c.fill (Bt.mk d P g U) = c.fill (Bt.mk (!d) U g (Bt.mk (!d) B y C)) := by
    rw [Bt.mk_not d P, hPe]
  rw [e] at ht2
  obtain ⟨H3, h3, ht3, hf3⟩ := rotF_frame (!d) ht2
  refine ⟨H3, ?_, ⟨_, ht3, ?_⟩, (hf1.trans hf2).trans (e ▸ hf3)⟩
  · simp only [insFixFinish, h1, h2, h3, Option.bind_eq_bind, Option.bind_some]; rfl
  · rw [toList_rot, e]

theorem rd_of_eq {H : Heap α} {a : α} {n : Node α} (h : H.nodes a = some n) {f : Fld}
    {v : Option α} (hv : n.get f = v) : H.rd (some a) f = some v := by
  rw [Heap.rd_some h, hv]

/-- One hand of `ins_fix`: `p0` is the `d`-hand child of `g`, and `z0` a child
of `p0` (outer: under hand `d`; inner: under `!d`). -/
theorem insFixHand_spec (d : Bool) {H : Heap α} {c : Ctx α} {P U : Bt α} {g p0 z0 : α}
    (ht : IsTree H (c.fill (Bt.mk d P g U)))
    (hP : (∃ Z R1, P = Bt.mk d Z p0 R1 ∧ Z.ptr = some z0) ∨
      (∃ Z L1, P = Bt.mk d L1 p0 Z ∧ Z.ptr = some z0)) :
    (∃ H', insFixHand d H (some z0) (some p0) (some g) = some (.ret H') ∧
      (∃ t', IsTree H' t' ∧ t'.toList = (c.fill (Bt.mk d P g U)).toList) ∧
      Frame H H' (c.fill (Bt.mk d P g U)).toList) ∨
    (∃ H', insFixHand d H (some z0) (some p0) (some g) = some (.next (H', some g)) ∧
      IsTree H' (c.fill (Bt.mk d P g U)) ∧ Frame H H' (c.fill (Bt.mk d P g U)).toList) := by
  have ht0 := ht
  obtain ⟨hrep, hroot, hnd, hsort⟩ := ht
  rw [rep_fill, Bt.ptr_mk, rep_mk] at hrep
  obtain ⟨hc, ng, hg, -, hgd, hgu, hPr, hUr⟩ := hrep
  have hmem : ∀ b, b ∈ (Bt.mk d P g U).toList → b ∈ (c.fill (Bt.mk d P g U)).toList :=
    fun b hb => mem_fill_of_mem hb
  have hgm : g ∈ (c.fill (Bt.mk d P g U)).toList := hmem g (by simp [Bt.mem_mk])
  have hp0 : p0 ∈ P.toList := by
    rcases hP with ⟨Z, R1, e, -⟩ | ⟨Z, L1, e, -⟩ <;> subst e <;> simp [Bt.mem_mk]
  have hp0m : p0 ∈ (c.fill (Bt.mk d P g U)).toList := hmem p0 (by simp [Bt.mem_mk, hp0])
  -- the uncle's colour
  obtain ⟨ured, hured, hu⟩ : ∃ b, H.redOf U.ptr = some b ∧
      (b = true → ∃ u0, U.ptr = some u0 ∧ u0 ∈ (c.fill (Bt.mk d P g U)).toList) := by
    cases U with
    | leaf => exact ⟨false, Heap.redOf_none H, by simp⟩
    | node U1 u0 U2 =>
      obtain ⟨nu, hnu, -⟩ := hUr
      exact ⟨nu.red, Heap.redOf_some hnu,
        fun _ => ⟨u0, rfl, hmem u0 (by simp [Bt.mem_mk])⟩⟩
  cases hb : ured
  · -- black uncle
    left
    rcases hP with ⟨Z, R1, e, hZ⟩ | ⟨Z, L1, e, hZ⟩
    · -- outer: no rotation at p
      subst e
      rw [rep_mk] at hPr
      obtain ⟨np, hnp, -, hpd, hpu, hPa, hPb⟩ := hPr
      have hne : R1.ptr ≠ some z0 := by
        intro e'
        have h1 := Bt.ptr_mem e'; have h2 := Bt.ptr_mem hZ
        have := nodup_sub_fill hnd
        simp only [Bt.mk] at this
        cases d <;> simp [List.nodup_append, List.nodup_cons] at this <;> grind
      obtain ⟨H', h', ht', hf'⟩ := insFixFinish_spec d ht0 (Bt.mk_ne_leaf _ _ _ _) hp0m
      refine ⟨H', ?_, ht', hf'⟩
      rw [Bt.ptr_mk] at hgd
      simp only [insFixHand, rd_of_eq hg hgu, hured, hb, rd_of_eq hnp hpu,
        Option.bind_eq_bind, Option.bind_some]
      simp only [Bool.false_eq_true, if_false, Ne.symm hne, h']
    · -- inner: rotate at p first
      subst e
      rw [rep_mk] at hPr
      obtain ⟨np, hnp, -, hpd, hpu, hPa, hPb⟩ := hPr
      have hZn : Z ≠ .leaf := fun e => by subst e; simp at hZ
      obtain ⟨B, y, C, hZe⟩ := Bt.exists_mk d hZn
      have hyz : y = z0 := by rw [hZe, Bt.ptr_mk] at hZ; exact Option.some.inj hZ
      subst hyz hZe
      have e1 : c.fill (Bt.mk d (Bt.mk d L1 p0 (Bt.mk d B y C)) g U) =
          (Ctx.mkc d c g U).fill (Bt.mk d L1 p0 (Bt.mk d B y C)) := by rw [Ctx.fill_mkc]
      rw [e1] at ht0
      obtain ⟨H1, h1, ht1, hf1⟩ := rotF_frame d ht0
      simp only [Ctx.fill_mkc] at ht1 hf1
      -- p = z->parent: now y
      have e2 : c.fill (Bt.mk d (Bt.mk d (Bt.mk d L1 p0 B) y C) g U) =
          (Ctx.mkc d (Ctx.mkc d c g U) y C).fill (Bt.mk d L1 p0 B) := by
        rw [Ctx.fill_mkc, Ctx.fill_mkc]
      have hrd : H1.rd (some p0) .parent = some (some y) := by
        have := ht1.rep
        rw [e2, rep_fill, Bt.ptr_mk, rep_mk] at this
        obtain ⟨-, n1, hn1, hp1, -⟩ := this
        rw [Heap.rd_some hn1]; simp only [Node.get_parent, hp1]
        cases d <;> rfl
      have hym : y ∈ (c.fill (Bt.mk d (Bt.mk d (Bt.mk d L1 p0 B) y C) g U)).toList :=
        mem_fill_of_mem (by simp [Bt.mem_mk])
      obtain ⟨H2, h2, ht2, hf2⟩ := insFixFinish_spec d ht1 (Bt.mk_ne_leaf _ _ _ _) hym
      have el : (c.fill (Bt.mk d (Bt.mk d (Bt.mk d L1 p0 B) y C) g U)).toList =
          (c.fill (Bt.mk d (Bt.mk d L1 p0 (Bt.mk d B y C)) g U)).toList := by
        rw [← Ctx.fill_mkc, ← Ctx.fill_mkc d c g U, toList_rot]
      refine ⟨H2, ?_, el ▸ ht2, ?_⟩
      · simp only [insFixHand, rd_of_eq hg hgu, hured, hb, rd_of_eq hnp hpu,
          Option.bind_eq_bind, Option.bind_some]
        simp only [Bool.false_eq_true, if_false, Bt.ptr_mk, if_true, h1, hrd, h2,
          Option.bind_some]
      · exact hf1.trans (el ▸ hf2)
  · -- red uncle: recolour, go on at the grandparent
    right
    obtain ⟨u0, hU, hu0⟩ := hu hb
    obtain ⟨H1, h1, ht1, hf1, -⟩ := wrRed_tree false ht0 hp0m
    obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree false ht1 hu0
    obtain ⟨H3, h3, ht3, hf3, -⟩ := wrRed_tree true ht2 hgm
    refine ⟨H3, ?_, ht3, (hf1.trans hf2).trans hf3⟩
    rw [hU] at hgu hured
    simp only [insFixHand, rd_of_eq hg hgu, hured, hb, Option.bind_eq_bind, Option.bind_some,
      if_true, h1, h2, h3]
    rfl


/-- What one hand of `ins_fix` gives the body. -/
theorem insFix_of_hand {H : Heap α} {t : Bt α} {z0 g : α} {X : Option (Ctl (Heap α × Option α) (Heap α))}
    (hb : insFixBody (H, some z0) = X) (hg : g ∈ t.toList)
    (hX : (∃ H', X = some (.ret H') ∧ (∃ t', IsTree H' t' ∧ t'.toList = t.toList) ∧
      Frame H H' t.toList) ∨
      (∃ H', X = some (.next (H', some g)) ∧ IsTree H' t ∧ Frame H H' t.toList)) :
    (∃ H', insFixBody (H, some z0) = some (.ret H') ∧
      (∃ t', IsTree H' t' ∧ t'.toList = t.toList) ∧ Frame H H' t.toList) ∨
    (∃ H' g, insFixBody (H, some z0) = some (.next (H', some g)) ∧ IsTree H' t ∧
      g ∈ t.toList ∧ Frame H H' t.toList) := by
  rw [hb]
  rcases hX with ⟨H', h, h2, h3⟩ | ⟨H', h, h2, h3⟩
  · exact Or.inl ⟨H', h, h2, h3⟩
  · exact Or.inr ⟨H', g, h, h2, hg, h3⟩

/-- One iteration of `ins_fix` at a tree node keeps the tree, or leaves with
a tree of the same in-order list. -/
theorem insFixBody_spec {H : Heap α} {t : Bt α} {z0 : α} (ht : IsTree H t) (hz : z0 ∈ t.toList) :
    (∃ H', insFixBody (H, some z0) = some (.ret H') ∧
      (∃ t', IsTree H' t' ∧ t'.toList = t.toList) ∧ Frame H H' t.toList) ∨
    (∃ H' g, insFixBody (H, some z0) = some (.next (H', some g)) ∧ IsTree H' t ∧
      g ∈ t.toList ∧ Frame H H' t.toList) := by
  obtain ⟨c, l, r, rfl⟩ := exists_fill hz
  have hr := ht.rep
  rw [rep_fill, Bt.ptr_node, rep_node] at hr
  obtain ⟨hc, nz, hnz, hzp, -⟩ := hr
  have hnd := ht.nodup
  rw [Ctx.toList_fill] at hnd
  have retH : insFixBody (H, some z0) = some (.ret H) →
      ((∃ H', insFixBody (H, some z0) = some (.ret H') ∧
        (∃ t', IsTree H' t' ∧ t'.toList = (c.fill (.node l z0 r)).toList) ∧
        Frame H H' (c.fill (.node l z0 r)).toList) ∨
      (∃ H' g, insFixBody (H, some z0) = some (.next (H', some g)) ∧
        IsTree H' (c.fill (.node l z0 r)) ∧ g ∈ (c.fill (.node l z0 r)).toList ∧
        Frame H H' (c.fill (.node l z0 r)).toList)) := fun h =>
    Or.inl ⟨H, h, ⟨_, ht, rfl⟩, Frame.refl _ _⟩
  cases c with
  | top => exact retH (by simp [insFixBody, Heap.rd_some hnz, hzp])
  | L c1 p0 r1 =>
    obtain ⟨np, hnp, hpp, hpl, hpr, hr1, hc1⟩ := hc
    cases hred : np.red
    · exact retH (by simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred])
    cases c1 with
    | top =>
      exact retH (by simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred,
        Heap.rd_some hnp, hpp])
    | L c2 g r2 =>
      obtain ⟨ng, hng, -, hgl, -⟩ := hc1
      refine insFix_of_hand (g := g) ?_ (by simp [Ctx.toList_fill])
        (insFixHand_spec true (c := c2) (P := .node (.node l z0 r) p0 r1) (U := r2) ht
          (Or.inl ⟨.node l z0 r, r1, rfl, rfl⟩))
      simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred, Heap.rd_some hnp, hpp,
        Heap.rd_some hng, hgl]
    | R l2 g c2 =>
      obtain ⟨ng, hng, -, hgl, -⟩ := hc1
      have hne : l2.ptr ≠ some p0 := by
        intro e; have := Bt.ptr_mem e
        simp [List.nodup_append, List.nodup_cons] at hnd; grind
      refine insFix_of_hand (g := g) ?_ (by simp [Ctx.toList_fill])
        (insFixHand_spec false (c := c2) (P := .node (.node l z0 r) p0 r1) (U := l2) ht
          (Or.inr ⟨.node l z0 r, r1, rfl, rfl⟩))
      simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred, Heap.rd_some hnp, hpp,
        Heap.rd_some hng, hgl, Ne.symm hne]
  | R l1 p0 c1 =>
    obtain ⟨np, hnp, hpp, hpl, hpr, hl1, hc1⟩ := hc
    cases hred : np.red
    · exact retH (by simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred])
    cases c1 with
    | top =>
      exact retH (by simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred,
        Heap.rd_some hnp, hpp])
    | L c2 g r2 =>
      obtain ⟨ng, hng, -, hgl, -⟩ := hc1
      refine insFix_of_hand (g := g) ?_ (by simp [Ctx.toList_fill])
        (insFixHand_spec true (c := c2) (P := .node l1 p0 (.node l z0 r)) (U := r2) ht
          (Or.inr ⟨.node l z0 r, l1, rfl, rfl⟩))
      simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred, Heap.rd_some hnp, hpp,
        Heap.rd_some hng, hgl]
    | R l2 g c2 =>
      obtain ⟨ng, hng, -, hgl, -⟩ := hc1
      have hne : l2.ptr ≠ some p0 := by
        intro e; have := Bt.ptr_mem e
        simp [List.nodup_append, List.nodup_cons] at hnd; grind
      refine insFix_of_hand (g := g) ?_ (by simp [Ctx.toList_fill])
        (insFixHand_spec false (c := c2) (P := .node l1 p0 (.node l z0 r)) (U := l2) ht
          (Or.inl ⟨.node l z0 r, l1, rfl, rfl⟩))
      simp [insFixBody, Heap.rd_some hnz, hzp, Heap.rdRed_some hnp, hred, Heap.rd_some hnp, hpp,
        Heap.rd_some hng, hgl, Ne.symm hne]

/-- **`ins_fix` keeps the shape.** From any tree node, for any fuel, the
fix-up returns a heap holding a tree with the same in-order list, changing
nothing outside it and no key. -/
theorem insFixF_shape {H : Heap α} {xs : List α} {z : α} (hs : Shape H xs) (hz : z ∈ xs) :
    ∃ H', insFixF H (some z) = some H' ∧ Shape H' xs ∧ Frame H H' xs := by
  obtain ⟨t, ht, rfl⟩ := hs
  refine loopN_inv insFixBody (fun s => some s.1)
    (fun s => IsTree s.1 t ∧ (∃ z0, s.2 = some z0 ∧ z0 ∈ t.toList) ∧ Frame H s.1 t.toList)
    (fun H' => Shape H' t.toList ∧ Frame H H' t.toList) ?_ ?_ (H.cnt + 1) (H, some z)
    ⟨ht, ⟨z, rfl, hz⟩, Frame.refl _ _⟩
  · rintro ⟨H1, z1⟩ ⟨ht1, ⟨z0, rfl, hz0⟩, hf1⟩
    rcases insFixBody_spec ht1 hz0 with ⟨H', h, ⟨t', ht', e⟩, hf⟩ | ⟨H', g, h, ht', hg, hf⟩
    · exact Or.inl ⟨H', h, ⟨t', ht', e⟩, hf1.trans hf⟩
    · exact Or.inr ⟨(H', some g), h, ht', ⟨g, rfl, hg⟩, hf1.trans hf⟩
  · rintro ⟨H1, z1⟩ ⟨ht1, -, hf1⟩
    exact ⟨H1, rfl, ⟨t, ht1, rfl⟩, hf1⟩


/-! ## Place -/

theorem ptr_fill_same (c : Ctx α) {s s' : Bt α} (h : s.ptr = s'.ptr) :
    (c.fill s).ptr = (c.fill s').ptr := by
  by_cases hc : c = .top
  · subst hc; exact h
  · exact Ctx.ptr_fill_ne_top c hc s s'

theorem sorted_node_fill {N : α → Option (Node α)} {c : Ctx α} {l r : Bt α} {a : α}
    (h : Sorted N (c.fill (.node l a r)).toList) :
    (∀ b ∈ l.toList, keyOf N b ≤ keyOf N a) ∧ (∀ b ∈ r.toList, keyOf N a ≤ keyOf N b) := by
  unfold Sorted at h
  rw [Ctx.toList_fill, List.pairwise_append, List.pairwise_append] at h
  obtain ⟨⟨-, h2, -⟩, -⟩ := h
  rw [Bt.toList_node, List.pairwise_append, List.pairwise_cons] at h2
  obtain ⟨-, ⟨ha, -⟩, hx⟩ := h2
  exact ⟨fun b hb => hx b hb a (by simp), ha⟩

theorem sorted_insert {N : α → Option (Node α)} {pre post : List α} {x : α}
    (h : Sorted N (pre ++ post)) (hp : ∀ b ∈ pre, keyOf N b ≤ keyOf N x)
    (hq : ∀ b ∈ post, keyOf N x ≤ keyOf N b) : Sorted N (pre ++ x :: post) := by
  unfold Sorted at *
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_cons.mpr ⟨hq, h.2.1⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with e | hb
  · subst e; exact hp a ha
  · exact h.2.2 a ha b hb

/-- Linking a fresh leaf `x` under hand `d` of `a`, whose `d`-child is empty. -/
theorem link_spec (d : Bool) {H : Heap α} {c : Ctx α} {R : Bt α} {a x : α} {n : Node α}
    (ht : IsTree H (c.fill (Bt.mk d .leaf a R))) (hx : H.nodes x = some n)
    (hxl : n.left = none) (hxr : n.right = none)
    (hxt : x ∉ (c.fill (Bt.mk d .leaf a R)).toList)
    (hsort : Sorted H.nodes (c.fill (Bt.mk d (.node .leaf x .leaf) a R)).toList) :
    ∃ H1 H2, H.wr (some a) (kid d) (some x) = some H1 ∧
      H1.wr (some x) .parent (some a) = some H2 ∧
      IsTree H2 (c.fill (Bt.mk d (.node .leaf x .leaf) a R)) ∧
      Frame H H2 (x :: (c.fill (Bt.mk d .leaf a R)).toList) := by
  obtain ⟨hrep, hroot, hnd, -⟩ := ht
  rw [rep_fill, Bt.ptr_mk, rep_mk] at hrep
  obtain ⟨hc, na, hna, hap, had, hau, -, hR⟩ := hrep
  have hnd' := hnd
  rw [Ctx.toList_fill] at hnd' hxt
  have hxa : x ≠ a := fun e => hxt (by subst e; cases d <;> simp [Bt.mk])
  have hxR : x ∉ R.toList := fun h => hxt (by cases d <;> simp [Bt.mk, h])
  have hxc : x ∉ c.pre ++ c.post := fun h => hxt (by simp at h ⊢; rcases h with h | h <;> simp [h])
  have hfacts : a ∉ R.toList ∧ a ∉ c.pre ++ c.post ∧ ∀ b ∈ R.toList, b ∉ c.pre ++ c.post := by
    cases d <;> simp [Bt.mk, List.nodup_append, List.nodup_cons] at hnd' <;>
      refine ⟨?_, ?_, ?_⟩ <;> (try simp) <;> grind
  obtain ⟨haR, hac, hRc⟩ := hfacts
  let H1 : Heap α := { H with nodes := upd H.nodes a (some (na.set (kid d) (some x))) }
  have hx1 : H1.nodes x = some n := by simp only [H1]; rw [upd_other _ _ hxa]; exact hx
  let H2 : Heap α := { H1 with nodes := upd H1.nodes x (some (n.set .parent (some a))) }
  have hfr : ∀ b, b ≠ a → b ≠ x → H2.nodes b = H.nodes b := by
    intro b h1 h2; simp only [H2, H1]; rw [upd_other _ _ h2, upd_other _ _ h1]
  refine ⟨H1, H2, Heap.wr_some hna _ _, Heap.wr_some hx1 _ _, ⟨?_, ?_, ?_, ?_⟩,
    ⟨((keysEq_upd hna (by simp)).trans (keysEq_upd hx1 (by simp))), fun b hb => ?_, rfl⟩⟩
  · rw [rep_fill, Bt.ptr_mk, rep_mk]
    refine ⟨crep_congr _ c _ (fun b hb => lk_of_eq (hfr b (fun e => hac (e ▸ hb))
      (fun e => hxc (e ▸ hb)))) hc, ?_⟩
    refine ⟨na.set (kid d) (some x), ?_, by rw [Node.parent_set_kid]; exact hap,
      by rw [Node.get_set_self]; rfl, by rw [Node.get_set_ne _ (kid_ne_not d)]; exact hau,
      ⟨n.set .parent (some a), upd_same .., rfl, by simp [hxl], by simp [hxr], trivial, trivial⟩,
      rep_congr R _ (fun b hb => lk_of_eq (hfr b (fun e => haR (e ▸ hb))
        (fun e => hxR (e ▸ hb)))) hR⟩
    simp only [H2, H1]; rw [upd_other _ _ (Ne.symm hxa)]; exact upd_same ..
  · rw [show H2.root = H.root from rfl, hroot]; exact ptr_fill_same c (by simp)
  · rw [Ctx.toList_fill]
    cases d <;> simp [Bt.mk, List.nodup_append, List.nodup_cons] at hnd' ⊢ <;> grind
  · exact sorted_keys (fun b _ => ((keysEq_upd hna (by simp)).trans
      (keysEq_upd hx1 (by simp))) b) hsort
  · exact hfr b (fun e => hb (by simp [e]; cases d <;> simp [Ctx.toList_fill, Bt.mk]))
      (fun e => hb (by simp [e]))

/-- `place`'s loop invariant at bound `m`: the heap is the prepared one, `cur`
is the root `a` of a subtree of `t` whose context lies on the correct sides of
the key `kx`, and `nb` is the nearest context node on the wanted side. -/
def PlaceInv (ws : Bool) (H4 : Heap α) (t : Bt α) (kx : Nat) (m : Nat)
    (s : Heap α × Option α × Option α) : Prop :=
  s.1 = H4 ∧ ∃ (c : Ctx α) (l : Bt α) (a : α) (r : Bt α), t = c.fill (.node l a r) ∧
    s.2.1 = some a ∧
    (∀ b ∈ c.pre, keyOf H4.nodes b ≤ kx) ∧ (∀ b ∈ c.post, kx < keyOf H4.nodes b) ∧
    s.2.2 = (if ws then c.post.head? else c.pre.getLast?) ∧ (Bt.node l a r).size ≤ m

/-- What `place` returns: the new tree's in-order list is `xs` with `x`
spliced between `pre` (smaller keys) and `post` (larger keys), and the
neighbour is the first of `post` (successor) or the last of `pre`. -/
def PlacePost (ws : Bool) (H4 : Heap α) (t : Bt α) (x : α) (kx : Nat)
    (r : Heap α × Option α) : Prop :=
  ∃ pre post, t.toList = pre ++ post ∧ Shape r.1 (pre ++ x :: post) ∧
    (∀ b ∈ pre, keyOf H4.nodes b ≤ kx) ∧ (∀ b ∈ post, kx < keyOf H4.nodes b) ∧
    r.2 = (if ws then post.head? else pre.getLast?) ∧ Frame H4 r.1 (x :: t.toList)

theorem placeBody_spec (ws : Bool) {H4 : Heap α} {t : Bt α} {x : α} {n : Node α}
    (ht : IsTree H4 t) (hx : H4.nodes x = some n) (hxl : n.left = none) (hxr : n.right = none)
    (hxt : x ∉ t.toList) :
    ∀ m s, PlaceInv ws H4 t n.key m s →
      (∃ r, placeBody ws (some x) s = some (.ret r) ∧ PlacePost ws H4 t x n.key r) ∨
      (∃ s' m', placeBody ws (some x) s = some (.next s') ∧ m' < m ∧
        PlaceInv ws H4 t n.key m' s') := by
  rintro m ⟨H', cur, nb⟩ ⟨hH, c, l, a, r, rfl, rfl, hpre, hpost, hnb, hm⟩
  simp only at hH
  subst H'
  have hrep := ht.rep
  rw [rep_fill, Bt.ptr_node, rep_node] at hrep
  obtain ⟨hc, na, hna, hap, hal, har, hl, hr⟩ := hrep
  have hka : keyOf H4.nodes a = na.key := by simp [keyOf, hna]
  have ham : a ∈ (c.fill (.node l a r)).toList := mem_fill_of_mem (by simp)
  obtain ⟨hlk, hrk⟩ := sorted_node_fill ht.sorted
  have hsorted := ht.sorted
  unfold Sorted at hsorted
  have hkx : keyOf H4.nodes x = n.key := by simp [keyOf, hx]
  by_cases hlt : n.key < na.key
  · -- go left
    cases l with
    | leaf =>
      left
      have hsort' : Sorted H4.nodes (c.fill (Bt.mk true (.node .leaf x .leaf) a r)).toList := by
        rw [Ctx.toList_fill]
        have : (c.fill (.node .leaf a r)).toList = c.pre ++ (a :: r.toList ++ c.post) := by
          rw [Ctx.toList_fill]; simp
        have hs := ht.sorted; rw [this] at hs
        have := sorted_insert (x := x) hs (by rw [hkx]; exact hpre)
          (by rw [hkx]; intro b hb; simp at hb; rcases hb with e | hb | hb
              · subst e; omega
              · have := hrk b hb; omega
              · exact Nat.le_of_lt (hpost b hb))
        simpa [Bt.mk] using this
      obtain ⟨H1, H2, h1, h2, ht2, hf2⟩ := link_spec true ht hx hxl hxr hxt hsort'
      refine ⟨(H2, if ws then some a else nb), ?_, c.pre, a :: r.toList ++ c.post, ?_,
        ⟨_, ht2, ?_⟩, hpre, ?_, ?_, hf2⟩
      · simp only [placeBody, Heap.rdKey_some hx, Heap.rdKey_some hna, hlt, if_true,
          Heap.rd_some hna, Node.get_left, hal, Bt.ptr_leaf, Option.bind_eq_bind,
          Option.bind_some]
        simp only [kid_true] at h1
        simp [h1, h2]
      · rw [Ctx.toList_fill]; simp
      · rw [Ctx.toList_fill]; simp [Bt.mk]
      · intro b hb; simp at hb; rcases hb with e | hb | hb
        · subst e; omega
        · have := hrk b hb; omega
        · exact hpost b hb
      · cases ws <;> simp at hnb ⊢ <;> simp [hnb]
    | node l1 b l2 =>
      right
      refine ⟨(H4, some b, if ws then some a else nb), (Bt.node l1 b l2).size, ?_, ?_,
        rfl, .L c a r, l1, b, l2, rfl, rfl, hpre, ?_, ?_, Nat.le_refl _⟩
      · simp only [placeBody, Heap.rdKey_some hx, Heap.rdKey_some hna, hlt, if_true,
          Heap.rd_some hna, Node.get_left, hal, Bt.ptr_node, Option.bind_eq_bind,
          Option.bind_some]
        simp
      · simp only [Bt.size] at hm ⊢; omega
      · intro b' hb; simp at hb; rcases hb with e | hb | hb
        · subst e; omega
        · have := hrk b' hb; omega
        · exact hpost b' hb
      · cases ws <;> simp at hnb ⊢ <;> simp [hnb]
  · -- go right: the key is at least the node's
    have hgt : na.key ≤ n.key := by omega
    cases r with
    | leaf =>
      left
      have hsort' : Sorted H4.nodes (c.fill (Bt.mk false (.node .leaf x .leaf) a l)).toList := by
        rw [Ctx.toList_fill]
        have : (c.fill (.node l a .leaf)).toList = (c.pre ++ l.toList ++ [a]) ++ c.post := by
          rw [Ctx.toList_fill]; simp
        have hs := ht.sorted; rw [this] at hs
        have := sorted_insert (x := x) hs
          (by rw [hkx]; intro b hb; simp at hb; rcases hb with hb | hb | e
              · exact hpre b hb
              · have := hlk b hb; omega
              · subst e; omega)
          (by rw [hkx]; exact fun b hb => Nat.le_of_lt (hpost b hb))
        simpa [Bt.mk] using this
      have ht' : IsTree H4 (c.fill (Bt.mk false .leaf a l)) := ht
      obtain ⟨H1, H2, h1, h2, ht2, hf2⟩ := link_spec false ht' hx hxl hxr hxt hsort'
      refine ⟨(H2, if ws then nb else some a), ?_, c.pre ++ l.toList ++ [a], c.post, ?_,
        ⟨_, ht2, ?_⟩, ?_, hpost, ?_, hf2⟩
      · simp only [placeBody, Heap.rdKey_some hx, Heap.rdKey_some hna, hlt, if_false,
          Heap.rd_some hna, Node.get_right, har, Bt.ptr_leaf, Option.bind_eq_bind,
          Option.bind_some]
        simp only [kid_false] at h1
        simp [h1, h2]
      · rw [Ctx.toList_fill]; simp
      · rw [Ctx.toList_fill]; simp [Bt.mk]
      · intro b hb; simp at hb; rcases hb with hb | hb | e
        · exact hpre b hb
        · have := hlk b hb; omega
        · subst e; omega
      · cases ws <;> simp at hnb ⊢ <;> simp [hnb]
    | node r1 b r2 =>
      right
      refine ⟨(H4, some b, if ws then nb else some a), (Bt.node r1 b r2).size, ?_, ?_,
        rfl, .R l a c, r1, b, r2, rfl, rfl, ?_, hpost, ?_, Nat.le_refl _⟩
      · simp only [placeBody, Heap.rdKey_some hx, Heap.rdKey_some hna, hlt, if_false,
          Heap.rd_some hna, Node.get_right, har, Bt.ptr_node, Option.bind_eq_bind,
          Option.bind_some]
        simp
      · simp only [Bt.size] at hm ⊢; omega
      · intro b' hb; simp at hb; rcases hb with hb | hb | e
        · exact hpre b' hb
        · have := hlk b' hb; omega
        · subst e; omega
      · cases ws <;> simp at hnb ⊢ <;> simp [hnb]

/-- `place`'s preparation of `x`: links cleared, red. -/
theorem placeInit {H : Heap α} {x : α} {nx : Node α} (hx : H.nodes x = some nx) :
    ∃ H1 H2 H3 H4, H.wr (some x) .left none = some H1 ∧ H1.wr (some x) .right none = some H2 ∧
      H2.wr (some x) .parent none = some H3 ∧ H3.wrRed (some x) true = some H4 ∧
      H4.nodes x = some { nx with left := none, right := none, parent := none, red := true } ∧
      (∀ a, a ≠ x → H4.nodes a = H.nodes a) ∧ H4.root = H.root ∧ KeysEq H H4 ∧
      H4.cnt = H.cnt := by
  let n1 := nx.set .left none
  let n2 := n1.set .right none
  let n3 := n2.set .parent none
  let H1 : Heap α := { H with nodes := upd H.nodes x (some n1) }
  let H2 : Heap α := { H1 with nodes := upd H1.nodes x (some n2) }
  let H3 : Heap α := { H2 with nodes := upd H2.nodes x (some n3) }
  let H4 : Heap α := { H3 with nodes := upd H3.nodes x (some { n3 with red := true }) }
  have h1 : H1.nodes x = some n1 := upd_same ..
  have h2 : H2.nodes x = some n2 := upd_same ..
  have h3 : H3.nodes x = some n3 := upd_same ..
  refine ⟨H1, H2, H3, H4, Heap.wr_some hx _ _, Heap.wr_some h1 _ _, Heap.wr_some h2 _ _,
    Heap.wrRed_some h3 _, upd_same .., ?_, rfl, ?_, rfl⟩
  · intro a ha; simp only [H4, H3, H2, H1]; rw [upd_other _ _ ha, upd_other _ _ ha,
      upd_other _ _ ha, upd_other _ _ ha]
  · intro a
    by_cases e : a = x
    · subst e; simp [keyOf, hx, H4, H3, H2, H1, n3, n2, n1]
    · simp only [keyOf, H4, H3, H2, H1]; rw [upd_other _ _ e, upd_other _ _ e,
        upd_other _ _ e, upd_other _ _ e]

/-- **Place.** Linking a fresh node `x` (resolved, not in the tree, key not
in the tree) puts it at its sorted position — between `pre`, the nodes with
smaller keys, and `post`, those with larger — and returns its in-order
successor (`ws = true`) or predecessor, `NULL` if none. The descent leaves
within `cnt + 1` iterations when `cnt` counts at least the tree. -/
theorem placeF_shape (ws : Bool) {H : Heap α} {xs : List α} {x : α} {nx : Node α}
    (hs : Shape H xs) (hx : H.nodes x = some nx) (hxs : x ∉ xs) (hcnt : xs.length ≤ H.cnt) :
    ∃ H' nb, placeF ws H (some x) = some (H', nb) ∧
      ∃ pre post, xs = pre ++ post ∧ Shape H' (pre ++ x :: post) ∧
        (∀ a ∈ pre, keyOf H.nodes a ≤ nx.key) ∧ (∀ a ∈ post, nx.key < keyOf H.nodes a) ∧
        nb = (if ws then post.head? else pre.getLast?) ∧ Frame H H' (x :: xs) := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨H1, H2, H3, H4, e1, e2, e3, e4, hx4, hfr4, hr4, hk4, hc4⟩ := placeInit hx
  have hag : ∀ a ∈ t.toList, (H4.nodes a).map Node.lk = (H.nodes a).map Node.lk :=
    fun a ha => lk_of_eq (hfr4 a (fun e => hxs (e ▸ ha)))
  have ht4 : IsTree H4 t := isTree_congr ht hag hr4
  have hf4 : Frame H H4 (x :: t.toList) :=
    ⟨hk4, fun a ha => hfr4 a (fun e => ha (by simp [e])), hc4⟩
  have hkeys : ∀ a, keyOf H4.nodes a = keyOf H.nodes a := hk4
  cases t with
  | leaf =>
    have hroot : H4.root = none := by rw [hr4, ht.root]; rfl
    refine ⟨H4.setRoot (some x), none, ?_, [], [], rfl, ⟨.node .leaf x .leaf, ⟨?_, rfl, by simp,
      by simp [Sorted]⟩, rfl⟩, by simp, by simp, by cases ws <;> rfl, ?_⟩
    · simp only [placeF, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some, hroot]; rfl
    · exact ⟨_, hx4, rfl, rfl, rfl, trivial, trivial⟩
    · exact ⟨hf4.keys, hf4.out, hf4.cnt⟩
  | node l a r =>
    have hroot : H4.root = some a := by rw [hr4, ht.root]; rfl
    let n4 : Node α := { nx with left := none, right := none, parent := none, red := true }
    obtain ⟨res, hres, pre, post, e, hsh, hp, hq, hnb, hf⟩ :=
      loopN_bound (placeBody ws (some x)) (fun s => some (s.1, s.2.2))
        (PlaceInv ws H4 (.node l a r) n4.key) (PlacePost ws H4 (.node l a r) x n4.key)
        (placeBody_spec ws ht4 hx4 rfl rfl hxs)
        (H4.cnt + 1) (Bt.node l a r).size (H4, some a, none)
        ⟨rfl, .top, l, a, r, rfl, rfl, by simp, by simp, by cases ws <;> rfl, Nat.le_refl _⟩
        (by rw [hc4, Bt.size_eq_length]; omega)
    refine ⟨res.1, res.2, ?_, pre, post, e, hsh, fun b hb => (hkeys b) ▸ hp b hb,
      fun b hb => (hkeys b) ▸ hq b hb, hnb, hf4.trans hf⟩
    simp only [placeF, e1, e2, e3, e4, Option.bind_eq_bind, Option.bind_some, hroot]
    simp [hres]


/-! ## The whole insert -/

/-- A non-empty tree has its root among its nodes. -/
theorem isTree_root_mem {H : Heap α} {t : Bt α} (ht : IsTree H t) (hne : t.toList ≠ []) :
    ∃ r0, H.root = some r0 ∧ r0 ∈ t.toList := by
  cases t with
  | leaf => exact absurd rfl hne
  | node l a r => exact ⟨a, ht.root, by simp⟩

/-- **Insert** (`Tree.insertStmts`: `place`, `ins_fix`, root black): the tree
after holds `xs` with `x` at its sorted position, and the returned neighbour
is `place`'s. -/
theorem insertF_shape (ws : Bool) {H : Heap α} {xs : List α} {x : α} {nx : Node α}
    (hs : Shape H xs) (hx : H.nodes x = some nx) (hxs : x ∉ xs) (hcnt : xs.length ≤ H.cnt) :
    ∃ H' nb, insertF ws H (some x) = some (H', nb) ∧
      ∃ pre post, xs = pre ++ post ∧ Shape H' (pre ++ x :: post) ∧
        (∀ a ∈ pre, keyOf H.nodes a ≤ nx.key) ∧ (∀ a ∈ post, nx.key < keyOf H.nodes a) ∧
        nb = (if ws then post.head? else pre.getLast?) ∧ Frame H H' (x :: xs) := by
  obtain ⟨H1, nb, h1, pre, post, e, hs1, hp, hq, hnb, hf1⟩ := placeF_shape ws hs hx hxs hcnt
  obtain ⟨H2, h2, ⟨t2, ht2, e2⟩, hf2⟩ := insFixF_shape (z := x) hs1 (by simp)
  obtain ⟨r0, hr0, hr0m⟩ := isTree_root_mem ht2 (by rw [e2]; simp)
  obtain ⟨H3, h3, ht3, hf3, -⟩ := wrRed_tree false ht2 hr0m
  have hsub : ∀ a ∈ pre ++ x :: post, a ∈ x :: xs := by
    intro a ha; rw [e]; simp at ha ⊢; rcases ha with ha | ha | ha <;> simp [ha]
  refine ⟨H3, nb, ?_, pre, post, e, ⟨t2, ht3, e2⟩, hp, hq, hnb,
    hf1.trans ((hf2.mono hsub).trans (hf3.mono (fun a ha => hsub a (e2 ▸ ha))))⟩
  simp only [insertF, h1, h2, hr0, h3, Option.bind_eq_bind, Option.bind_some]
  rfl


/-! ## Find, min, transplant -/

/-- The row of a node, read through any context. -/
theorem node_of_fill {H : Heap α} {c : Ctx α} {l r : Bt α} {a : α}
    (ht : IsTree H (c.fill (.node l a r))) :
    ∃ n, H.nodes a = some n ∧ n.parent = c.par none ∧ n.left = l.ptr ∧ n.right = r.ptr := by
  have h := ht.rep
  rw [rep_fill, Bt.ptr_node, rep_node] at h
  obtain ⟨-, n, h1, h2, h3, h4, -⟩ := h
  exact ⟨n, h1, h2, h3, h4⟩

theorem node_of_fill_mk (d : Bool) {H : Heap α} {c : Ctx α} {l r : Bt α} {a : α}
    (ht : IsTree H (c.fill (Bt.mk d l a r))) :
    ∃ n, H.nodes a = some n ∧ n.parent = c.par none ∧ n.get (kid d) = l.ptr ∧
      n.get (kid !d) = r.ptr := by
  have h := ht.rep
  rw [rep_fill, Bt.ptr_mk, rep_mk] at h
  obtain ⟨-, n, h1, h2, h3, h4, -⟩ := h
  exact ⟨n, h1, h2, h3, h4⟩

theorem find_cons_append {p : α → Bool} {l r : List α} {a : α} (hl : ∀ b ∈ l, p b = false) :
    (l ++ a :: r).find? p = if p a then some a else r.find? p := by
  rw [List.find?_append, List.find?_eq_none.mpr (by simpa using hl)]
  cases h : p a <;> simp [List.find?_cons, h]

/-- The lower-bound walk's predicate: key at least `k`. -/
abbrev Ge (H : Heap α) (k : Nat) (b : α) : Bool := decide (k ≤ keyOf H.nodes b)

def LbInv (H : Heap α) (t : Bt α) (k : Nat) (m : Nat) (s0 : Option α × Option α) : Prop :=
  ∃ (c : Ctx α) (s : Bt α), t = c.fill s ∧ s0.1 = s.ptr ∧ s.size ≤ m ∧
    t.toList.find? (Ge H k) = (s.toList.find? (Ge H k)).or s0.2

theorem lbBody_spec {H : Heap α} {t : Bt α} (ht : IsTree H t) (k : Nat) :
    ∀ m s0, LbInv H t k m s0 →
      (∃ r, lbBody H k s0 = some (.ret r) ∧ r = t.toList.find? (Ge H k)) ∨
      (∃ s0' m', lbBody H k s0 = some (.next s0') ∧ m' < m ∧ LbInv H t k m' s0') := by
  rintro m ⟨cur, best⟩ ⟨c, s, rfl, hcur, hm, hf⟩
  simp only at hcur hf
  subst hcur
  cases s with
  | leaf => left; exact ⟨best, by simp [lbBody], by rw [hf]; rfl⟩
  | node l a r =>
    obtain ⟨n, hn, -, hl, hr⟩ := node_of_fill ht
    obtain ⟨hlk, -⟩ := sorted_node_fill ht.sorted
    have hka : keyOf H.nodes a = n.key := by simp [keyOf, hn]
    right
    by_cases hlt : n.key < k
    · refine ⟨(r.ptr, best), r.size, by simp [lbBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hr],
        by simp [Bt.size] at hm; omega, .R l a c, r, rfl, rfl, Nat.le_refl _, ?_⟩
      rw [hf, Bt.toList_node, find_cons_append (fun b hb => by have := hlk b hb; simp; omega)]
      have : Ge H k a = false := by simp [Ge, hka]; omega
      simp [this]
    · refine ⟨(l.ptr, some a), l.size, by simp [lbBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hl],
        by simp [Bt.size] at hm; omega, .L c a r, l, rfl, rfl, Nat.le_refl _, ?_⟩
      have : Ge H k a = true := by simp [Ge, hka]; omega
      rw [hf, Bt.toList_node, List.find?_append, List.find?_cons, this]
      cases l.toList.find? (Ge H k) <;> rfl

/-- **FirstGe.** On a tree whose size `cnt` counts, the lower-bound walk
returns the first node of `xs` whose key is at least `k`. -/
theorem lbF_eq {H : Heap α} {xs : List α} (hs : Shape H xs) (hcnt : xs.length ≤ H.cnt)
    (k : Nat) : lbF H k = some (xs.find? (Ge H k)) := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨r, h, rfl⟩ := loopN_bound (lbBody H k) (fun s => some s.2) (LbInv H t k)
    (fun r => r = t.toList.find? (Ge H k)) (lbBody_spec ht k) (H.cnt + 1) t.size (H.root, none)
    ⟨.top, t, rfl, ht.root, Nat.le_refl _, by simp⟩ (by rw [Bt.size_eq_length]; omega)
  exact h

/-- Invariant for single-pointer `lbLeafBody`: `cur` is the root of the current
non-empty subtree, every node in `c.pre` has key `< k`, and the first node of
`c.post` (if any) has key `≥ k`. -/
def LbLeafInv (H : Heap α) (t : Bt α) (k : Nat) (m : Nat) (cur : α) : Prop :=
  ∃ (c : Ctx α) (l r : Bt α), t = c.fill (.node l cur r) ∧ (Bt.node l cur r).size ≤ m ∧
    (∀ b ∈ c.pre, Ge H k b = false) ∧
    (∀ b, c.post.head? = some b → Ge H k b = true)

/-- Postcondition of `lbLeafBody` on a non-empty tree `t`. -/
def LbLeafPost (H : Heap α) (t : Bt α) (k : Nat) : α × Bool → Prop
  | (a, false) => a ∈ t.toList ∧ t.toList.find? (Ge H k) = some a
  | (a, true) => ∃ pre suf, t.toList = pre ++ a :: suf ∧ t.toList.find? (Ge H k) = suf.head?

theorem lbLeafBody_spec {H : Heap α} {t : Bt α} (ht : IsTree H t) (k : Nat) :
    ∀ m cur, LbLeafInv H t k m cur →
      (∃ res, lbLeafBody H k cur = some (.ret res) ∧ LbLeafPost H t k res) ∨
      (∃ cur' m', lbLeafBody H k cur = some (.next cur') ∧ m' < m ∧ LbLeafInv H t k m' cur') := by
  rintro m a ⟨c, l, r, rfl, hm, hpre, hpost⟩
  obtain ⟨n, hn, -, hl, hr⟩ := node_of_fill ht
  obtain ⟨hlk, -⟩ := sorted_node_fill ht.sorted
  have hka : keyOf H.nodes a = n.key := by simp [keyOf, hn]
  by_cases hlt : n.key < k
  · have hga : Ge H k a = false := by simp [Ge, hka]; omega
    have hgl : ∀ b ∈ l.toList, Ge H k b = false := fun b hb => by
      have := hlk b hb; simp [Ge]; omega
    cases r with
    | leaf =>
      left
      refine ⟨(a, true), by simp [lbLeafBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hr], ?_⟩
      refine ⟨c.pre ++ l.toList, c.post, by simp [Ctx.toList_fill, List.append_assoc], ?_⟩
      have hlist : (c.fill (.node l a .leaf)).toList = (c.pre ++ l.toList) ++ a :: c.post := by
        simp [Ctx.toList_fill, List.append_assoc]
      rw [hlist, find_cons_append (fun b hb => by
        rcases List.mem_append.mp hb with h | h
        · exact hpre b h
        · exact hgl b h)]
      simp only [hga, Bool.false_eq_true, ↓reduceIte]
      cases hp : c.post with
      | nil => rfl
      | cons b rest =>
        have hgb : Ge H k b = true := hpost b (by simp [hp])
        simp [hgb]
    | node rl ra rr =>
      right
      refine ⟨ra, (Bt.node rl ra rr).size, by simp [lbLeafBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hr],
        by simp [Bt.size] at hm ⊢; omega, .R l a c, rl, rr, rfl, Nat.le_refl _, ?_, hpost⟩
      intro b hb
      simp only [Ctx.pre_R, List.mem_append, List.mem_singleton] at hb
      rcases hb with (h | h) | rfl
      · exact hpre b h
      · exact hgl b h
      · exact hga
  · have hga : Ge H k a = true := by simp [Ge, hka]; omega
    cases l with
    | leaf =>
      left
      refine ⟨(a, false), by simp [lbLeafBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hl], ?_⟩
      refine ⟨by simp [Ctx.toList_fill], ?_⟩
      have hlist : (c.fill (.node .leaf a r)).toList = c.pre ++ a :: (r.toList ++ c.post) := by
        simp [Ctx.toList_fill, List.append_assoc]
      rw [hlist, find_cons_append hpre]
      simp [hga]
    | node ll la lr =>
      right
      refine ⟨la, (Bt.node ll la lr).size, by simp [lbLeafBody, Heap.rdKey_some hn, hlt, Heap.rd_some hn, hl],
        by simp [Bt.size] at hm ⊢; omega, .L c a r, ll, lr, rfl, Nat.le_refl _, hpre, ?_⟩
      intro b hb
      simp only [Ctx.post_L, List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; exact hga

/-- Single-pointer `LowerBound` specification on a valid tree. -/
theorem lbLeafF_eq {H : Heap α} {xs : List α} (hs : Shape H xs) (hcnt : xs.length ≤ H.cnt) (k : Nat) :
    ∃ res, lbLeafF H k = some res ∧
      match res with
      | none => xs = [] ∧ xs.find? (Ge H k) = none
      | some (a, false) => a ∈ xs ∧ xs.find? (Ge H k) = some a
      | some (a, true) => ∃ pre suf, xs = pre ++ a :: suf ∧ xs.find? (Ge H k) = suf.head? := by
  obtain ⟨t, ht, rfl⟩ := hs
  cases t with
  | leaf =>
    refine ⟨none, by simp [lbLeafF, ht.root], rfl, rfl⟩
  | node l rt r =>
    have hrt : H.root = some rt := ht.root
    obtain ⟨res, hloop, hpost⟩ := loopN_bound (lbLeafBody H k) (fun cur => some (cur, false))
      (LbLeafInv H (.node l rt r) k) (LbLeafPost H (.node l rt r) k) (lbLeafBody_spec ht k)
      (H.cnt + 1) (Bt.node l rt r).size rt
      ⟨.top, l, r, rfl, Nat.le_refl _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      (by rw [Bt.size_eq_length]; omega)
    refine ⟨some res, by simp [lbLeafF, hrt, hloop], ?_⟩
    cases res with
    | mk a b => cases b <;> exact hpost

/-- On a sorted list, the first element whose key is at least `k`, if its key
is `k`, is the first element of key `k`; otherwise there is none. -/
theorem find_eq_of_lb {N : α → Option (Node α)} {xs : List α} (hs : Sorted N xs) (k : Nat) :
    ((xs.find? (fun b => decide (k ≤ keyOf N b))).filter (fun b => keyOf N b == k)) =
      xs.find? (fun b => keyOf N b == k) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold Sorted at hs
    rw [List.pairwise_cons] at hs
    by_cases h1 : k ≤ keyOf N a
    · by_cases h2 : keyOf N a = k
      · simp [List.find?_cons, h1, h2]
      · have hnone : xs.find? (fun b => keyOf N b == k) = none := by
          rw [List.find?_eq_none]; intro b hb; have := hs.1 b hb; simp; omega
        simp [List.find?_cons, h1, h2, hnone]
    · have h2 : ¬ keyOf N a = k := by omega
      simp [List.find?_cons, h1, h2, ih hs.2]

/-- **Min.** From the root of a non-empty subtree, `min` walks left to its
leftmost node `y` (the subtree is `c'.fill (y (leaf, C))` with `c'` all left
steps), within `cnt + 1` iterations. -/
theorem minF_spec {H : Heap α} {c : Ctx α} {s : Bt α} (ht : IsTree H (c.fill s))
    (hs : s ≠ .leaf) (hcnt : (c.fill s).toList.length ≤ H.cnt) :
    ∃ (c' : Ctx α) (C : Bt α) (y : α), s = c'.fill (.node .leaf y C) ∧ c'.AllL ∧
      minF H s.ptr = some (some y) := by
  have hsz : s.size ≤ (c.fill s).toList.length := by
    rw [Ctx.toList_fill, Bt.size_eq_length]; simp; omega
  obtain ⟨r, h, c', C, y, e, hl, rfl⟩ := loopN_bound (minBody H) (fun cur => some cur)
    (fun m cur => ∃ (c' : Ctx α) (l : Bt α) (a : α) (r : Bt α), s = c'.fill (.node l a r) ∧
      c'.AllL ∧ cur = some a ∧ (Bt.node l a r).size ≤ m)
    (fun r => ∃ (c' : Ctx α) (C : Bt α) (y : α), s = c'.fill (.node .leaf y C) ∧ c'.AllL ∧
      r = some y)
    (by
      rintro m cur ⟨c', l, a, r, rfl, hl, rfl, hm⟩
      have ht' : IsTree H ((c'.comp c).fill (.node l a r)) := by rw [Ctx.fill_comp]; exact ht
      obtain ⟨n, hn, -, hnl, -⟩ := node_of_fill ht'
      cases l with
      | leaf => exact Or.inl ⟨some a, by simp [minBody, Heap.rd_some hn, hnl], c', r, a, rfl, hl,
          rfl⟩
      | node l1 b l2 =>
        exact Or.inr ⟨some b, (Bt.node l1 b l2).size, by simp [minBody, Heap.rd_some hn, hnl],
          by simp [Bt.size] at hm ⊢; omega, .L c' a r, l1, b, l2, rfl, hl, rfl, Nat.le_refl _⟩)
    (H.cnt + 1) s.size s.ptr
    (by
      cases s with
      | leaf => exact absurd rfl hs
      | node l a r => exact ⟨.top, l, a, r, rfl, trivial, rfl, Nat.le_refl _⟩)
    (by omega)
  exact ⟨c', C, y, e, hl, h⟩

/-- **Transplant.** With `u` the root of a subtree in context `c`, and `s` a
subtree whose nodes lie outside `c`, `transplant(u, s)` hangs `s` in `u`'s
place: the heap holds `c.fill s`. Only `c`'s hole parent (or the root) and
`s`'s root change. -/
theorem transplantF_spec {H : Heap α} {c : Ctx α} {s0 s : Bt α} {u : α} {nu : Node α}
    {q : Option α} (hs0 : s0.ptr = some u) (hc : CRep H.nodes none c (some u))
    (hu : H.nodes u = some nu) (hup : nu.parent = c.par none)
    (hnd : (c.pre ++ s0.toList ++ c.post).Nodup) (hroot : H.root = (c.fill s0).ptr)
    (hs : Rep H.nodes s q) (hsnd : s.toList.Nodup) (hdis : ∀ a ∈ s.toList, a ∉ c.pre ++ c.post) :
    ∃ H', transplantF H (some u) s.ptr = some H' ∧ Rep H'.nodes (c.fill s) none ∧
      H'.root = (c.fill s).ptr ∧
      (∀ a, a ∉ c.pre ++ c.post → s.ptr ≠ some a → H'.nodes a = H.nodes a) ∧
      KeysEq H H' ∧ H'.cnt = H.cnt := by
  obtain ⟨H1, h1, hc1, hr1, hf1, hk1, hn1⟩ := relinkF_spec s.ptr hs0 hc hnd hroot
  have hs1 : Rep H1.nodes s q :=
    rep_congr s q (fun a ha => lk_of_eq (hf1 a (hdis a ha))) hs
  obtain ⟨H2, h2, hs2, hf2, hk2, hr2, hn2⟩ := reparent_spec (c.par none) hs1 hsnd
  have hsc : ∀ a ∈ c.pre ++ c.post, s.ptr ≠ some a := fun a ha e => hdis a (Bt.ptr_mem e) ha
  refine ⟨H2, ?_, ?_, by rw [hr2]; exact hr1 s rfl, fun a ha hb => (hf2 a hb).trans (hf1 a ha),
    hk1.trans hk2, hn2.trans hn1⟩
  · simp only [transplantF, Heap.rd_some hu, Node.get_parent, hup, h1, Option.bind_eq_bind,
      Option.bind_some, h2]
  · rw [rep_fill]
    exact ⟨crep_congr _ c _ (fun a ha => lk_of_eq (hf2 a (hsc a ha))) hc1, hs2⟩


/-! ## Delete fix-up -/

/-- `p` is `NULL` or one of `xs`. -/
def OptMem (p : Option α) (xs : List α) : Prop := ∀ a, p = some a → a ∈ xs

theorem OptMem.none (xs : List α) : OptMem none xs := fun _ h => by cases h
theorem OptMem.some {a : α} {xs : List α} (h : a ∈ xs) : OptMem (some a) xs :=
  fun _ e => by cases e; exact h
theorem OptMem.ptr {t : Bt α} {xs : List α} (h : ∀ a ∈ t.toList, a ∈ xs) : OptMem t.ptr xs :=
  fun _ e => h _ (Bt.ptr_mem e)

/-- `del_fix`'s loop state is good: a tree with the right in-order list,
`x` and `xp` `NULL` or tree nodes. -/
def DInv (xs : List α) (H0 : Heap α) (s : Heap α × Option α × Option α) : Prop :=
  Shape s.1 xs ∧ OptMem s.2.1 xs ∧ OptMem s.2.2 xs ∧ Frame H0 s.1 xs

/-- `del_fix`'s result is good: a tree with the right in-order list, and the
node to paint black `NULL` or a tree node. -/
def DPost (xs : List α) (H0 : Heap α) (r : Heap α × Option α) : Prop :=
  Shape r.1 xs ∧ OptMem r.2 xs ∧ Frame H0 r.1 xs

/-- What a step of `del_fix` may do. -/
def DStep (xs : List α) (H : Heap α)
    (X : Option (Ctl (Heap α × Option α × Option α) (Heap α × Option α))) : Prop :=
  (∃ r, X = some (.ret r) ∧ DPost xs H r) ∨ (∃ s', X = some (.next s') ∧ DInv xs H s')

theorem dStep_ret_same {xs : List α} {H : Heap α} {t : Bt α} {x : Option α} (ht : IsTree H t)
    (e : t.toList = xs) (hx : OptMem x xs) : DStep xs H (some (.ret (H, x))) :=
  Or.inl ⟨_, rfl, ⟨t, ht, e⟩, hx, Frame.refl _ _⟩

theorem mem_mk_fill {c : Ctx α} {d : Bool} {l r : Bt α} {a b : α}
    (h : b ∈ l.toList ∨ b = a ∨ b ∈ r.toList) : b ∈ (c.fill (Bt.mk d l a r)).toList :=
  mem_fill_of_mem ((Bt.mem_mk d l a r b).mpr h)

theorem delFixEnd_spec (d : Bool) {H : Heap α} {c : Ctx α} {R Wn Wf : Bt α} {p0 w : α}
    {wf : Option α} (ht : IsTree H (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))))
    (hwf : OptMem wf (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList) :
    DStep (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList H
      (delFixEnd d H (some p0) (some w) wf) := by
  obtain ⟨np, hnp, -⟩ := node_of_fill_mk d ht
  have hw : w ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
    mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr (Or.inr (Or.inl rfl)))))
  have hp : p0 ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
    mem_mk_fill (Or.inr (Or.inl rfl))
  obtain ⟨H1, h1, ht1, hf1, -⟩ := wrRed_tree np.red ht hw
  obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree false ht1 hp
  obtain ⟨H3, h3, ht3, hf3⟩ : ∃ H3, (if wf ≠ none then H2.wrRed wf false else pure H2) = some H3 ∧
      IsTree H3 (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))) ∧
      Frame H2 H3 (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList := by
    cases wf with
    | none => exact ⟨H2, by simp, ht2, Frame.refl _ _⟩
    | some f =>
      obtain ⟨H3, h3, ht3, hf3, -⟩ := wrRed_tree false ht2 (hwf f rfl)
      exact ⟨H3, by simp [h3], ht3, hf3⟩
  obtain ⟨H4, h4, ht4, hf4⟩ := rotF_frame d ht3
  refine Or.inl ⟨(H4, H4.root), ?_, ⟨_, ht4, toList_rot ..⟩, ?_,
    ((hf1.trans hf2).trans hf3).trans hf4⟩
  · cases wf with
    | none =>
      simp only [delFixEnd, Heap.rdRed_some hnp, h1, h2, Option.bind_eq_bind, Option.bind_some]
      simp at h3; subst h3; simp [h4]
    | some f =>
      simp only [delFixEnd, Heap.rdRed_some hnp, h1, h2, Option.bind_eq_bind, Option.bind_some]
      simp at h3; simp [h3, h4]
  · rw [ht4.root]; exact OptMem.ptr (fun a ha => by rw [← toList_rot]; exact ha)

theorem redOf_ptr {H : Heap α} {s : Bt α} {q : Option α} (hs : Rep H.nodes s q) :
    ∃ b, H.redOf s.ptr = some b ∧ (b = true → s ≠ .leaf) := by
  cases s with
  | leaf => exact ⟨false, Heap.redOf_none H, by simp⟩
  | node l a r =>
    obtain ⟨n, hn, -⟩ := hs
    exact ⟨n.red, Heap.redOf_some hn, fun _ => by simp⟩

theorem delFixRest_spec (d : Bool) {H : Heap α} {c : Ctx α} {R Wn Wf : Bt α} {p0 w : α}
    (ht : IsTree H (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf)))) :
    DStep (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList H
      (delFixRest d H (some p0) (some w)) := by
  have eW : c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf)) =
      (Ctx.mkc (!d) c p0 R).fill (Bt.mk d Wn w Wf) := by
    rw [Ctx.fill_mkc, ← Bt.mk_not]
  have htW : IsTree H ((Ctx.mkc (!d) c p0 R).fill (Bt.mk d Wn w Wf)) := eW ▸ ht
  have hrW := htW.rep
  rw [rep_fill, Bt.ptr_mk, rep_mk] at hrW
  obtain ⟨-, nw, hnw, -, hwn, hwf, hWn, hWf⟩ := hrW
  obtain ⟨np, hnp, hpp, -⟩ := node_of_fill_mk d ht
  obtain ⟨wnr, hwnr, hwn'⟩ := redOf_ptr hWn
  obtain ⟨wfr, hwfr, -⟩ := redOf_ptr hWf
  have hw : w ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
    mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr (Or.inr (Or.inl rfl)))))
  have hWfm : ∀ a ∈ Wf.toList, a ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
    fun a ha => mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr (Or.inr (Or.inr ha)))))
  cases hfr : wfr
  · cases hnr : wnr
    · -- both nephews black: recolour w, move up
      obtain ⟨H1, h1, ht1, hf1, hlk1⟩ := wrRed_tree true ht hw
      obtain ⟨np1, hnp1, -, -, -, hpp1⟩ := lk_eq hnp (hlk1 p0)
      refine Or.inr ⟨(H1, some p0, np.parent), ?_, ⟨_, ht1, rfl⟩,
        OptMem.some (mem_mk_fill (Or.inr (Or.inl rfl))), ?_, hf1⟩
      · simp only [delFixRest, Heap.rd_some hnw, hwn, hwf, hwnr, hwfr, hfr, hnr,
          Option.bind_eq_bind, Option.bind_some]
        simp [h1, Heap.rd_some hnp1, hpp1]
      · rw [hpp]; intro a ha
        have := Ctx.par_mem ha
        rw [Ctx.toList_fill]; simp at this ⊢; rcases this with h | h <;> simp [h]
    · -- near nephew red, far black: rotate at w first
      have hWn0 : Wn ≠ .leaf := hwn' hnr
      obtain ⟨B, y, C, hWe⟩ := Bt.exists_mk (!d) hWn0
      subst hWe
      have hym : y ∈ (c.fill (Bt.mk d R p0 (Bt.mk d (Bt.mk (!d) B y C) w Wf))).toList :=
        mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr
          (Or.inl ((Bt.mem_mk (!d) _ _ _ _).mpr (Or.inr (Or.inl rfl)))))))
      obtain ⟨H1, h1, ht1, hf1, -⟩ := wrRed_tree false ht hym
      obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree true ht1 hw
      have e2 : c.fill (Bt.mk d R p0 (Bt.mk d (Bt.mk (!d) B y C) w Wf)) =
          (Ctx.mkc (!d) c p0 R).fill (Bt.mk (!d) Wf w (Bt.mk (!d) B y C)) := by
        rw [Ctx.fill_mkc]; cases d <;> rfl
      rw [e2] at ht2
      obtain ⟨H3, h3, ht3, hf3⟩ := rotF_frame (!d) ht2
      have e3 : (Ctx.mkc (!d) c p0 R).fill (Bt.mk (!d) (Bt.mk (!d) Wf w B) y C) =
          c.fill (Bt.mk d R p0 (Bt.mk d C y (Bt.mk d B w Wf))) := by
        rw [Ctx.fill_mkc]; cases d <;> rfl
      rw [e3] at ht3
      obtain ⟨np3, hnp3, -, -, hp3⟩ := node_of_fill_mk d ht3
      have e4 : c.fill (Bt.mk d R p0 (Bt.mk d C y (Bt.mk d B w Wf))) =
          (Ctx.mkc (!d) c p0 R).fill (Bt.mk d C y (Bt.mk d B w Wf)) := by
        rw [Ctx.fill_mkc]; cases d <;> rfl
      have ht3' := e4 ▸ ht3
      obtain ⟨ny3, hny3, -, -, hy3⟩ := node_of_fill_mk d ht3'
      have hl3 : (c.fill (Bt.mk d R p0 (Bt.mk d C y (Bt.mk d B w Wf)))).toList =
          (c.fill (Bt.mk d R p0 (Bt.mk d (Bt.mk (!d) B y C) w Wf))).toList := by
        rw [← e3, toList_rot, ← e2]
      have hDS := delFixEnd_spec d (wf := some w) ht3
        (OptMem.some (mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr
          (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr (Or.inr (Or.inl rfl))))))))))
      rw [hl3] at hDS
      simp only [Bt.ptr_mk] at hwnr
      have hrest : delFixRest d H (some p0) (some w) = delFixEnd d H3 (some p0) (some y) (some w) := by
        simp only [delFixRest, Heap.rd_some hnw, hwn, hwf, hwnr, hwfr, hfr, hnr,
          Option.bind_eq_bind, Option.bind_some, Bt.ptr_mk]
        simp [h1, h2, h3, Heap.rd_some hnp3, hp3, Heap.rd_some hny3, hy3]
      rw [hrest]
      have hf : Frame H H3 (c.fill (Bt.mk d R p0 (Bt.mk d (Bt.mk (!d) B y C) w Wf))).toList :=
        (hf1.trans hf2).trans (e2 ▸ hf3)
      rcases hDS with ⟨r, hr, hs, hm, hfr'⟩ | ⟨s', hs', hs, hm1, hm2, hfr'⟩
      · exact Or.inl ⟨r, hr, hs, hm, hf.trans hfr'⟩
      · exact Or.inr ⟨s', hs', hs, hm1, hm2, hf.trans hfr'⟩
  · -- far nephew red
    have hrest : delFixRest d H (some p0) (some w) = delFixEnd d H (some p0) (some w) Wf.ptr := by
      simp only [delFixRest, Heap.rd_some hnw, hwn, hwf, hwnr, hwfr, hfr,
        Option.bind_eq_bind, Option.bind_some]
      cases wnr <;> simp
    rw [hrest]
    exact delFixEnd_spec d ht (OptMem.ptr hWfm)

theorem delFixGuard_spec (d : Bool) {H : Heap α} {c : Ctx α} {R W : Bt α} {p0 : α}
    {x : Option α} (ht : IsTree H (c.fill (Bt.mk d R p0 W)))
    (hx : OptMem x (c.fill (Bt.mk d R p0 W)).toList) :
    DStep (c.fill (Bt.mk d R p0 W)).toList H (delFixGuard d H x (some p0) W.ptr) := by
  cases W with
  | leaf => simp only [delFixGuard, Bt.ptr_leaf, if_true]; exact dStep_ret_same ht rfl hx
  | node l w r =>
    obtain ⟨Wn, w', Wf, e⟩ := Bt.exists_mk d (t := .node l w r) (by simp)
    have hw : w' = w := by have := congrArg Bt.ptr e; simp at this; exact this.symm
    subst hw
    rw [e] at ht ⊢
    simp only [delFixGuard, Bt.ptr_mk]
    simp only [reduceCtorEq, if_false]
    exact delFixRest_spec d ht

theorem delFixHand_spec (d : Bool) {H : Heap α} {c : Ctx α} {R W : Bt α} {p0 : α}
    {x : Option α} (ht : IsTree H (c.fill (Bt.mk d R p0 W)))
    (hx : OptMem x (c.fill (Bt.mk d R p0 W)).toList) :
    DStep (c.fill (Bt.mk d R p0 W)).toList H (delFixHand d H x (some p0)) := by
  obtain ⟨np, hnp, -, -, hpW⟩ := node_of_fill_mk d ht
  cases W with
  | leaf =>
    simp only [delFixHand, Heap.rd_some hnp, hpW, Bt.ptr_leaf, Option.bind_eq_bind,
      Option.bind_some, if_true]
    exact dStep_ret_same ht rfl hx
  | node l w0 r =>
    obtain ⟨Wn, w, Wf, e⟩ := Bt.exists_mk d (t := .node l w0 r) (by simp)
    rw [e] at ht hx hpW ⊢
    rw [Bt.ptr_mk] at hpW
    have eW : c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf)) =
        (Ctx.mkc (!d) c p0 R).fill (Bt.mk d Wn w Wf) := by
      rw [Ctx.fill_mkc, ← Bt.mk_not]
    obtain ⟨nw, hnw, -⟩ := node_of_fill_mk d (eW ▸ ht)
    have hw : w ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
      mem_mk_fill (Or.inr (Or.inr ((Bt.mem_mk d _ _ _ _).mpr (Or.inr (Or.inl rfl)))))
    have hp : p0 ∈ (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList :=
      mem_mk_fill (Or.inr (Or.inl rfl))
    cases hwr : nw.red
    · have := delFixGuard_spec d (x := x) (W := Bt.mk d Wn w Wf) ht hx
      simp only [Bt.ptr_mk] at this
      simp only [delFixHand, Heap.rd_some hnp, hpW, Option.bind_eq_bind, Option.bind_some,
        reduceCtorEq, if_false, Heap.rdRed_some hnw, hwr]
      simpa using this
    · obtain ⟨H1, h1, ht1, hf1, -⟩ := wrRed_tree false ht hw
      obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree true ht1 hp
      obtain ⟨H3, h3, ht3, hf3⟩ := rotF_frame d ht2
      have e3 : c.fill (Bt.mk d (Bt.mk d R p0 Wn) w Wf) =
          (Ctx.mkc d c w Wf).fill (Bt.mk d R p0 Wn) := by rw [Ctx.fill_mkc]
      rw [e3] at ht3
      obtain ⟨np3, hnp3, -, -, hp3⟩ := node_of_fill_mk d ht3
      have hl : ((Ctx.mkc d c w Wf).fill (Bt.mk d R p0 Wn)).toList =
          (c.fill (Bt.mk d R p0 (Bt.mk d Wn w Wf))).toList := by rw [← e3, toList_rot]
      have hG := delFixGuard_spec d (x := x) ht3 (hl ▸ hx)
      rw [hl] at hG
      have hhand : delFixHand d H x (some p0) = delFixGuard d H3 x (some p0) Wn.ptr := by
        simp only [delFixHand, Heap.rd_some hnp, hpW, Option.bind_eq_bind, Option.bind_some,
          reduceCtorEq, if_false, Heap.rdRed_some hnw, hwr, if_true, h1, h2, h3,
          Heap.rd_some hnp3, hp3]
      rw [hhand]
      have hf := (hf1.trans hf2).trans hf3
      rcases hG with ⟨r', hr, hs, hm, hfr'⟩ | ⟨s', hs', hs, hm1, hm2, hfr'⟩
      · exact Or.inl ⟨r', hr, hs, hm, hf.trans hfr'⟩
      · exact Or.inr ⟨s', hs', hs, hm1, hm2, hf.trans hfr'⟩

theorem delFixBody_spec {xs : List α} {s : Heap α × Option α × Option α}
    (hs : DInv xs s.1 s) : DStep xs s.1 (delFixBody s) := by
  obtain ⟨H, x, xp⟩ := s
  obtain ⟨⟨t, ht, rfl⟩, hx, hxp, -⟩ := hs
  cases xp with
  | none => exact dStep_ret_same ht rfl hx
  | some p0 =>
    obtain ⟨xr, hxr⟩ : ∃ b, H.redOf x = some b := by
      cases x with
      | none => exact ⟨false, rfl⟩
      | some a =>
        obtain ⟨n, hn⟩ := rep_mem ht.rep (hx a rfl)
        exact ⟨n.red, Heap.redOf_some hn⟩
    cases hb : xr
    · obtain ⟨c, l, r, e⟩ := exists_fill (hxp p0 rfl)
      subst e
      obtain ⟨np, hnp, -, hpl, -⟩ := node_of_fill ht
      by_cases hxl : x = l.ptr
      · have h' : DStep (c.fill (.node l p0 r)).toList H (delFixHand true H x (some p0)) :=
          delFixHand_spec true (c := c) (R := l) (W := r) (x := x) ht hx
        simp only [delFixBody, reduceCtorEq, if_false, hxr, hb, Heap.rd_some hnp, Node.get_left,
          hpl, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true]
        rw [if_pos hxl]; exact h'
      · have h' : DStep (c.fill (.node l p0 r)).toList H (delFixHand false H x (some p0)) :=
          delFixHand_spec false (c := c) (R := r) (W := l) (x := x) ht hx
        simp only [delFixBody, reduceCtorEq, if_false, hxr, hb, Heap.rd_some hnp, Node.get_left,
          hpl, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true]
        rw [if_neg hxl]; exact h'
    · simp only [delFixBody, reduceCtorEq, if_false, hxr, hb, Option.bind_eq_bind,
        Option.bind_some, if_true]
      exact dStep_ret_same ht rfl hx

/-- **`del_fix` keeps the shape.** From `x` and `xp` each `NULL` or a tree
node, the guarded fix-up returns, for any fuel, a heap holding a tree with
the same in-order list, and a node to paint black that is `NULL` or a tree
node. -/
theorem delFixF_shape {H : Heap α} {xs : List α} {x xp : Option α} (hs : Shape H xs)
    (hx : OptMem x xs) (hxp : OptMem xp xs) :
    ∃ H' r, delFixF H x xp = some (H', r) ∧ Shape H' xs ∧ OptMem r xs ∧ Frame H H' xs := by
  obtain ⟨⟨H', r⟩, h, hs', hr, hf⟩ := loopN_inv delFixBody (fun s => some (s.1, s.2.1))
    (DInv xs H) (DPost xs H)
    (by
      rintro ⟨H1, x1, xp1⟩ hI
      have hI' : DInv xs H1 (H1, x1, xp1) := ⟨hI.1, hI.2.1, hI.2.2.1, Frame.refl _ _⟩
      rcases delFixBody_spec hI' with ⟨r, h, hs, hm, hf⟩ | ⟨s', h, hs, hm1, hm2, hf⟩
      · exact Or.inl ⟨r, h, hs, hm, hI.2.2.2.trans hf⟩
      · exact Or.inr ⟨s', h, hs, hm1, hm2, hI.2.2.2.trans hf⟩)
    (by rintro ⟨H1, x1, xp1⟩ ⟨hs, hm1, -, hf⟩; exact ⟨_, rfl, hs, hm1, hf⟩)
    (H.cnt + 1) (H, x, xp) ⟨hs, hx, hxp, Frame.refl _ _⟩
  exact ⟨H', r, h, hs', hr, hf⟩


/-! ## Removal -/

/-- Clearing a non-tree node's links keeps the tree. -/
theorem clearZ_spec {H : Heap α} {t : Bt α} {z : α} {nz : Node α} (ht : IsTree H t)
    (hz : H.nodes z = some nz) (hzt : z ∉ t.toList) :
    ∃ H1 H2 H3 H4, H.wr (some z) .left none = some H1 ∧ H1.wr (some z) .right none = some H2 ∧
      H2.wr (some z) .parent none = some H3 ∧ H3.wrRed (some z) false = some H4 ∧
      IsTree H4 t ∧ Frame H H4 (z :: t.toList) ∧
      H4.nodes z = some { nz with left := none, right := none, parent := none, red := false } := by
  let n1 := nz.set .left none
  let n2 := n1.set .right none
  let n3 := n2.set .parent none
  let H1 : Heap α := { H with nodes := upd H.nodes z (some n1) }
  let H2 : Heap α := { H1 with nodes := upd H1.nodes z (some n2) }
  let H3 : Heap α := { H2 with nodes := upd H2.nodes z (some n3) }
  let H4 : Heap α := { H3 with nodes := upd H3.nodes z (some { n3 with red := false }) }
  have h1 : H1.nodes z = some n1 := upd_same ..
  have h2 : H2.nodes z = some n2 := upd_same ..
  have h3 : H3.nodes z = some n3 := upd_same ..
  have hfr : ∀ a, a ≠ z → H4.nodes a = H.nodes a := by
    intro a ha; simp only [H4, H3, H2, H1]
    rw [upd_other _ _ ha, upd_other _ _ ha, upd_other _ _ ha, upd_other _ _ ha]
  have hk : KeysEq H H4 :=
    (((keysEq_upd hz (by simp [n1])).trans (keysEq_upd h1 (by simp [n2, n1]))).trans
      (keysEq_upd h2 (by simp [n3, n2, n1]))).trans (keysEq_upd h3 rfl)
  refine ⟨H1, H2, H3, H4, Heap.wr_some hz _ _, Heap.wr_some h1 _ _, Heap.wr_some h2 _ _,
    Heap.wrRed_some h3 _, isTree_congr ht (fun a ha => lk_of_eq (hfr a
      (fun e => hzt (e ▸ ha)))) rfl, ⟨hk, fun a ha => hfr a (fun e => ha (by simp [e])), rfl⟩,
    upd_same ..⟩

/-- The end of `tree_remove`: the fix-up (when `yred` is false) keeps the tree
of `xs.erase z`, then `z`'s links are cleared. -/
theorem removeTail_spec {H : Heap α} {t : Bt α} {z : α} {nz : Node α} {x xp : Option α}
    (yred : Bool) (ht : IsTree H t) (hz : H.nodes z = some nz) (hzt : z ∉ t.toList)
    (hx : OptMem x t.toList) (hxp : OptMem xp t.toList) :
    ∃ H', removeTail H (some z) x xp yred = some H' ∧ Shape H' t.toList ∧
      Frame H H' (z :: t.toList) ∧
      ∃ n, H'.nodes z = some n ∧ n.left = none ∧ n.right = none ∧ n.parent = none := by
  obtain ⟨H2, t2, h2, ht2, e2, hf2⟩ : ∃ H2 t2,
      (if !yred then do
          let r ← delFixF H x xp
          if r.2 ≠ none then r.1.wrRed r.2 false else pure r.1
        else pure H) = some H2 ∧ IsTree H2 t2 ∧ t2.toList = t.toList ∧ Frame H H2 t.toList := by
    cases yred with
    | true => exact ⟨H, t, by simp, ht, rfl, Frame.refl _ _⟩
    | false =>
      obtain ⟨H1, r, h1, ⟨t1, ht1, e1⟩, hr, hf1⟩ := delFixF_shape ⟨t, ht, rfl⟩ hx hxp
      cases r with
      | none => exact ⟨H1, t1, by simp [h1], ht1, e1, hf1⟩
      | some r0 =>
        obtain ⟨H2, h2, ht2, hf2, -⟩ := wrRed_tree false ht1 (e1 ▸ hr r0 rfl)
        exact ⟨H2, t1, by simp [h1, h2], ht2, e1, hf1.trans (e1 ▸ hf2)⟩
  have hz2 : H2.nodes z = some nz := (hf2.out z hzt).trans hz
  obtain ⟨K1, K2, K3, K4, k1, k2, k3, k4, ht4, hf4, hz4⟩ := clearZ_spec ht2 hz2 (e2 ▸ hzt)
  refine ⟨K4, ?_, ⟨t2, ht4, e2⟩, (hf2.mono (fun a ha => by simp [ha])).trans (e2 ▸ hf4),
    _, hz4, rfl, rfl, rfl⟩
  cases yred with
  | true =>
    simp at h2; subst h2
    simp [removeTail, k1, k2, k3, k4]
  | false =>
    simp only [removeTail, Bool.not_false, if_true] at h2 ⊢
    revert h2
    cases delFixF H x xp with
    | none => simp
    | some r =>
      obtain ⟨H1, r0⟩ := r
      cases r0 with
      | none => intro h2; simp at h2; subst h2; simp [k1, k2, k3, k4]
      | some a =>
        intro h2; simp at h2; simp [h2, k1, k2, k3, k4]

/-- `y` takes `z`'s place (`removeTwo` up to the tail): `transplant(z, y)`,
`y` adopts `z`'s left subtree `A`, `y->red = z->red`. -/
theorem removeTwo_core {H : Heap α} {c : Ctx α} {s0 A S : Bt α} {z y : α} {nz : Node α}
    {q : Option α} (hs0 : s0.ptr = some z) (hc : CRep H.nodes none c (some z))
    (hz : H.nodes z = some nz) (hzp : nz.parent = c.par none)
    (hnd : (c.pre ++ s0.toList ++ c.post).Nodup) (hroot : H.root = (c.fill s0).ptr)
    (hY : Rep H.nodes (.node .leaf y S) q) (hA : Rep H.nodes A (some z)) (hAne : A ≠ .leaf)
    (hnd2 : (c.pre ++ (A.toList ++ y :: S.toList) ++ c.post).Nodup)
    (hzn : z ∉ A.toList ++ y :: S.toList) (hzc : z ∉ c.pre ++ c.post) :
    ∃ H1 H2 H3 H4, transplantF H (some z) (some y) = some H1 ∧
      H1.wr (some y) .left A.ptr = some H2 ∧ H2.wr A.ptr .parent (some y) = some H3 ∧
      H3.rdRed (some z) = some nz.red ∧ H3.wrRed (some y) nz.red = some H4 ∧
      Rep H4.nodes (c.fill (.node A y S)) none ∧ H4.root = (c.fill (.node A y S)).ptr ∧
      (∀ a, a ∉ c.pre ++ c.post → a ≠ y → A.ptr ≠ some a → H4.nodes a = H.nodes a) ∧
      KeysEq H H4 ∧ H4.cnt = H.cnt := by
  cases A with
  | leaf => exact absurd rfl hAne
  | node A1 a0 A2 =>
  have hnd2' := hnd2
  simp only [Bt.toList_node, List.nodup_append, List.nodup_cons, List.mem_append,
    List.mem_cons] at hnd2' hzn
  have hYnd : (Bt.node .leaf y S).toList.Nodup := by
    simp [List.nodup_cons]; grind
  have hYdis : ∀ a ∈ (Bt.node .leaf y S).toList, a ∉ c.pre ++ c.post := by
    intro a ha; simp at ha ⊢; grind
  obtain ⟨H1, h1, hr1, hroot1, hf1, hk1, hn1⟩ :=
    transplantF_spec hs0 hc hz hzp hnd hroot hY hYnd hYdis
  rw [rep_fill, Bt.ptr_node, rep_node] at hr1
  obtain ⟨hc1, ny, hy1, hyp, hyl, hyr, -, hS1⟩ := hr1
  obtain ⟨na, ha0, hap, hal, har, hA1, hA2⟩ := hA
  have ha0y : a0 ≠ y := by grind
  have ha0c : a0 ∉ c.pre ++ c.post := by simp; grind
  have hzy : z ≠ y := by grind
  have hza : z ≠ a0 := by grind
  let H2 : Heap α := { H1 with nodes := upd H1.nodes y (some (ny.set .left (some a0))) }
  have ha2 : H2.nodes a0 = some na := by
    simp only [H2]; rw [upd_other _ _ ha0y, hf1 a0 ha0c (by simp [Ne.symm ha0y]), ha0]
  let H3 : Heap α := { H2 with nodes := upd H2.nodes a0 (some (na.set .parent (some y))) }
  have hz3 : H3.nodes z = some nz := by
    simp only [H3, H2]; rw [upd_other _ _ hza, upd_other _ _ hzy, hf1 z hzc (by simp [Ne.symm hzy]), hz]
  have hy3 : H3.nodes y = some (ny.set .left (some a0)) := by
    simp only [H3, H2]; rw [upd_other _ _ (Ne.symm ha0y)]; exact upd_same ..
  let H4 : Heap α :=
    { H3 with nodes := upd H3.nodes y (some { ny.set .left (some a0) with red := nz.red }) }
  have hfr : ∀ a, a ∉ c.pre ++ c.post → a ≠ y → a ≠ a0 → H4.nodes a = H.nodes a := by
    intro a hac hay haa
    simp only [H4, H3, H2]
    rw [upd_other _ _ hay, upd_other _ _ haa, upd_other _ _ hay, hf1 a hac (by simp [Ne.symm hay])]
  have hfr1 : ∀ a, a ≠ y → a ≠ a0 → H4.nodes a = H1.nodes a := by
    intro a hay haa; simp only [H4, H3, H2]
    rw [upd_other _ _ hay, upd_other _ _ haa, upd_other _ _ hay]
  refine ⟨H1, H2, H3, H4, h1, Heap.wr_some hy1 _ _, Heap.wr_some ha2 _ _,
    Heap.rdRed_some hz3, Heap.wrRed_some hy3 _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rep_fill, Bt.ptr_node, rep_node]
    refine ⟨crep_congr _ c _ (fun a ha => lk_of_eq (hfr1 a (fun e => hYdis a (by simp [e]) ha)
      (fun e => ha0c (e ▸ ha)))) hc1, _, upd_same .., hyp, rfl, hyr,
      ⟨na.set .parent (some y), ?_, rfl, hal, har, ?_, ?_⟩, ?_⟩
    · simp only [H4, H3]; rw [upd_other _ _ ha0y]; exact upd_same ..
    · refine rep_congr A1 _ (fun a ha => lk_of_eq (hfr a ?_ ?_ ?_)) hA1
      · simp; grind
      · grind
      · grind
    · refine rep_congr A2 _ (fun a ha => lk_of_eq (hfr a ?_ ?_ ?_)) hA2
      · simp; grind
      · grind
      · grind
    · refine rep_congr S _ (fun a ha => lk_of_eq (hfr1 a ?_ ?_)) hS1
      · grind
      · grind
  · rw [show H4.root = H1.root from rfl, hroot1]; exact ptr_fill_same c rfl
  · intro a hac hay ha
    exact hfr a hac hay (fun e => ha (by simp [e]))
  · exact (((hk1.trans (keysEq_upd hy1 (by simp))).trans (keysEq_upd ha2 (by simp))).trans
      (keysEq_upd hy3 rfl))
  · exact hn1

theorem erase_mid {xs pre post : List α} {z : α} (e : xs = pre ++ z :: post) (hz : z ∉ pre) :
    xs.erase z = pre ++ post := by
  subst e; rw [List.erase_append_right _ hz]; simp

theorem isTree_of_rep {H : Heap α} {t : Bt α} (hr : Rep H.nodes t none) (hroot : H.root = t.ptr)
    {H0 : Heap α} (hk : KeysEq H0 H) {xs : List α} (hs : Sorted H0.nodes xs) (hnd : xs.Nodup)
    (hsub : List.Sublist t.toList xs) : IsTree H t :=
  ⟨hr, hroot, hnd.sublist hsub, sorted_keys (fun a _ => hk a) (List.Pairwise.sublist hsub hs)⟩


theorem toList_fill_node (c : Ctx α) (l r : Bt α) (a : α) :
    (c.fill (.node l a r)).toList = (c.pre ++ l.toList) ++ a :: (r.toList ++ c.post) := by
  rw [Ctx.toList_fill]; simp

/-- One-child removal: `z`'s subtree `s` (the other child is empty) takes its
place. -/
theorem removeOne {H : Heap α} {c : Ctx α} {A B s : Bt α} {z : α} {nz : Node α}
    (ht : IsTree H (c.fill (.node A z B))) (hc : CRep H.nodes none c (some z))
    (hnz : H.nodes z = some nz) (hzp : nz.parent = c.par none)
    (hs : Rep H.nodes s (some z)) (hsAB : s = A ∨ s = B)
    (hother : (c.fill s).toList = (c.fill (.node A z B)).toList.erase z) :
    ∃ H1, transplantF H (some z) s.ptr = some H1 ∧
      ∃ H', removeTail H1 (some z) s.ptr (c.par none) nz.red = some H' ∧
        Shape H' ((c.fill (.node A z B)).toList.erase z) ∧
        Frame H H' (c.fill (.node A z B)).toList ∧
        ∃ n, H'.nodes z = some n ∧ n.left = none ∧ n.right = none ∧ n.parent = none := by
  have hnd := ht.nodup
  have hnd' := hnd
  rw [toList_fill_node] at hnd'
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd'
  have hsm : ∀ a ∈ s.toList, a ∈ A.toList ∨ a ∈ B.toList := by
    intro a ha; rcases hsAB with e | e <;> subst e <;> simp [ha]
  have hsnd : s.toList.Nodup := by
    rcases hsAB with e | e <;> subst e <;> grind
  have hsdis : ∀ a ∈ s.toList, a ∉ c.pre ++ c.post := by
    intro a ha; have := hsm a ha; simp; grind
  have hroot : H.root = (c.fill (.node A z B)).ptr := ht.root
  have hnd0 : (c.pre ++ (Bt.node A z B).toList ++ c.post).Nodup := by
    rw [← Ctx.toList_fill]; exact hnd
  obtain ⟨H1, h1, hr1, hroot1, hf1, hk1, hn1⟩ :=
    transplantF_spec (s0 := .node A z B) rfl hc hnz hzp hnd0 hroot hs hsnd hsdis
  have hzc : z ∉ c.pre ++ c.post := by simp; grind
  have hsz : s.ptr ≠ some z := fun e => by have := hsm z (Bt.ptr_mem e); grind
  have hz1 : H1.nodes z = some nz := (hf1 z hzc hsz).trans hnz
  have ht1 : IsTree H1 (c.fill s) :=
    isTree_of_rep hr1 hroot1 hk1 ht.sorted hnd (hother ▸ List.erase_sublist ..)
  have hzt : z ∉ (c.fill s).toList := by
    rw [hother]; exact List.Nodup.not_mem_erase hnd
  obtain ⟨H', h', hs', hf', hzn⟩ := removeTail_spec (x := s.ptr) (xp := c.par none) nz.red
    ht1 hz1 hzt (OptMem.ptr (fun a ha => mem_fill_of_mem ha))
    (fun a e => by have := Ctx.par_mem (c := c) e; rw [Ctx.toList_fill]; simp at this ⊢; grind)
  refine ⟨H1, h1, H', h', hother ▸ hs', ?_, hzn⟩
  have hf1' : Frame H H1 (c.fill (.node A z B)).toList :=
    ⟨hk1, fun a ha => hf1 a (fun h => ha (by rw [Ctx.toList_fill]; simp at h ⊢; grind))
      (fun e => ha (mem_fill_of_mem (by have := hsm a (Bt.ptr_mem e); simp; grind))), hn1⟩
  refine hf1'.trans (hf'.mono ?_)
  intro a ha
  rcases List.mem_cons.mp ha with e | ha
  · subst e; exact mem_fill_of_mem (by simp)
  · rw [hother] at ha; exact List.mem_of_mem_erase ha

/-- Two-children removal: the successor `y` (leftmost of `B`) leaves its
place to its right subtree and takes `z`'s. -/
theorem removeTwoChildren {H : Heap α} {c : Ctx α} {A B : Bt α} {z : α} {nz : Node α}
    (ht : IsTree H (c.fill (.node A z B))) (hc : CRep H.nodes none c (some z))
    (hnz : H.nodes z = some nz) (hzp : nz.parent = c.par none) (hzl : nz.left = A.ptr)
    (hzr : nz.right = B.ptr) (hA : Rep H.nodes A (some z)) (hB : Rep H.nodes B (some z))
    (hAne : A ≠ .leaf) (hBne : B ≠ .leaf)
    (hcnt : (c.fill (.node A z B)).toList.length ≤ H.cnt)
    (herase : (c.fill (.node A z B)).toList.erase z = (c.pre ++ A.toList) ++ (B.toList ++ c.post)) :
    ∃ H', treeRemoveF H (some z) = some H' ∧ Shape H' ((c.fill (.node A z B)).toList.erase z) ∧
      Frame H H' (c.fill (.node A z B)).toList ∧
      ∃ n, H'.nodes z = some n ∧ n.left = none ∧ n.right = none ∧ n.parent = none := by
  have hnd := ht.nodup
  have hAp : A.ptr ≠ none := fun e => hAne ((Bt.ptr_eq_none_iff A).mp e)
  have hBp : B.ptr ≠ none := fun e => hBne ((Bt.ptr_eq_none_iff B).mp e)
  have htB : IsTree H ((Ctx.R A z c).fill B) := ht
  obtain ⟨c', C, y, hBe, hall, hmin⟩ := minF_spec htB hBne hcnt
  have hpre' : c'.pre = [] := Ctx.pre_of_allL hall
  subst hBe
  have hty : IsTree H ((c'.comp (.R A z c)).fill (.node .leaf y C)) := by
    rw [Ctx.fill_comp]; exact ht
  obtain ⟨ny, hny, hyp, hyl, hyr⟩ := node_of_fill hty
  have hrY := hty.rep
  rw [rep_fill, Bt.ptr_node, rep_node] at hrY
  obtain ⟨hcy, -, -, -, -, -, -, hCr⟩ := hrY
  have hnd' := hnd
  rw [toList_fill_node, Ctx.toList_fill, hpre'] at hnd'
  simp only [List.nil_append, Bt.toList_node, Bt.toList_leaf, List.nodup_append, List.nodup_cons,
    List.mem_append, List.mem_cons] at hnd'
  have hzc : z ∉ c.pre ++ c.post := by simp; grind
  -- the final in-order list
  have hfinal : (c.fill (.node A y (c'.fill C))).toList =
      (c.fill (.node A z (c'.fill (.node .leaf y C)))).toList.erase z := by
    rw [herase, toList_fill_node, Ctx.toList_fill, Ctx.toList_fill, hpre']; simp
  have hnd2 : (c.pre ++ (A.toList ++ y :: (c'.fill C).toList) ++ c.post).Nodup := by
    rw [← Bt.toList_node, ← Ctx.toList_fill, hfinal]; exact hnd.erase z
  have hzn : z ∉ A.toList ++ y :: (c'.fill C).toList := by
    rw [Ctx.toList_fill, hpre']; simp; grind
  have hsub : List.Sublist (c.fill (.node A y (c'.fill C))).toList
      (c.fill (.node A z (c'.fill (.node .leaf y C)))).toList := hfinal ▸ List.erase_sublist ..
  have hmemf : ∀ a ∈ (c.fill (.node A y (c'.fill C))).toList,
      a ∈ (c.fill (.node A z (c'.fill (.node .leaf y C)))).toList := fun a ha => hsub.subset ha
  have hnd0 : (c.pre ++ (Bt.node A z (c'.fill (.node .leaf y C))).toList ++ c.post).Nodup := by
    rw [← Ctx.toList_fill]; exact hnd
  cases c' with
  | R _ _ _ => exact hall.elim
  | top =>
    -- y is z's right child
    have hyp' : ny.parent = some z := hyp
    obtain ⟨H1, H2, H3, H4, e1, e2, e3, e4, e5, hr4, hroot4, hf4, hk4, hn4⟩ :=
      removeTwo_core (s0 := .node A z (.node .leaf y C)) (S := C) (q := some z) rfl hc hnz hzp
        hnd0 ht.root hB hA hAne hnd2 hzn hzc
    have ht4 : IsTree H4 (c.fill (.node A y C)) :=
      isTree_of_rep hr4 hroot4 hk4 ht.sorted hnd hsub
    have hz4 : H4.nodes z = some nz :=
      (hf4 z hzc (fun e => by simp at hzn; grind) (fun e => by
        have := Bt.ptr_mem e; simp at hzn; grind)).trans hnz
    have hzt : z ∉ (c.fill (.node A y C)).toList := by
      have : (c.fill (.node A y C)).toList = (c.fill (.node A y (Ctx.top.fill C))).toList := rfl
      rw [this, hfinal]; exact List.Nodup.not_mem_erase hnd
    obtain ⟨H', h', hs', hf', hzn'⟩ := removeTail_spec (x := C.ptr) (xp := some y) ny.red ht4 hz4
      hzt (OptMem.ptr (fun a ha => mem_fill_of_mem (by simp [ha])))
      (OptMem.some (mem_fill_of_mem (by simp)))
    refine ⟨H', ?_, hfinal ▸ hs', ?_, hzn'⟩
    · simp only [treeRemoveF, Heap.rdRed_some hnz, Heap.rd_some hnz, Node.get_left,
        Node.get_right, hzl, hzr, hAp, hBp, if_false, Option.bind_eq_bind, Option.bind_some]
      simp only [Ctx.fill_top, Bt.ptr_node] at hmin
      simp only [Ctx.fill_top, Bt.ptr_node, hmin, Option.bind_some, Heap.rdRed_some hny,
        Heap.rd_some hny, Node.get_right, Node.get_parent, hyr, hyp', if_true]
      simp only [removeTwo, e1, e2, e3, e4, e5, Option.bind_eq_bind, Option.bind_some, h']
    · have hf4' : Frame H H4 (c.fill (.node A z (Ctx.top.fill (.node .leaf y C)))).toList :=
        ⟨hk4, fun a ha => hf4 a (fun h => ha (by rw [Ctx.toList_fill]; simp at h ⊢; grind))
          (fun e => ha (by subst e; simp [Ctx.toList_fill]))
          (fun e => ha (mem_fill_of_mem (by have := Bt.ptr_mem e; simp [this]))), hn4⟩
      refine hf4'.trans (hf'.mono ?_)
      intro a ha
      rcases List.mem_cons.mp ha with e | ha
      · subst e; exact mem_fill_of_mem (by simp)
      · exact hmemf a ha
  | L c1 g r1 =>
    -- y is deeper: first splice it out
    have hyp' : ny.parent = some g := hyp
    have hall1 : c1.AllL := hall
    have hgz : g ≠ z := by
      intro e; subst e; simp at hnd'
    have hnd1 : (((Ctx.L c1 g r1).comp (.R A z c)).pre ++ (Bt.node .leaf y C).toList ++
        ((Ctx.L c1 g r1).comp (.R A z c)).post).Nodup := by
      rw [← Ctx.toList_fill, Ctx.fill_comp]; exact hnd
    have hroot1 : H.root = (((Ctx.L c1 g r1).comp (.R A z c)).fill (.node .leaf y C)).ptr := by
      rw [Ctx.fill_comp]; exact ht.root
    have hCnd : C.toList.Nodup := by
      have := hnd1; simp [List.nodup_append, List.nodup_cons] at this; grind
    have hCdis : ∀ a ∈ C.toList, a ∉ ((Ctx.L c1 g r1).comp (.R A z c)).pre ++
        ((Ctx.L c1 g r1).comp (.R A z c)).post := by
      intro a ha; have := hnd1; simp [List.nodup_append, List.nodup_cons] at this; grind
    obtain ⟨K1, k1, hK1, hroot1', hfK1, hkK1, hnK1⟩ :=
      transplantF_spec (s0 := .node .leaf y C) (s := C) rfl hcy hny hyp hnd1 hroot1 hCr hCnd hCdis
    rw [Ctx.fill_comp] at hK1 hroot1'
    simp only [Ctx.fill_R] at hK1 hroot1'
    -- the new right subtree S and its root b0
    obtain ⟨X, b0, Y, hSe⟩ : ∃ X b0 Y, (Ctx.L c1 g r1).fill C = .node X b0 Y := by
      cases h : (Ctx.L c1 g r1).fill C with
      | leaf =>
        exfalso; have := congrArg Bt.toList h; rw [Ctx.toList_fill] at this; simp at this
      | node X b0 Y => exact ⟨X, b0, Y, rfl⟩
    have hBptr : ((Ctx.L c1 g r1).fill (.node .leaf y C)).ptr = some b0 := by
      rw [Ctx.ptr_fill_ne_top _ (by simp) _ C, hSe]; rfl
    have hK1' := hK1
    rw [rep_fill, Bt.ptr_node, rep_node, hSe] at hK1'
    obtain ⟨hcK1, nz1, hz1, hzp1, hzl1, hzr1, hAK1, nb, hb0, hbp, hbl, hbr, hX, hY⟩ := hK1'
    have hyc : y ∉ ((Ctx.L c1 g r1).comp (.R A z c)).pre ++
        ((Ctx.L c1 g r1).comp (.R A z c)).post := by
      have := hnd1; simp [List.nodup_append, List.nodup_cons] at this ⊢; grind
    have hyC : C.ptr ≠ some y := by
      intro e; have h1 := Bt.ptr_mem e; have h2 := hnd1
      simp [List.nodup_append, List.nodup_cons] at h2; grind
    have hy1 : K1.nodes y = some ny := (hfK1 y hyc hyC).trans hny
    -- facts about the nodes of S
    have hSl : ((Ctx.L c1 g r1).fill C).toList = C.toList ++ g :: r1.toList ++ c1.post := by
      rw [Ctx.toList_fill, Ctx.pre_L, Ctx.pre_of_allL hall1]; simp
    have hb0S : b0 ∈ ((Ctx.L c1 g r1).fill C).toList := by rw [hSe]; simp
    have hnd2' := hnd2
    rw [hSe] at hnd2'
    simp only [Bt.toList_node, List.nodup_append, List.nodup_cons, List.mem_append,
      List.mem_cons] at hnd2'
    have hby : b0 ≠ y := by grind
    have hbz : b0 ≠ z := by rw [hSe] at hzn; simp at hzn; grind
    have hbc : b0 ∉ c.pre ++ c.post := by simp; grind
    have hyz : y ≠ z := by simp at hzn; grind
    let K2 : Heap α := { K1 with nodes := upd K1.nodes y (some (ny.set .right (some b0))) }
    have hb2 : K2.nodes b0 = some nb := by simp only [K2]; rw [upd_other _ _ hby, hb0]
    let K3 : Heap α := { K2 with nodes := upd K2.nodes b0 (some (nb.set .parent (some y))) }
    have hfr3 : ∀ a, a ≠ y → a ≠ b0 → K3.nodes a = K1.nodes a := by
      intro a h1 h2; simp only [K3, K2]; rw [upd_other _ _ h2, upd_other _ _ h1]
    have hz3 : K3.nodes z = some nz1 := (hfr3 z (Ne.symm hyz) (Ne.symm hbz)).trans hz1
    have hc3 : CRep K3.nodes none c (some z) :=
      crep_congr _ c _ (fun a ha => lk_of_eq (hfr3 a (fun e => by subst e; simp at hnd2'; grind)
        (fun e => hbc (e ▸ ha)))) hcK1
    have hnd3 : (c.pre ++ (Bt.node A z (.node X b0 Y)).toList ++ c.post).Nodup := by
      have : (c.pre ++ (Bt.node A z (.node X b0 Y)).toList ++ c.post) =
          (((Ctx.L c1 g r1).comp (.R A z c)).pre ++ C.toList ++
            ((Ctx.L c1 g r1).comp (.R A z c)).post) := by
        rw [← hSe, ← Ctx.toList_fill, ← Ctx.toList_fill, Ctx.fill_comp]; rfl
      rw [this]
      have := hnd1; simp only [Bt.toList_node, Bt.toList_leaf, List.nil_append] at this
      rw [List.nodup_append, List.nodup_append] at this ⊢
      exact ⟨⟨this.1.1, (List.nodup_cons.mp this.1.2.1).2, fun a ha b hb =>
        this.1.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩, this.2.1,
        fun a ha b hb => by
          rcases List.mem_append.mp ha with ha | ha
          · exact this.2.2 a (List.mem_append_left _ ha) b hb
          · exact this.2.2 a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) b hb⟩
    have hYrep : Rep K3.nodes (.node .leaf y (.node X b0 Y)) (some g) := by
      refine ⟨ny.set .right (some b0), ?_, hyp', hyl, rfl, trivial, nb.set .parent (some y),
        upd_same .., rfl, hbl, hbr, ?_, ?_⟩
      · simp only [K3, K2]; rw [upd_other _ _ (Ne.symm hby)]; exact upd_same ..
      · exact rep_congr X _ (fun a ha => lk_of_eq (hfr3 a (by grind) (by grind))) hX
      · exact rep_congr Y _ (fun a ha => lk_of_eq (hfr3 a (by grind) (by grind))) hY
    have hA3 : Rep K3.nodes A (some z) :=
      rep_congr A _ (fun a ha => lk_of_eq (hfr3 a (by grind) (by grind))) hAK1
    rw [hSe] at hnd2 hzn
    obtain ⟨J1, J2, J3, J4, e1, e2, e3, e4, e5, hr4, hroot4, hf4, hk4, hn4⟩ :=
      removeTwo_core (s0 := .node A z (.node X b0 Y)) (S := .node X b0 Y) (q := some g) rfl hc3
        hz3 hzp1 hnd3 (by rw [show K3.root = K1.root from rfl, hroot1', hSe]) hYrep hA3 hAne
        hnd2 hzn hzc
    have e2' : K1.wr (some y) .right (some b0) = some K2 := Heap.wr_some hy1 _ _
    have e3' : K2.wr (some b0) .parent (some y) = some K3 := Heap.wr_some hb2 _ _
    have hkK3 : KeysEq H K3 :=
      (hkK1.trans (keysEq_upd hy1 (by simp))).trans (keysEq_upd hb2 (by simp))
    have hsub' := hsub
    rw [hSe] at hsub' hfinal hmemf
    have ht4 : IsTree J4 (c.fill (.node A y (.node X b0 Y))) :=
      isTree_of_rep hr4 hroot4 (hkK3.trans hk4) ht.sorted hnd hsub'
    have hz4 : J4.nodes z = some nz1 :=
      (hf4 z hzc (Ne.symm hyz) (fun e => by have := Bt.ptr_mem e; simp at hzn; grind)).trans hz3
    have hzt : z ∉ (c.fill (.node A y (.node X b0 Y))).toList := by
      rw [hfinal]; exact List.Nodup.not_mem_erase hnd
    obtain ⟨H', h', hs', hf', hzn'⟩ := removeTail_spec (x := C.ptr) (xp := some g) ny.red ht4 hz4
      hzt (OptMem.ptr (fun a ha => hfinal ▸ List.mem_erase_of_ne (fun e => by
        subst e; simp at hnd'; grind) |>.mpr (mem_fill_of_mem (by
          simp [Ctx.toList_fill, ha]))))
      (OptMem.some (hfinal ▸ (List.mem_erase_of_ne hgz).mpr (mem_fill_of_mem (by
          simp [Ctx.toList_fill]))))
    refine ⟨H', ?_, hfinal ▸ hs', ?_, hzn'⟩
    · have hgz' : (some g : Option α) ≠ some z := by simp [hgz]
      simp only [treeRemoveF, Heap.rdRed_some hnz, Heap.rd_some hnz, Node.get_left,
        Node.get_right, hzl, hzr, hAp, hBp, if_false, Option.bind_eq_bind, Option.bind_some]
      rw [hBptr] at hmin ⊢
      simp only [hmin, Option.bind_some, Heap.rdRed_some hny, Heap.rd_some hny, Node.get_right,
        Node.get_parent, hyr, hyp', hgz', if_false, k1, e2', e3']
      simp only [removeTwo, e1, e2, e3, e4, e5, Option.bind_eq_bind, Option.bind_some, h']
    · have hf3 : Frame H K3 (c.fill (.node A z ((Ctx.L c1 g r1).fill (.node .leaf y C)))).toList :=
        ⟨hkK3, fun a ha => by
          have hay : a ≠ y := fun e => ha (by subst e; rw [toList_fill_node]; simp [Ctx.toList_fill])
          have hab : a ≠ b0 := fun e => ha (by
            subst e; rw [toList_fill_node]; simp only [List.mem_append, List.mem_cons]
            right; right; left
            have : a ∈ ((Ctx.L c1 g r1).fill C).toList := by rw [hSe]; simp
            rw [hSl] at this; rw [Ctx.toList_fill, hpre']; simp at this ⊢; grind)
          rw [hfr3 a hay hab]
          refine hfK1 a (fun h => ha ?_) (fun e => ha ?_)
          · rw [toList_fill_node, Ctx.toList_fill]
            simp [Ctx.pre_comp, Ctx.post_comp] at h ⊢; grind
          · have := Bt.ptr_mem e; rw [toList_fill_node, Ctx.toList_fill]; simp [this],
          hnK1⟩
      have hf4' : Frame K3 J4 (c.fill (.node A z ((Ctx.L c1 g r1).fill (.node .leaf y C)))).toList :=
        ⟨hk4, fun a ha => hf4 a (fun h => ha (by rw [Ctx.toList_fill]; simp at h ⊢; grind))
          (fun e => ha (by subst e; rw [toList_fill_node]; simp [Ctx.toList_fill]))
          (fun e => ha (mem_fill_of_mem (by have := Bt.ptr_mem e; simp [this]))), hn4⟩
      refine (hf3.trans hf4').trans (hf'.mono ?_)
      intro a ha
      rcases List.mem_cons.mp ha with e | ha
      · subst e; exact mem_fill_of_mem (by simp)
      · exact hmemf a ha


/-- **Removal.** Removing a tree node `z` (with `cnt` counting the tree)
leaves a tree holding `xs.erase z`; nothing outside the tree changes, and
`z`'s links are cleared. -/
theorem treeRemoveF_shape {H : Heap α} {xs : List α} {z : α} (hs : Shape H xs) (hz : z ∈ xs)
    (hcnt : xs.length ≤ H.cnt) :
    ∃ H', treeRemoveF H (some z) = some H' ∧ Shape H' (xs.erase z) ∧ Frame H H' xs ∧
      ∃ n, H'.nodes z = some n ∧ n.left = none ∧ n.right = none ∧ n.parent = none := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨c, A, B, rfl⟩ := exists_fill hz
  have hnd := ht.nodup
  have hnd' := hnd
  rw [toList_fill_node] at hnd'
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd'
  have hrep := ht.rep
  rw [rep_fill, Bt.ptr_node, rep_node] at hrep
  obtain ⟨hc, nz, hnz, hzp, hzl, hzr, hA, hB⟩ := hrep
  have herase : (c.fill (.node A z B)).toList.erase z = (c.pre ++ A.toList) ++ (B.toList ++ c.post) :=
    erase_mid (toList_fill_node c A B z) (by simp; grind)
  cases hAl : A with
  | leaf =>
    subst hAl
    obtain ⟨H1, h1, H', h', hs', hf', hzn⟩ := removeOne (s := B) ht hc hnz hzp hB (Or.inr rfl)
      (by rw [herase, Ctx.toList_fill]; simp)
    refine ⟨H', ?_, hs', hf', hzn⟩
    simp only [treeRemoveF, Heap.rdRed_some hnz, Heap.rd_some hnz, Node.get_left, Node.get_right,
      hzl, hzr, Bt.ptr_leaf, Node.get_parent, hzp, Option.bind_eq_bind, Option.bind_some, if_true,
      h1, h']
  | node A1 a0 A2 =>
    rw [← hAl]
    have hAne : A ≠ .leaf := by rw [hAl]; simp
    cases hBl : B with
    | leaf =>
      subst hBl
      obtain ⟨H1, h1, H', h', hs', hf', hzn⟩ := removeOne (s := A) ht hc hnz hzp hA (Or.inl rfl)
        (by rw [herase, Ctx.toList_fill]; simp)
      refine ⟨H', ?_, hs', hf', hzn⟩
      have hAp : A.ptr ≠ none := fun e => hAne ((Bt.ptr_eq_none_iff A).mp e)
      simp only [treeRemoveF, Heap.rdRed_some hnz, Heap.rd_some hnz, Node.get_left,
        Node.get_right, hzl, hzr, Bt.ptr_leaf, Node.get_parent, hzp, Option.bind_eq_bind,
        Option.bind_some, if_true, hAp, if_false, h1, h']
    | node B1 b0 B2 =>
      rw [← hBl]
      have hBne : B ≠ .leaf := by rw [hBl]; simp
      exact removeTwoChildren ht hc hnz hzp hzl hzr hA hB hAne hBne hcnt herase

end Amcc.Gen.Rbtree.Tree
