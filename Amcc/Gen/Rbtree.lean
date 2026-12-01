import Amcc.Gen.Basic

/-!
# `Rbtree`: a red-black tree threaded by a sorted list, ordered by `dmmeta.sortfld`

AMCC's sorted index this round (`docs/DIVERGENCE.md` §4.12): the generated
form of the red-black tree proved in `Containers/OrdList` (CLRS insert and
delete fix-ups, parent pointers, null leaves), threaded by a doubly linked
list in key order, with `Atree`'s API. Ascending by the sort field; a row goes
left of a node when its key is strictly less, so equal keys keep insertion
order to the right, as in `Atree`.

The tree statements are `Containers/OrdList/Template.lean`'s, statement by
statement, with its parent parameter `db` renamed `parent` and its fields
named `amc`'s way; the proofs (`Amcc/Gen/RbtreeC.lean`, `RbtreeProof.lean`)
are ported from it. What changed:

* the internal functions (`RotateLeft`, `RotateRight`, `InsertFixup`,
  `Place`, `Transplant`, `FirstImpl`, `RemoveFixup`, `TreeRemove`,
  `LowerBound`, `InsertImpl`, `RemoveImpl`) always take `parent` first, so
  their frames are the same whatever the owner; the API functions take it
  only when the owner is not the root, as every generated function does, and
  call the internal ones with it;
* `find` (an exact-match walk) became `LowerBound`, the first row of key at
  least `k`: with equal keys an exact-match walk stops at any of them.
  `FirstGe` returns it; `Find` returns it when its key is `k`;
* the list half is `OrdList`'s ascending side (`wantSucc`): a new row goes
  before `Place`'s in-order successor, at the tail if none.

Owner fields `<f>_root`, `<f>_n`, `<f>_head`, `<f>_tail`; element fields
`$xfname_left`, `_right`, `_up`, `_is_red` (the names of `amc`'s `Rbtree` in
the `openacr-mine-uts` fork, `cpp/amc/rbtree.cpp`), `_next`, `_prev`, `_in`.
-/

namespace Amcc.Gen.Rbtree

open CSubset Amcc.Gen

variable (c : FieldCtx) (key : Ident) (kt : ScalarTy)

def L := c.xfN "left"
def R := c.xfN "right"
def U := c.xfN "up"
def K := c.xfN "is_red"
def N := c.xfN "next"
def P := c.xfN "prev"
def I := c.xfN "in"

/-- A link field by hand: `true` is left. -/
def kid : Bool → Ident | true => L c | false => R c

/-- `x = y->f` -/
def ld (x y f : Ident) : Stmt := set (lv x) (rf y f)

/-- An internal function: `parent` always first. -/
def fnI (op : String) (ps : List (Ident × ValTy)) (r : Option ValTy) (ls : List LocalDef)
    (body : List Stmt) : FunDef :=
  { name := c.fn op, params := ("parent", ptrT c.owner) :: ps, ret := r, locals := ls, body := blk body }

def locs (xs : List Ident) : List LocalDef := xs.map (fun x => ptrL x c.elem)
def counters : List LocalDef := [u32L "bound", u32L "i"]
def isN (x : Ident) : Expr := isNull x c.elem
def notN (x : Ident) : Expr := notNull x c.elem
def pa : Expr := rv "parent"

/-- `bound = n + 1`: no walk of the tree visits more nodes. -/
def setBound : Stmt := set (lv "bound") (add (c.rpf "n") (u32l 1))

def rot (d : Bool) : Ident := c.fn (if d then "RotateLeft" else "RotateRight")

/-- Rotate `x` towards hand `d` (`d = true`: left rotation). -/
def rotDef (d : Bool) : FunDef :=
  let up := kid c (!d); let dn := kid c d
  fnI c (if d then "RotateLeft" else "RotateRight") [("x", c.eT)] none (locs c ["y", "b", "p", "pl"]) [
    ld "y" "x" up,
    ld "b" "y" dn,
    set (fx "x" up) (rv "b"),
    when (notN c "b") [set (fx "b" (U c)) (rv "x")],
    ld "p" "x" (U c),
    set (fx "y" (U c)) (rv "p"),
    ifte (isN c "p") [set (c.pf "root") (rv "y")] [
      ld "pl" "p" (L c),
      ifte (eq (rv "pl") (rv "x")) [set (fx "p" (L c)) (rv "y")]
        [set (fx "p" (R c)) (rv "y")]],
    set (fx "y" dn) (rv "x"),
    set (fx "x" (U c)) (rv "y")]

/-- One hand of the insert fix-up, `p` being the `d`-hand child of `gp`. -/
def insFixHand (d : Bool) : List Stmt :=
  [ ld "u" "gp" (kid c (!d)),
    set (lv "ured") (bl false),
    when (notN c "u") [ld "ured" "u" (K c)],
    ifte (rv "ured") [
      set (fx "p" (K c)) (bl false), set (fx "u" (K c)) (bl false),
      set (fx "gp" (K c)) (bl true), set (lv "z") (rv "gp")] [
      ld "pk" "p" (kid c (!d)),
      when (eq (rv "z") (rv "pk")) [
        set (lv "z") (rv "p"), call (rot c d) [pa, rv "z"], ld "p" "z" (U c)],
      set (fx "p" (K c)) (bl false), set (fx "gp" (K c)) (bl true),
      call (rot c (!d)) [pa, rv "gp"],
      retv]]

def insFixDef : FunDef :=
  fnI c "InsertFixup" [("z", c.eT)] none
    (locs c ["p", "gp", "u", "pk", "gl"] ++ [boolL "ured"] ++ counters) [
    setBound c,
    .forN "i" (.var "bound") (blk [
      ld "p" "z" (U c),
      when (isN c "p") [retv],
      when (lnot (rf "p" (K c))) [retv],
      ld "gp" "p" (U c),
      when (isN c "gp") [retv],
      ld "gl" "gp" (L c),
      ifte (eq (rv "p") (rv "gl")) (insFixHand c true) (insFixHand c false)])]

/-- Link `x` into the tree as a red leaf, right of every equal key; return
its in-order successor, NULL if none. -/
def placeDef : FunDef :=
  fnI c "Place" [("x", c.eT)] (some c.eT) (locs c ["cur", "nx", "succ"] ++ counters) [
    set (fx "x" (L c)) c.enul, set (fx "x" (R c)) c.enul,
    set (fx "x" (U c)) c.enul, set (fx "x" (K c)) (bl true),
    set (lv "cur") (c.rpf "root"),
    when (isN c "cur") [set (c.pf "root") (rv "x"), ret c.enul],
    setBound c,
    .forN "i" (.var "bound") (blk [
      ifte (lt (rf "x" key) (rf "cur" key)) [
        set (lv "succ") (rv "cur"),
        ld "nx" "cur" (L c),
        when (isN c "nx") [
          set (fx "cur" (L c)) (rv "x"), set (fx "x" (U c)) (rv "cur"),
          ret (rv "succ")]] [
        ld "nx" "cur" (R c),
        when (isN c "nx") [
          set (fx "cur" (R c)) (rv "x"), set (fx "x" (U c)) (rv "cur"),
          ret (rv "succ")]],
      set (lv "cur") (rv "nx")]),
    ret (rv "succ")]

/-- Replace subtree `u` by subtree `v` under `u`'s parent. -/
def transplantDef : FunDef :=
  fnI c "Transplant" [("u", c.eT), ("v", c.eT)] none (locs c ["p", "pl"]) [
    ld "p" "u" (U c),
    ifte (isN c "p") [set (c.pf "root") (rv "v")] [
      ld "pl" "p" (L c),
      ifte (eq (rv "pl") (rv "u")) [set (fx "p" (L c)) (rv "v")]
        [set (fx "p" (R c)) (rv "v")]],
    when (notN c "v") [set (fx "v" (U c)) (rv "p")]]

/-- The leftmost node of the subtree at `x` (non-null). -/
def minDef : FunDef :=
  fnI c "FirstImpl" [("x", c.eT)] (some c.eT) (locs c ["cur", "nx"] ++ counters) [
    set (lv "cur") (rv "x"),
    setBound c,
    .forN "i" (.var "bound") (blk [
      ld "nx" "cur" (L c),
      when (isN c "nx") [ret (rv "cur")],
      set (lv "cur") (rv "nx")]),
    ret (rv "cur")]

/-- `b = (x != NULL && x->is_red)` -/
def redOf (b x : Ident) : List Stmt :=
  [set (lv b) (bl false), when (notN c x) [ld b x (K c)]]

/-- One hand of the delete fix-up: `x` is the `d`-hand child of `xp`. The two
guards on the sibling `w` are unreachable in a red-black tree (CLRS 13.4);
they let the proof rest on the search-tree shape alone, not the colouring. -/
def delFixHand (d : Bool) : List Stmt :=
  let near := kid c d; let far := kid c (!d)
  [ ld "w" "xp" far,
    when (isN c "w") [ret (rv "x")],
    when (rf "w" (K c)) [
      set (fx "w" (K c)) (bl false), set (fx "xp" (K c)) (bl true),
      call (rot c d) [pa, rv "xp"], ld "w" "xp" far],
    when (isN c "w") [ret (rv "x")],
    ld "wn" "w" near, ld "wf" "w" far] ++
  redOf c "wnr" "wn" ++ redOf c "wfr" "wf" ++
  [ ifte (land (lnot (rv "wnr")) (lnot (rv "wfr"))) [
      set (fx "w" (K c)) (bl true),
      set (lv "x") (rv "xp"), ld "xp" "x" (U c)] [
      when (lnot (rv "wfr")) [
        set (fx "wn" (K c)) (bl false), set (fx "w" (K c)) (bl true),
        call (rot c (!d)) [pa, rv "w"], ld "w" "xp" far, ld "wf" "w" far],
      set (fx "w" (K c)) (rf "xp" (K c)),
      set (fx "xp" (K c)) (bl false),
      when (notN c "wf") [set (fx "wf" (K c)) (bl false)],
      call (rot c d) [pa, rv "xp"],
      ret (c.rpf "root")]]

/-- Restore the colouring after removing a black node; `x` (maybe null) took
its place under `xp`. Returns the node to paint black. -/
def delFixDef : FunDef :=
  fnI c "RemoveFixup" [("x", c.eT), ("xp", c.eT)] (some c.eT)
    (locs c ["w", "wn", "wf", "xl"] ++ [boolL "xr", boolL "wnr", boolL "wfr"] ++ counters) [
    setBound c,
    .forN "i" (.var "bound") (blk ([
      when (isN c "xp") [ret (rv "x")]] ++
      redOf c "xr" "x" ++ [
      when (rv "xr") [ret (rv "x")],
      ld "xl" "xp" (L c),
      ifte (eq (rv "x") (rv "xl")) (delFixHand c true) (delFixHand c false)])),
    ret (rv "x")]

/-- Unlink `z` from the tree. -/
def treeRemoveDef : FunDef :=
  let tr := c.fn "Transplant"
  fnI c "TreeRemove" [("z", c.eT)] none (locs c ["y", "x", "xp", "zl", "zr", "yp"] ++ [boolL "yred"]) [
    set (lv "y") (rv "z"),
    ld "yred" "y" (K c),
    ld "zl" "z" (L c), ld "zr" "z" (R c),
    ifte (isN c "zl") [
      set (lv "x") (rv "zr"), ld "xp" "z" (U c), call tr [pa, rv "z", rv "zr"]] [
      ifte (isN c "zr") [
        set (lv "x") (rv "zl"), ld "xp" "z" (U c), call tr [pa, rv "z", rv "zl"]] [
        callTo "y" (c.fn "FirstImpl") [pa, rv "zr"],
        ld "yred" "y" (K c),
        ld "x" "y" (R c),
        ld "yp" "y" (U c),
        ifte (eq (rv "yp") (rv "z")) [set (lv "xp") (rv "y")] [
          set (lv "xp") (rv "yp"),
          call tr [pa, rv "y", rv "x"],
          set (fx "y" (R c)) (rv "zr"),
          set (fx "zr" (U c)) (rv "y")],
        call tr [pa, rv "z", rv "y"],
        set (fx "y" (L c)) (rv "zl"),
        set (fx "zl" (U c)) (rv "y"),
        set (fx "y" (K c)) (rf "z" (K c))]],
    when (lnot (rv "yred")) [
      callTo "x" (c.fn "RemoveFixup") [pa, rv "x", rv "xp"],
      when (notN c "x") [set (fx "x" (K c)) (bl false)]],
    set (fx "z" (L c)) c.enul, set (fx "z" (R c)) c.enul,
    set (fx "z" (U c)) c.enul, set (fx "z" (K c)) (bl false)]

/-- The first row, in order, whose key is at least `k`, or NULL.
Single-pointer descent with `?:` so the compiler turns the step into a
conditional move, followed by at most one `rb_next` step at the leaf. -/
def lowerBoundDef : FunDef :=
  fnI c "LowerBound" [("k", .scalar kt)] (some c.eT) (locs c ["cur", "side"] ++ counters) [
    set (lv "cur") (c.rpf "root"),
    when (isN c "cur") [ret c.enul],
    setBound c,
    .forN "i" (.var "bound") (blk [
      set (lv "side") (.cond (lt (rf "cur" key) (rv "k")) (rf "cur" (R c)) (rf "cur" (L c))),
      when (isN c "side") [
        ifte (lt (rf "cur" key) (rv "k")) [ld "cur" "cur" (N c), ret (rv "cur")] [ret (rv "cur")]],
      set (lv "cur") (rv "side")]),
    ret (rv "cur")]

/-- Count `l`, link it into the tree, then into the list before `Place`'s
successor (at the tail if none); mark it. -/
def insertImplDef : FunDef :=
  fnI c "InsertImpl" [("l", c.eT)] none (locs c ["pos", "prev", "t", "_r"]) [
    set (c.pf "n") (add (c.rpf "n") (u32l 1)),
    callTo "pos" (c.fn "Place") [pa, rv "l"],
    call (c.fn "InsertFixup") [pa, rv "l"],
    set (lv "_r") (c.rpf "root"),
    set (fx "_r" (K c)) (bl false),
    ifte (isN c "pos") [
      set (lv "t") (c.rpf "tail"),
      set (fx "l" (P c)) (rv "t"),
      set (fx "l" (N c)) c.enul,
      ifte (notN c "t") [set (fx "t" (N c)) (rv "l")] [set (c.pf "head") (rv "l")],
      set (c.pf "tail") (rv "l")] [
      set (lv "prev") (rf "pos" (P c)),
      set (fx "l" (P c)) (rv "prev"),
      set (fx "l" (N c)) (rv "pos"),
      set (fx "pos" (P c)) (rv "l"),
      ifte (notN c "prev") [set (fx "prev" (N c)) (rv "l")] [set (c.pf "head") (rv "l")]],
    set (fx "l" (I c)) (bl true)]

/-- Unlink `l` from the tree and the list, unmark and uncount it. -/
def removeImplDef : FunDef :=
  fnI c "RemoveImpl" [("l", c.eT)] none (locs c ["_prev", "_next"]) [
    call (c.fn "TreeRemove") [pa, rv "l"],
    set (lv "_prev") (rf "l" (P c)),
    set (lv "_next") (rf "l" (N c)),
    ifte (notN c "_prev") [set (fx "_prev" (N c)) (rv "_next")] [set (c.pf "head") (rv "_next")],
    ifte (notN c "_next") [set (fx "_next" (P c)) (rv "_prev")] [set (c.pf "tail") (rv "_prev")],
    set (fx "l" (N c)) c.enul, set (fx "l" (P c)) c.enul,
    set (fx "l" (I c)) (bl false),
    set (c.pf "n") (sub (c.rpf "n") (u32l 1))]

/-! ## The API -/

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none []
    [when (lnot (rf "row" (I c))) [call (c.fn "InsertImpl") [pa, rv "row"]]]
def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none []
    [when (rf "row" (I c)) [call (c.fn "RemoveImpl") [pa, rv "row"]]]
def firstDef : FunDef := c.fnP "First" [] (some c.eT) [] [ret (c.rpf "head")]
def lastDef : FunDef := c.fnP "Last" [] (some c.eT) [] [ret (c.rpf "tail")]
def nextDef : FunDef := c.fnR "Next" [("row", c.eT)] (some c.eT) [] [ret (rf "row" (N c))]
def prevDef : FunDef := c.fnR "Prev" [("row", c.eT)] (some c.eT) [] [ret (rf "row" (P c))]
def inTreeQDef : FunDef := c.fnR "InTreeQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (I c))]
def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]
def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "root") c.enul)]
def firstGeDef : FunDef :=
  c.fnP "FirstGe" [("key", .scalar kt)] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "LowerBound") [pa, rv "key"], ret (rv "_r")]
def findDef : FunDef :=
  c.fnP "Find" [("key", .scalar kt)] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "LowerBound") [pa, rv "key"]
    , when (notN c "_r") [when (eq (rf "_r" key) (rv "key")) [ret (rv "_r")]]
    , ret c.enul ]

/-! ## card `tier4`: the rest of `amc`'s `Atree` API -/

/-- `bool ElemLt(a, b)`: `a`'s key below `b`'s (`amc`'s also takes the parent,
and ignores it). -/
def elemLtDef : FunDef :=
  c.fnR "ElemLt" [("a", c.eT), ("b", c.eT)] (some (.scalar .bool)) [] [ret (lt (rf "a" key) (rf "b" key))]

/-- `E *RemoveFirst()`: the first row, taken out; `NULL` if none (`amc`'s
returns nothing). -/
def removeFirstDef : FunDef :=
  c.fnP "RemoveFirst" [] (some c.eT) [ptrL "_r" c.elem]
    [ set (lv "_r") (c.rpf "head")
    , when (notN c "_r") [call (c.fn "Remove") (c.args ++ [rv "_r"])]
    , ret (rv "_r") ]

/-- `E *LastLt(key)`: the last row whose key is below `key` — the row before
the lower bound, or the last row when there is none. -/
def lastLtDef : FunDef :=
  c.fnP "LastLt" [("key", .scalar kt)] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "LowerBound") [pa, rv "key"]
    , when (isN c "_r") [ret (c.rpf "tail")]
    , ret (rf "_r" (P c)) ]

/-- `void RemoveAll()`: `RemoveFirst` as many times as the tree holds rows
(`amc` clears every row's links by a recursive walk). -/
def removeAllDef : FunDef :=
  c.fnP "RemoveAll" [] none [u32L "_k", u32L "_i"]
    [ set (lv "_k") (c.rpf "n")
    , .forN "_i" (.var "_k") (blk [call (c.fn "RemoveFirst") c.args]) ]

def emit : Emit where
  ownerFields := [(c.pfN "root", .ptr (.strct c.elem)), (c.pfN "n", .scalar .u32),
                  (c.pfN "head", .ptr (.strct c.elem)), (c.pfN "tail", .ptr (.strct c.elem))]
  elemFields := [(L c, .ptr (.strct c.elem)), (R c, .ptr (.strct c.elem)), (U c, .ptr (.strct c.elem)),
                 (K c, .scalar .bool), (N c, .ptr (.strct c.elem)), (P c, .ptr (.strct c.elem)),
                 (I c, .scalar .bool)]
  funs := [rotDef c true, rotDef c false, insFixDef c, placeDef c key, transplantDef c, minDef c,
           delFixDef c, treeRemoveDef c, lowerBoundDef c key kt, insertImplDef c, removeImplDef c,
           insertDef c, removeDef c, firstDef c, lastDef c, nextDef c, prevDef c, inTreeQDef c,
           nDef c, emptyQDef c, firstGeDef c kt, findDef c key kt,
           -- card `tier4`
           elemLtDef c key, removeFirstDef c, lastLtDef c kt, removeAllDef c]

end Amcc.Gen.Rbtree
