import Amcc.Gen.Basic

/-!
# `Atree`: `amc`'s AVL tree, ordered by `dmmeta.sortfld`

A port of `cpp/amc/avl.cpp`, function by function: `Connect`, `Disconnect`,
`UpdateDepth`, `TallerChild`, `Turn` (a rotation), `Rebalance`, `Propagate`
(walk to the root rebalancing, return the root), `FirstImpl`/`LastImpl`,
`InsertImpl`, the successor-splicing `Remove`, `Next`/`Prev` by parent
pointers, and `FirstGe`. Ascending by the sort field; a row goes left of a
node when its key is strictly less (`ElemLt`), so equal keys keep insertion
order to the right.

What the subset changes:
* membership is a flag `$xfname_in`, not `up == (T*)-1`;
* the depth is a `u32` (a leaf is 1), not an `i32`, and `Balance`'s sign
  test is a comparison of the two depths;
* every walk is a bounded loop that stops by its guard (the bound is never
  reached: a walk is at most a path's length); `RemoveAll`, recursive in
  `amc`, is not generated this round;
* `Find(key)` is added: `amc` has `FirstGe` and friends, the round asks for
  an exact lookup too.

Owner fields `<f>_root`, `<f>_n`; element fields `$xfname_left`, `_right`,
`_up`, `_depth`, `_in`.
-/

namespace Amcc.Gen.Atree

open CSubset Amcc.Gen

variable (c : FieldCtx) (key : Ident) (kt : ScalarTy)

def L := c.xfN "left"
def R := c.xfN "right"
def U := c.xfN "up"
def D := c.xfN "depth"
def I := c.xfN "in"

/-- `x != NULL ? x->depth : 0` -/
def depthOf (x : Ident) : Expr := .cond (notNull x c.elem) (rf x (D c)) (u32l 0)

/-- `void Connect(E *parent, E *child, bool left)` -/
def connectDef : FunDef :=
  c.fnR "Connect" [("p", c.eT), ("ch", c.eT), ("left", .scalar .bool)] none []
    [ when (notNull "p" c.elem) [ifte (rv "left") [set (fx "p" (L c)) (rv "ch")] [set (fx "p" (R c)) (rv "ch")]]
    , when (notNull "ch" c.elem) [set (fx "ch" (U c)) (rv "p")] ]

/-- `void Disconnect(E *node)` -/
def disconnectDef : FunDef :=
  c.fnR "Disconnect" [("node", c.eT)] none [ptrL "_p" c.elem]
    [ set (lv "_p") (rf "node" (U c))
    , when (notNull "_p" c.elem)
        [ifte (eq (rf "_p" (L c)) (rv "node")) [set (fx "_p" (L c)) c.enul] [set (fx "_p" (R c)) c.enul]]
    , set (fx "node" (U c)) c.enul ]

/-- `void UpdateDepth(E *node)` -/
def updateDepthDef : FunDef :=
  c.fnR "UpdateDepth" [("node", c.eT)] none [ptrL "_l" c.elem, ptrL "_r" c.elem, u32L "_dl", u32L "_dr"]
    [ set (lv "_l") (rf "node" (L c)), set (lv "_r") (rf "node" (R c))
    , set (lv "_dl") (depthOf c "_l"), set (lv "_dr") (depthOf c "_r")
    , set (fx "node" (D c)) (add (.cond (lt (rv "_dl") (rv "_dr")) (rv "_dr") (rv "_dl")) (u32l 1)) ]

/-- `E *TallerChild(E *node)`: the right child when it is deeper. -/
def tallerChildDef : FunDef :=
  c.fnR "TallerChild" [("node", c.eT)] (some c.eT) [ptrL "_l" c.elem, ptrL "_r" c.elem]
    [ set (lv "_l") (rf "node" (L c)), set (lv "_r") (rf "node" (R c))
    , ret (.cond (lt (depthOf c "_l") (depthOf c "_r")) (rv "_r") (rv "_l")) ]

/-- `void Turn(E *from, E *to)`: rotate `from` above its parent `to`. -/
def turnDef : FunDef :=
  c.fnR "Turn" [("from", c.eT), ("to", c.eT)] none [ptrL "_root" c.elem, ptrL "_orphan" c.elem, boolL "_dir"]
    [ set (lv "_root") (rf "to" (U c))
    , set (lv "_dir") (land (notNull "_root" c.elem) (eq (rf "_root" (L c)) (rv "to")))
    , call (c.fn "Connect") [rv "_root", rv "from", rv "_dir"]
    , set (lv "_dir") (eq (rf "to" (L c)) (rv "from"))
    , ifte (rv "_dir") [set (lv "_orphan") (rf "from" (R c))] [set (lv "_orphan") (rf "from" (L c))]
    , call (c.fn "Connect") [rv "from", rv "to", lnot (rv "_dir")]
    , call (c.fn "Connect") [rv "to", rv "_orphan", rv "_dir"] ]

/-- `void Rebalance(E *node)`: one AVL repair at `node`. -/
def rebalanceDef : FunDef :=
  c.fnR "Rebalance" [("node", c.eT)] none
    [ptrL "_l" c.elem, ptrL "_r" c.elem, ptrL "_d1" c.elem, ptrL "_d2" c.elem, ptrL "_t" c.elem,
     ptrL "_a" c.elem, ptrL "_b" c.elem, u32L "_dl", u32L "_dr", u32L "_el", u32L "_er", boolL "_turn"]
    [ set (lv "_l") (rf "node" (L c)), set (lv "_r") (rf "node" (R c))
    , set (lv "_dl") (depthOf c "_l"), set (lv "_dr") (depthOf c "_r")
    -- |balance| > 1
    , when (lor (lt (add (rv "_dr") (u32l 1)) (rv "_dl")) (lt (add (rv "_dl") (u32l 1)) (rv "_dr")))
      [ callTo "_d1" (c.fn "TallerChild") [rv "node"]
      , callTo "_d2" (c.fn "TallerChild") [rv "_d1"]
      , set (lv "_a") (rf "_d1" (L c)), set (lv "_b") (rf "_d1" (R c))
      , set (lv "_el") (depthOf c "_a"), set (lv "_er") (depthOf c "_b")
      , set (lv "_turn") (land (ne (rv "_el") (rv "_er"))
          (ne (eq (rf "node" (L c)) (rv "_d1")) (eq (rf "_d1" (L c)) (rv "_d2"))))
      , when (rv "_turn")
        [ call (c.fn "Turn") [rv "_d2", rv "_d1"]
        , set (lv "_t") (rv "_d1"), set (lv "_d1") (rv "_d2"), set (lv "_d2") (rv "_t") ]
      , call (c.fn "Turn") [rv "_d1", rv "node"]
      , call (c.fn "UpdateDepth") [rv "node"]
      , call (c.fn "UpdateDepth") [rv "_d2"]
      , call (c.fn "UpdateDepth") [rv "_d1"] ] ]

/-- `E *Propagate(E *node)`: repair every ancestor; return the root. -/
def propagateDef : FunDef :=
  c.fnR "Propagate" [("pnode", c.eT)] (some c.eT) [ptrL "_node" c.elem, ptrL "_root" c.elem, u32L "_it"]
    [ set (lv "_node") (rv "pnode")
    , loopW "_it" maxIt (notNull "_node" c.elem)
      [ call (c.fn "UpdateDepth") [rv "_node"]
      , call (c.fn "Rebalance") [rv "_node"]
      , set (lv "_root") (rv "_node")
      , set (lv "_node") (rf "_node" (U c)) ]
    , ret (rv "_root") ]

/-- `E *FirstImpl(E *root)` / `LastImpl`: the leftmost (rightmost) node. -/
def extremeImplDef (op : String) (dir : Ident) : FunDef :=
  c.fnR op [("root", c.eT)] (some c.eT) [ptrL "_r" c.elem, ptrL "_s" c.elem, u32L "_it"]
    [ set (lv "_r") (rv "root")
    , when (notNull "_r" c.elem) [set (lv "_s") (rf "_r" dir)]
    , loopW "_it" maxIt (notNull "_s" c.elem)
      [ set (lv "_r") (rv "_s"), set (lv "_s") (rf "_r" dir) ]
    , ret (rv "_r") ]

def firstImplDef := extremeImplDef c "FirstImpl" (L c)
def lastImplDef := extremeImplDef c "LastImpl" (R c)

def inTreeQDef : FunDef := c.fnR "InTreeQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (I c))]
def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]
def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "root") c.enul)]

def firstDef : FunDef :=
  c.fnP "First" [] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "FirstImpl") [c.rpf "root"], ret (rv "_r")]
def lastDef : FunDef :=
  c.fnP "Last" [] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "LastImpl") [c.rpf "root"], ret (rv "_r")]

/-- `Next` (`Prev`): the leftmost of the right subtree, else the first
ancestor reached from its left (right). -/
def stepDef (op : String) (side : Ident) (impl : String) : FunDef :=
  c.fnR op [("row", c.eT)] (some c.eT) [ptrL "_r" c.elem, ptrL "_u" c.elem, ptrL "_s" c.elem, u32L "_it"]
    [ set (lv "_r") (rv "row")
    , set (lv "_s") (rf "_r" side)
    , ifte (isNull "_s" c.elem)
      [ set (lv "_u") (rf "_r" (U c))
      , loopW "_it" maxIt (land (notNull "_u" c.elem) (eq (rf "_u" side) (rv "_r")))
        [ set (lv "_r") (rv "_u"), set (lv "_u") (rf "_r" (U c)) ]
      , set (lv "_r") (rv "_u") ]
      [ callTo "_r" (c.fn impl) [rv "_s"] ]
    , ret (rv "_r") ]

def nextDef := stepDef c "Next" (R c) "FirstImpl"
def prevDef := stepDef c "Prev" (L c) "LastImpl"

/-- `void InsertImpl(E *parent, E *row)`: walk down from `p`, connect. -/
def insertImplDef : FunDef :=
  c.fnR "InsertImpl" [("p", c.eT), ("row", c.eT)] none
    [ptrL "_p" c.elem, ptrL "_side" c.elem, boolL "_left", boolL "_stop", u32L "_it"]
    [ set (lv "_p") (rv "p")
    , set (lv "_stop") (isNull "_p" c.elem)
    , loopW "_it" maxIt (lnot (rv "_stop"))
      [ set (lv "_left") (lt (rf "row" key) (rf "_p" key))
      , ifte (rv "_left") [set (lv "_side") (rf "_p" (L c))] [set (lv "_side") (rf "_p" (R c))]
      , ifte (isNull "_side" c.elem) [set (lv "_stop") (bl true)] [set (lv "_p") (rv "_side")] ]
    , call (c.fn "Connect") [rv "_p", rv "row", rv "_left"] ]

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none [ptrL "_r" c.elem]
    [ when (lnot (rf "row" (I c)))
      [ set (fx "row" (L c)) c.enul, set (fx "row" (R c)) c.enul, set (fx "row" (U c)) c.enul
      , set (fx "row" (D c)) (u32l 1), set (fx "row" (I c)) (bl true)
      , set (c.pf "n") (add (c.rpf "n") (u32l 1))
      , call (c.fn "InsertImpl") [c.rpf "root", rv "row"]
      , callTo "_r" (c.fn "Propagate") [rv "row"]
      , set (c.pf "root") (rv "_r") ] ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none
    [ptrL "_next" c.elem, ptrL "_leaf" c.elem, ptrL "_root" c.elem, ptrL "_prop" c.elem,
     ptrL "_l" c.elem, ptrL "_r" c.elem, ptrL "_t" c.elem, boolL "_dir"]
    [ when (rf "row" (I c))
      [ when (lt (u32l 1) (rf "row" (D c)))
        [ set (lv "_l") (rf "row" (L c)), set (lv "_r") (rf "row" (R c))
        , ifte (lt (depthOf c "_l") (depthOf c "_r"))
            [callTo "_next" (c.fn "FirstImpl") [rv "_r"]]
            [callTo "_next" (c.fn "LastImpl") [rv "_l"]]
        , callTo "_leaf" (c.fn "TallerChild") [rv "_next"]
        , when (notNull "_leaf" c.elem) [call (c.fn "Turn") [rv "_leaf", rv "_next"]] ]
      , set (lv "_root") (rf "row" (U c))
      , set (lv "_prop") (rv "_root")
      , when (notNull "_next" c.elem)
        [ ifte (eq (rf "_next" (U c)) (rv "row")) [set (lv "_prop") (rv "_next")] [set (lv "_prop") (rf "_next" (U c))]
        , call (c.fn "Disconnect") [rv "_next"]
        , call (c.fn "Connect") [rv "_next", rf "row" (L c), bl true]
        , call (c.fn "Connect") [rv "_next", rf "row" (R c), bl false] ]
      , set (lv "_dir") (land (notNull "_root" c.elem) (eq (rf "_root" (L c)) (rv "row")))
      , call (c.fn "Connect") [rv "_root", rv "_next", rv "_dir"]
      , ifte (notNull "_prop" c.elem)
          [callTo "_t" (c.fn "Propagate") [rv "_prop"], set (c.pf "root") (rv "_t")]
          [set (c.pf "root") (rv "_next")]
      , set (fx "row" (D c)) (u32l 0), set (fx "row" (L c)) c.enul, set (fx "row" (R c)) c.enul
      , set (fx "row" (U c)) c.enul, set (fx "row" (I c)) (bl false)
      , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ] ]

/-- `E *Find(key)`: a row with this key, or `NULL`. -/
def findDef : FunDef :=
  c.fnP "Find" [("key", .scalar kt)] (some c.eT) [ptrL "_p" c.elem, u32L "_it"]
    [ set (lv "_p") (c.rpf "root")
    , loopW "_it" maxIt (land (notNull "_p" c.elem) (ne (rf "_p" key) (rv "key")))
      [ ifte (lt (rv "key") (rf "_p" key)) [set (lv "_p") (rf "_p" (L c))] [set (lv "_p") (rf "_p" (R c))] ]
    , ret (rv "_p") ]

/-- `E *FirstGe(key)`: the first row whose key is at least `key`. -/
def firstGeDef : FunDef :=
  c.fnP "FirstGe" [("key", .scalar kt)] (some c.eT)
    [ptrL "_p" c.elem, ptrL "_side" c.elem, boolL "_left", boolL "_stop", u32L "_it", u32L "_jt"]
    [ set (lv "_p") (c.rpf "root")
    , set (lv "_stop") (isNull "_p" c.elem)
    , loopW "_it" maxIt (lnot (rv "_stop"))
      [ set (lv "_left") (le (rv "key") (rf "_p" key))
      , ifte (rv "_left") [set (lv "_side") (rf "_p" (L c))] [set (lv "_side") (rf "_p" (R c))]
      , ifte (isNull "_side" c.elem) [set (lv "_stop") (bl true)] [set (lv "_p") (rv "_side")] ]
    , loopW "_jt" maxIt (land (notNull "_p" c.elem) (lt (rf "_p" key) (rv "key")))
      [ callTo "_p" (c.fn "Next") [rv "_p"] ]
    , ret (rv "_p") ]

def emit : Emit where
  ownerFields := [(c.pfN "root", .ptr (.strct c.elem)), (c.pfN "n", .scalar .u32)]
  elemFields := [(L c, .ptr (.strct c.elem)), (R c, .ptr (.strct c.elem)), (U c, .ptr (.strct c.elem)),
                 (D c, .scalar .u32), (I c, .scalar .bool)]
  funs := [connectDef c, disconnectDef c, updateDepthDef c, tallerChildDef c, turnDef c, rebalanceDef c,
           propagateDef c, firstImplDef c, lastImplDef c, inTreeQDef c, nDef c, emptyQDef c,
           firstDef c, lastDef c, nextDef c, prevDef c, insertImplDef c key, insertDef c,
           removeDef c, findDef c key kt, firstGeDef c key kt]

end Amcc.Gen.Atree
