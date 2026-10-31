import Amcc.Gen.Basic

/-!
# `Llist`, flavour `zd`: doubly linked, zero-terminated, tail and count

`amc`'s `zd` list (`data/dmmeta/listtype.ssim`: not circular, `haveprev`,
`instail`) with `dmmeta.llist havetail:Y havecount:Y`. The owner holds
`<f>_head`, `<f>_tail`, `<f>_n`; the element holds `$xfname_next`,
`$xfname_prev` and a membership flag `$xfname_in`. `amc` marks a row not in
the list with `next == (T*)-1`, a pointer no conforming C program can build;
the flag replaces it (`docs/DIVERGENCE.md` §1.2). `Insert` appends at the
tail (`instail`) and, like `amc`'s, does nothing on a row already in.

Generated, for owner `O`, field `f`, element `E`:

```c
void O_f_Insert(O *parent, E *row);   void O_f_Remove(O *parent, E *row);
E   *O_f_First(O *parent);            E   *O_f_Last(O *parent);
E   *O_f_Next(E *row);                E   *O_f_Prev(E *row);
E   *O_f_RemoveFirst(O *parent);      bool O_f_InLlistQ(E *row);
uint32_t O_f_N(O *parent);            bool O_f_EmptyQ(O *parent);
void O_f_RemoveAll(O *parent);        E   *O_f_qLast(O *parent);
```
(no `parent` when `O` is the root).
-/

namespace Amcc.Gen.Llist

open CSubset Amcc.Gen

variable (c : FieldCtx)

def nextF := c.xfN "next"
def prevF := c.xfN "prev"
def inF := c.xfN "in"

/-- `Insert`'s statements once the row is known not to be in the list:
`amc`'s append at the tail. -/
def insertBody : List Stmt :=
  [ set (lv "_old") (c.rpf "tail")
  , set (fx "row" (nextF c)) c.enul
  , set (fx "row" (prevF c)) (rv "_old")
  , set (fx "row" (inF c)) (bl true)
  , ifte (notNull "_old" c.elem) [set (fx "_old" (nextF c)) (rv "row")] [set (c.pf "head") (rv "row")]
  , set (c.pf "tail") (rv "row")
  , set (c.pf "n") (add (c.rpf "n") (u32l 1)) ]

def insertDef : FunDef :=
  c.fnP "Insert" [("row", c.eT)] none [ptrL "_old" c.elem]
    [ when (lnot (rf "row" (inF c))) (insertBody c) ]

/-- `Remove`'s statements once the row is known to be in the list: the unlink. -/
def removeBody : List Stmt :=
  [ set (lv "_prev") (rf "row" (prevF c))
  , set (lv "_next") (rf "row" (nextF c))
  , ifte (notNull "_prev" c.elem) [set (fx "_prev" (nextF c)) (rv "_next")] [set (c.pf "head") (rv "_next")]
  , ifte (notNull "_next" c.elem) [set (fx "_next" (prevF c)) (rv "_prev")] [set (c.pf "tail") (rv "_prev")]
  , set (fx "row" (nextF c)) c.enul
  , set (fx "row" (prevF c)) c.enul
  , set (fx "row" (inF c)) (bl false)
  , set (c.pf "n") (sub (c.rpf "n") (u32l 1)) ]

def removeDef : FunDef :=
  c.fnP "Remove" [("row", c.eT)] none [ptrL "_prev" c.elem, ptrL "_next" c.elem]
    [ when (rf "row" (inF c)) (removeBody c) ]

def firstDef : FunDef := c.fnP "First" [] (some c.eT) [] [ret (c.rpf "head")]
def lastDef : FunDef := c.fnP "Last" [] (some c.eT) [] [ret (c.rpf "tail")]
def nextDef : FunDef := c.fnR "Next" [("row", c.eT)] (some c.eT) [] [ret (rf "row" (nextF c))]
def prevDef : FunDef := c.fnR "Prev" [("row", c.eT)] (some c.eT) [] [ret (rf "row" (prevF c))]
def inQDef : FunDef := c.fnR "InLlistQ" [("row", c.eT)] (some (.scalar .bool)) [] [ret (rf "row" (inF c))]
def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]
def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "head") c.enul)]

def removeFirstDef : FunDef :=
  c.fnP "RemoveFirst" [] (some c.eT) [ptrL "_row" c.elem]
    [ set (lv "_row") (c.rpf "head")
    , when (notNull "_row" c.elem) [call (c.fn "Remove") (c.args ++ [rv "_row"])]
    , ret (rv "_row") ]

/-- `RemoveAll`: `RemoveFirst` as many times as the list holds rows. -/
def removeAllDef : FunDef :=
  c.fnP "RemoveAll" [] none [u32L "_k", u32L "_i"]
    [ set (lv "_k") (c.rpf "n")
    , .forN "_i" (.var "_k") (blk [call (c.fn "RemoveFirst") c.args]) ]

/-- `qLast`: the tail (`amc` returns it by reference; here a pointer). -/
def qLastDef : FunDef := c.fnP "qLast" [] (some c.eT) [] [ret (c.rpf "tail")]

def emit : Emit where
  ownerFields := [(c.pfN "head", .ptr (.strct c.elem)), (c.pfN "tail", .ptr (.strct c.elem)),
                  (c.pfN "n", .scalar .u32)]
  elemFields := [(nextF c, .ptr (.strct c.elem)), (prevF c, .ptr (.strct c.elem)), (inF c, .scalar .bool)]
  funs := [insertDef c, removeDef c, firstDef c, lastDef c, nextDef c, prevDef c,
           removeFirstDef c, inQDef c, nDef c, emptyQDef c, removeAllDef c, qLastDef c]

end Amcc.Gen.Llist
