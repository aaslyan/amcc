import Amcc.Gen.Llist
import Amcc.Gen.Thash
import Amcc.Gen.Ptrary
import Amcc.Gen.InlaryVar

/-!
# Cursors (card `cursors`)

`amc`'s cursor is a C++ struct with four inline functions, `Reset`,
`ValidQ`, `Next` and `Access` (`cpp/amc/{llist,thash,ptrary,lary,tary,
inlary,bheap}.cpp`, `tfunc_<Reftype>_curs`). Here it is a C struct
`<Owner>_<f>_<k>` and four functions `<Owner>_<f>_<k>_<Op>`, the cursor
passed by pointer: `k` is `curs`, `delcurs` (`Llist`) or `unordcurs`
(`Bheap`). `Reset(curs, parent)` takes the owner as `amc`'s does, except
under the root, where it takes none (as every root function).

* **Arrays** (`Lary`, `Tary`, `Inlary`, `Ptrary`; `Bheap`'s `unordcurs`):
  the struct holds the owner and an index; `ValidQ` is `index < N()`,
  `Access` is `qFind(index)`, `Next` is `index++`. `amc`'s `Ptrary` and
  `Bheap` cursors copy the element pointer and count at `Reset`; calling
  `N` and `qFind` instead gives the same walk while the array is not
  changed, and reuses their proofs. A `Bheap` gets `qFind` (`Ptrary`'s, the
  block being the same) for its `Access`.
* **`Llist`**: the struct holds the current row; `Reset` is `First()`,
  `Next` is the row's `Next`. `delcurs` also holds the next row, read before
  the body runs, so the body may take the current row out.
* **`Thash`** (chained): the struct holds the owner, the next bucket to scan
  and the current row; an internal `Skip` scans the buckets from `bucket`
  while the row is `NULL` (`amc`'s `while (!*curs.prow)` loop). `amc` keeps
  a pointer to the link (`T **prow`); CSubset has no pointer to a pointer
  field, so the row itself is kept and the scan's position is a count.
-/

namespace Amcc.Gen.Curs

open CSubset Amcc.Gen

variable (c : FieldCtx) (k : String)

/-- The cursor struct's name, `<Owner>_<f>_<k>`. -/
def sN : Ident := c.fn k
/-- The cursor pointer type. -/
def sT : ValTy := ptrT (sN c k)
/-- A cursor function, `<Owner>_<f>_<k>_<op>`. -/
def fnN (op : String) : Ident := c.fn s!"{k}_{op}"

def cf (f : Ident) : LVal := fx "curs" f
def rc (f : Ident) : Expr := rf "curs" f

/-- `Reset(curs, parent)`: `parent` second, as `amc`'s; under the root none,
and the body's `parent` is `&g_Root`. -/
def resetDef (ls : List LocalDef) (body : List Stmt) : FunDef :=
  { name := fnN c k "Reset", params := ("curs", sT c k) :: c.params, ret := none
  , locals := (if stmtMentions "parent" (blk body) then c.parentL else []) ++ ls, body := blk body }

/-- The owner of a cursor function that takes only the cursor: read from the
cursor; under the root, `&g_Root`. -/
def parentC : List LocalDef := match c.glob with
  | some g => [{ name := "parent", ty := ptrT c.owner, init := .addr (.glob g) }]
  | none => [{ name := "parent", ty := ptrT c.owner, init := rc "parent" }]

/-- A function of the cursor alone; `parent` is a local when the body names it. -/
def fnC (op : String) (r : Option ValTy) (ls : List LocalDef) (body : List Stmt) : FunDef :=
  { name := fnN c k op, params := [("curs", sT c k)], ret := r
  , locals := (if stmtMentions "parent" (blk body) then parentC c else []) ++ ls, body := blk body }

/-! ## Arrays: `index < N()`, `qFind(index)` -/

/-- The struct: the owner and the index. -/
def arrStruct : StructDef := { name := sN c k, fields := [("parent", .ptr (.strct c.owner)), ("index", .scalar .u32)] }

def aResetDef : FunDef := resetDef c k [] [set (cf "parent") (rv "parent"), set (cf "index") (u32l 0)]

/-- `ValidQ`: `index < N()`; `nArgs` is what `N` takes (a fixed `Inlary`'s
takes nothing). -/
def aValidQDef (nArgs : List Expr) : FunDef :=
  fnC c k "ValidQ" (some (.scalar .bool)) [u32L "_n"]
    [callTo "_n" (c.fn "N") nArgs, ret (lt (rc "index") (rv "_n"))]

def aAccessDef : FunDef :=
  fnC c k "Access" (some c.eT) [u32L "_i", ptrL "_r" c.elem]
    [set (lv "_i") (rc "index"), callTo "_r" (c.fn "qFind") (c.args ++ [rv "_i"]), ret (rv "_r")]

def aNextDef : FunDef := fnC c k "Next" none [] [set (cf "index") (add (rc "index") (u32l 1))]

def arrFuns (nArgs : List Expr) : List FunDef := [aResetDef c k, aValidQDef c k nArgs, aAccessDef c k, aNextDef c k]

/-! ## `Llist`: the current row (and, `delcurs`, the next) -/

def lStruct (del : Bool) : StructDef :=
  { name := sN c k, fields := [("row", .ptr (.strct c.elem))] ++ (if del then [("next", .ptr (.strct c.elem))] else []) }

/-- `delcurs`: the row after `_r`, when there is one. Every cursor function
reads the structure before it writes the cursor, so that its proof needs
nothing of where the cursor lives. -/
def lPrefetch : List Stmt :=
  [when (notNull "_r" c.elem) [callTo "_n" (c.fn "Next") [rv "_r"], set (cf "next") (rv "_n")]]

def lResetDef (del : Bool) : FunDef :=
  resetDef c k ([ptrL "_r" c.elem] ++ (if del then [ptrL "_n" c.elem] else []))
    ([callTo "_r" (c.fn "First") c.args] ++ (if del then lPrefetch c else []) ++ [set (cf "row") (rv "_r")])

def lValidQDef : FunDef := fnC c k "ValidQ" (some (.scalar .bool)) [] [ret (ne (rc "row") c.enul)]
def lAccessDef : FunDef := fnC c k "Access" (some c.eT) [] [ret (rc "row")]

def lNextDef (del : Bool) : FunDef :=
  if del then
    fnC c k "Next" none [ptrL "_r" c.elem, ptrL "_n" c.elem]
      ([set (lv "_r") (rc "next")] ++ lPrefetch c ++ [set (cf "row") (rv "_r")])
  else
    fnC c k "Next" none [ptrL "_r" c.elem, ptrL "_n" c.elem]
      [set (lv "_r") (rc "row"), callTo "_n" (c.fn "Next") [rv "_r"], set (cf "row") (rv "_n")]

def llistFuns (del : Bool) : List FunDef := [lResetDef c k del, lValidQDef c k, lAccessDef c k, lNextDef c k del]

/-! ## `Thash`: the owner, the next bucket to scan, the current row -/

def tStruct : StructDef :=
  { name := sN c k, fields := [("parent", .ptr (.strct c.owner)), ("bucket", .scalar .u32), ("row", .ptr (.strct c.elem))] }

/-- `Skip(curs)` (internal): while the row is `NULL`, the next bucket's head;
`bucket` is the bucket after the one the row came from, or `buckets_n`. -/
def tSkipDef : FunDef :=
  fnC c k "Skip" none
    [ptrL "_r" c.elem, u32L "_nb", Thash.bucketsL c "_b", u32L "_i", u32L "_k", u32L "_j", u32L "_x"]
    [ set (lv "_r") (rc "row")
    , when (isNull "_r" c.elem)
      [ set (lv "_nb") (c.rpf "buckets_n"), set (lv "_b") (c.rpf "buckets_elems")
      , set (lv "_i") (rc "bucket"), set (lv "_k") (sub (rv "_nb") (rv "_i"))
      , loopW "_j" (.var "_k") (isNull "_r" c.elem)
          [set (lv "_x") (add (rv "_i") (rv "_j")), set (lv "_r") (.rd (Thash.slot "_b" "_x"))]
      , set (cf "bucket") (add (rv "_i") (rv "_j")), set (cf "row") (rv "_r") ] ]

def tResetDef : FunDef :=
  resetDef c k []
    [ set (cf "parent") (rv "parent"), set (cf "bucket") (u32l 0), set (cf "row") c.enul
    , call (fnN c k "Skip") [rv "curs"] ]

def tNextDef : FunDef :=
  fnC c k "Next" none [ptrL "_r" c.elem, ptrL "_n" c.elem]
    [ set (lv "_r") (rc "row"), set (lv "_n") (rf "_r" (Thash.nextF c)), set (cf "row") (rv "_n")
    , call (fnN c k "Skip") [rv "curs"] ]

def thashFuns : List FunDef := [tSkipDef c k, tResetDef c k, lValidQDef c k, lAccessDef c k, tNextDef c k]

/-! ## Per field -/

/-- What a field's cursors add: structs and functions, after every other
function (they call `N`, `qFind`, `First`, `Next`). -/
structure CEmit where
  structs : List StructDef := []
  funs : List FunDef := []

def arrEmit (nArgs : List Expr) : CEmit := { structs := [arrStruct c "curs"], funs := arrFuns c "curs" nArgs }

def llistEmit : CEmit :=
  { structs := [lStruct c "curs" false, lStruct c "delcurs" true]
  , funs := llistFuns c "curs" false ++ llistFuns c "delcurs" true }

def thashEmit : CEmit := { structs := [tStruct c "curs"], funs := thashFuns c "curs" }

/-- `Bheap`'s `unordcurs`, with the `qFind` its `Access` calls. -/
def bheapEmit : CEmit :=
  { structs := [arrStruct c "unordcurs"], funs := Ptrary.qFindDef c :: arrFuns c "unordcurs" c.args }

end Amcc.Gen.Curs
