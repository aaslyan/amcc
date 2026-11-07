import Amcc.Gen.Seq

/-!
# `Lary`: the level array (card `lary`)

`amc`'s `Lary` (`cpp/amc/lary.cpp`) is its pool with permanent pointers:
row `t` lives on level `k = log2 (t+1)` at index `t + 1 - 2^k`, level `k`
holds `2^k` rows, and a level, once allocated, never moves. The owner keeps
`<f>_lary`, 32 level pointers (`NULL` until the level is needed), and
`<f>_n`, the number of rows.

* `qFind(i)` finds the level by a loop (`levSS`: `_s` doubles while
  `_s ≤ _j`, `_j` losing `_s` each round; CSubset has no bit scan), reads the
  level pointer and returns `&(*_a)[_j]`. `Find(i)` checks `i < n` and calls
  it; `Last()` is `Find(n - 1)`, `NULL` when empty, as in `amc`.
* `AllocMem()` finds the new row's level the same way, allocates the level
  (`2^k` elements, its own block) when it is still `NULL`, and returns the
  slot, `NULL` when the allocator refuses or the array holds `2^31 - 1` rows
  (levels 0–30; `amc`'s count is an `i32`). `AllocMaybe()` clears the slot;
  `Alloc()` traps instead of returning `NULL` (`Tpool.allocDef`).
* `RemoveLast()` drops the last row, calling `<E>_Unxref` on it first when
  `E` has xrefs (`amc`'s destructor); `RemoveAll()` sets `n = 0`, or with
  xrefs runs `RemoveLast` `n` times. Levels are never freed.

`amc`'s `Init` preallocates levels 0–3 in one block by pointer arithmetic;
here the zero state is empty and every level is its own block
(`docs/DIVERGENCE.md` §4.14).
-/

namespace Amcc.Gen

open CSubset

namespace Lary

variable (c : FieldCtx) (structs : List StructDef)

/-- The number of level pointers (`amc`'s `nlevels`). -/
def nLevels : Nat := 32

/-- The most rows a `Lary` holds: levels 0–30. -/
def maxRows : Nat := 2147483647

/-- A level: a heap array of elements (`Tary`'s block type). -/
def arrTy : Ty := Tary.arrTy c

/-- Level pointer `_k` on the owner: `parent->f_lary[_k]`. -/
def lvl : LVal := .idx (c.pf "lary") (.var "_k")

/-- The level and index of row `src`: `_k`, `_j`, with `_s = 2^_k`. -/
def levSS (src : Expr) : List Stmt :=
  [ set (lv "_j") src, set (lv "_s") (u32l 1), set (lv "_k") (u32l 0)
  , loopW "_it" (.lit nLevels) (le (rv "_s") (rv "_j"))
      [ set (lv "_j") (sub (rv "_j") (rv "_s")), set (lv "_s") (add (rv "_s") (rv "_s"))
      , set (lv "_k") (add (rv "_k") (u32l 1)) ] ]

/-- The level loop's locals. -/
def levLs : List LocalDef := [u32L "_j", u32L "_s", u32L "_k", u32L "_it", Tary.arrL c "_a"]

def nDef : FunDef := c.fnP "N" [] (some (.scalar .u32)) [] [ret (c.rpf "n")]

def emptyQDef : FunDef := c.fnP "EmptyQ" [] (some (.scalar .bool)) [] [ret (eq (c.rpf "n") (u32l 0))]

/-- `E *qFind(i)`: row `i`, unchecked. -/
def qFindDef : FunDef :=
  c.fnP "qFind" [("i", .scalar .u32)] (some c.eT) (levLs c)
    (levSS (rv "i") ++ [set (lv "_a") (.rd (lvl c)), ret (.addr (Tary.at_ "_a" "_j"))])

/-- `E *Find(i)`: row `i`, or `NULL` past the end. -/
def findDef : FunDef :=
  c.fnP "Find" [("i", .scalar .u32)] (some c.eT) [ptrL "_r" c.elem]
    [ when (le (c.rpf "n") (rv "i")) [ret c.enul]
    , callTo "_r" (c.fn "qFind") (c.args ++ [rv "i"]), ret (rv "_r") ]

/-- `E *Last()`: `Find(n - 1)`, `NULL` when empty. -/
def lastDef : FunDef :=
  c.fnP "Last" [] (some c.eT) [ptrL "_r" c.elem]
    [callTo "_r" (c.fn "Find") (c.args ++ [sub (c.rpf "n") (u32l 1)]), ret (rv "_r")]

/-- `E *AllocMem()`: the next row's slot, its level allocated if needed;
`NULL` when full or refused. The slot is not cleared. -/
def allocMemDef : FunDef :=
  c.fnP "AllocMem" [] (some c.eT) (u32L "_i" :: levLs c)
    ([ set (lv "_i") (c.rpf "n"), when (le (u32l maxRows) (rv "_i")) [ret c.enul] ]
     ++ levSS (rv "_i") ++
     [ set (lv "_a") (.rd (lvl c))
     , when (eq (rv "_a") (.null (arrTy c)))
       [ .alloc "_a" (arrTy c) (some (.var "_s"))
       , when (eq (rv "_a") (.null (arrTy c))) [ret c.enul]
       , set (lvl c) (rv "_a") ]
     , set (c.pf "n") (add (rv "_i") (u32l 1))
     , ret (.addr (Tary.at_ "_a" "_j")) ])

/-- `E *AllocMaybe()`: `AllocMem`, the row cleared. -/
def allocMaybeDef : FunDef :=
  c.fnP "AllocMaybe" [] (some c.eT) [ptrL "_r" c.elem]
    [ callTo "_r" (c.fn "AllocMem") c.args
    , when (notNull "_r" c.elem) (zeroAt structs (.deref "_r") (.strct c.elem))
    , ret (rv "_r") ]

/-- `void RemoveLast()`: drop the last row (out of its indexes first). -/
def removeLastDef (unxref : Option Ident) : FunDef :=
  c.fnP "RemoveLast" [] none (match unxref with | some _ => [ptrL "_r" c.elem] | none => [])
    [ when (lt (u32l 0) (c.rpf "n"))
      ((match unxref with
        | some u => [ callTo "_r" (c.fn "qFind") (c.args ++ [sub (c.rpf "n") (u32l 1)]), call u [rv "_r"] ]
        | none => [])
       ++ [set (c.pf "n") (sub (c.rpf "n") (u32l 1))]) ]

/-- `void RemoveAll()`: no rows. -/
def removeAllDef (unxref : Option Ident) : FunDef :=
  match unxref with
  | none => c.fnP "RemoveAll" [] none [] [set (c.pf "n") (u32l 0)]
  | some _ =>
    c.fnP "RemoveAll" [] none [u32L "_i", u32L "_k"]
      [ set (lv "_k") (c.rpf "n"), .forN "_i" (.var "_k") (blk [call (c.fn "RemoveLast") c.args]) ]

def emit (unxref : Option Ident) : Emit where
  ownerFields := [(c.pfN "lary", .arr (.ptr (arrTy c)) nLevels), (c.pfN "n", .scalar .u32)]
  funs := [nDef c, emptyQDef c, qFindDef c, findDef c, lastDef c, allocMemDef c, allocMaybeDef c structs,
           Tpool.allocDef c, removeLastDef c unxref, removeAllDef c unxref]

end Lary

end Amcc.Gen
