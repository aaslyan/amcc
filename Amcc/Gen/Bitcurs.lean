import Amcc.Gen.Bitset
import Amcc.Gen.Curs

/-!
# `Bitset.bitcurs`: a cursor over the set bits (card `t6a`)

`amc`'s `bitcurs` (`tfunc_Bitset_bitcurs`) walks the indexes of the bits
set, lowest first: the struct holds the words and the current bit; `Reset`
finds the first bit set, `Next` the next one after the current
(`u64_BitScanForward`), `ValidQ` is `bit < N * W`, `Access` the bit's index.
For a one-word bit set (`Gen/Bitset.lean`) the cursor is the C struct
`<O>_<f>_bitcurs { O *parent; u32 bit; }` and four functions
`<O>_<f>_bitcurs_<Op>`, as the other cursors (card `cursors`):

* `Reset(curs, parent)`: `bit` is the first bit set, `W` when none;
* `Next(curs)`: `bit` is the first bit set above it, `W` when none;
* `ValidQ(curs)`: `bit < W`; `Access(curs)`: `bit` (`amc`: `int&`).

The search is a loop over the `W` bits keeping the first one at or above
`_k` that is set (`_r`, `W` until one is found), not a library bit scan. It
reads the word before it writes the cursor.
-/

namespace Amcc.Gen.Bitcurs

open CSubset Amcc.Gen Bitset Curs

variable (b : Bs)

def k : String := "bitcurs"

/-- The struct: the owner and the current bit. -/
def struct : StructDef := { name := sN b.c k, fields := [("parent", .ptr (.strct b.c.owner)), ("bit", .scalar .u32)] }

/-- The loop's test: none found yet, `_i ≥ _k`, and bit `_i` set. -/
def testE : Expr :=
  land (eq (rv "_r") (u32l b.w)) (land (le (rv "_k") (rv "_i")) (ne (bitAt b b.c.fld) (b.lit 0)))

/-- The search's loop. -/
def loopS : Stmt := .forN "_i" (.lit b.w) (when (testE b) [set (lv "_r") (rv "_i")])

/-- The search: `_r` the first bit `≥ _k` set, `W` when none. -/
def scan : List Stmt := [set (lv "_r") (u32l b.w), loopS b]

def ls : List LocalDef := [u32L "_k", u32L "_r", u32L "_i"]

def resetDef : FunDef :=
  Curs.resetDef b.c k (ls) (scan b ++ [set (cf "parent") (rv "parent"), set (cf "bit") (rv "_r")])

def nextDef : FunDef :=
  fnC b.c k "Next" none (ls)
    ([set (lv "_k") (add (rc "bit") (u32l 1))] ++ scan b ++ [set (cf "bit") (rv "_r")])

def validQDef : FunDef := fnC b.c k "ValidQ" (some (.scalar .bool)) [] [ret (lt (rc "bit") (u32l b.w))]

def accessDef : FunDef := fnC b.c k "Access" (some (.scalar .u32)) [] [ret (rc "bit")]

def funs : List FunDef := [resetDef b, validQDef b, accessDef b, nextDef b]

end Amcc.Gen.Bitcurs
