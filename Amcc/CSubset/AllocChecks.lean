import Amcc.CSubset.Wf
import Amcc.Codegen.Parse

/-!
# Allocation, exercised

`Stmt.alloc` and `Stmt.free` on a small program: a row (`node`) allocated,
written, read and freed, and an array of a run-time count. The evaluator's
answers are kernel-checked (`rfl`) where the run is short; the printed text
and its read-back are compiled `#guard`s (the kernel builds strings far too
slowly). Each negative well-formedness case breaks one rule and names it.
-/

namespace CSubset
namespace AllocChecks

def tNode : Ty := .strct "node"
def u64 : Ty := .scalar .u64
def tArr : Ty := .arr u64 1024

def node : StructDef := { name := "node", fields := [("key", u64), ("next", .ptr tNode)] }

/-- `node *mk(uint64_t k)`: a fresh row, its key set; `NULL` when refused. -/
def mk : FunDef :=
  { name := "mk", params := [("k", .scalar .u64)], ret := some (.ptr tNode),
    locals := [{ name := "n", ty := .ptr tNode, init := .null tNode }],
    body := Stmt.block [
      .alloc "n" tNode none,
      Stmt.when (.bin .ne (.rd (.var "n")) (.null tNode))
        (.assign (.fld (.deref "n") "key") (.rd (.var "k"))),
      .ret (some (.rd (.var "n")))] }

/-- `uint64_t key(node *n)`. -/
def key : FunDef :=
  { name := "key", params := [("n", .ptr tNode)], ret := some (.scalar .u64), locals := [],
    body := .ret (some (.rd (.fld (.deref "n") "key"))) }

/-- `void rm(node *n)`: free the row. -/
def rm : FunDef :=
  { name := "rm", params := [("n", .ptr tNode)], ret := none, locals := [],
    body := .free "n" tNode }

/-- `uint64_t (*arr(uint32_t c))[1024]`: an array of `c` zeroed words, the
first set to 7 (`c ≥ 1`). -/
def arr : FunDef :=
  { name := "arr", params := [("c", .scalar .u32)], ret := some (.ptr tArr),
    locals := [{ name := "t", ty := .ptr tArr, init := .null tArr }],
    body := Stmt.block [
      .alloc "t" tArr (some (.var "c")),
      .assign (.idx (.deref "t") (.lit 0)) (.lit (.u64 7)),
      .ret (some (.rd (.var "t")))] }

/-- `void rmArr(uint64_t (*t)[1024])`. -/
def rmArr : FunDef :=
  { name := "rmArr", params := [("t", .ptr tArr)], ret := none, locals := [],
    body := .free "t" tArr }

def prog : Program := { structs := [node], globals := [], funs := [mk, key, rm, arr, rmArr] }

/-- checked by: `lake build` -/
example : Wf.check prog = [] := rfl

def m0 : Mem := { glb := [], hp := [], next := 0 }

def p0 : Value := .ptr ⟨.blk 0, []⟩

/-- A granted row: block `0`, zeroed then keyed; the history records it.

checked by: `lake build` -/
example : callFun prog m0 "mk" [.u64 5] =
    .ok ({ m0 with hp := [(0, .strct [("key", .u64 5), ("next", .null)])], next := 1,
                   ah := [.alloc ⟨tNode, none⟩ 0] }, some p0) := rfl

/-- The allocator that refuses everything. -/
def refuseAll : Alloc := ⟨fun _ _ => false⟩

/-- A refusal is a value: `NULL`, nothing allocated, the refusal recorded.

checked by: `lake build` -/
example : callFun prog { m0 with al := refuseAll } "mk" [.u64 5] =
    .ok ({ m0 with al := refuseAll, ah := [.refuse ⟨tNode, none⟩] }, some .null) := rfl

/-- Allocate, read back, free; a second free is a use after free, a read
after the free likewise.

checked by: `lake build` -/
example :
    (do let (m1, _) ← callFun prog m0 "mk" [.u64 5]
        let (_, k) ← callFun prog m1 "key" [p0]
        let (m2, _) ← callFun prog m1 "rm" [p0]
        pure (k, m2.hp, m2.ah)) =
    (.ok (some (.u64 5), [], [.free 0, .alloc ⟨tNode, none⟩ 0]) :
      Except Err (Option Value × Heap × List AllocEv)) := rfl

example :
    (do let (m1, _) ← callFun prog m0 "mk" [.u64 5]
        let (m2, _) ← callFun prog m1 "rm" [p0]
        callFun prog m2 "rm" [p0]) = .error .useAfterFree := rfl

example :
    (do let (m1, _) ← callFun prog m0 "mk" [.u64 5]
        let (m2, _) ← callFun prog m1 "rm" [p0]
        callFun prog m2 "key" [p0]) = .error .useAfterFree := rfl

/-- Freeing `NULL`, and the inside of a block, are errors.

checked by: `lake build` -/
example : callFun prog m0 "rm" [.null] = .error .nullDeref := rfl

example :
    (do let (m1, _) ← callFun prog m0 "mk" [.u64 5]
        callFun prog m1 "rm" [.ptr ⟨.blk 0, [.fld "next"]⟩]) = .error .badFree := rfl

/-- An array of a run-time count: three zeroed words, the first set.

checked by: `lake build` -/
example : callFun prog m0 "arr" [.u32 3] =
    .ok ({ m0 with hp := [(0, .arr [.u64 7, .u64 0, .u64 0])], next := 1,
                   ah := [.alloc ⟨u64, some 3⟩ 0] }, some p0) := rfl

/-- A count above the type's bound is out of range; so is a subscript past
the count.

checked by: `lake build` -/
example : callFun prog m0 "arr" [.u32 1025] = .error .oob := rfl
example : callFun prog m0 "arr" [.u32 0] = .error .oob := rfl

/-! ## Well-formedness: one rule each -/

def withFun (fd : FunDef) : Program := { structs := [node], globals := [], funs := [fd] }

/-- A count on a row type. -/
example : Wf.check (withFun { mk with body := Stmt.block [.alloc "n" tNode (some (.lit 2)), .ret (some (.rd (.var "n")))] }) =
    ["alloc into n: a count needs an array type"] := rfl

/-- An array without a count. -/
example : Wf.check (withFun { arr with body := Stmt.block [.alloc "t" tArr none, .ret (some (.rd (.var "t")))] }) =
    ["alloc into t: an array needs a count"] := rfl

/-- A target of another pointer type. -/
example : Wf.check (withFun { mk with body := Stmt.block [.alloc "n" u64 none, .ret (some (.rd (.var "n")))] }) =
    ["alloc: n is not a local of the allocated pointer type"] := rfl

/-- Freeing through a pointer of another type. -/
example : Wf.check (withFun { rm with body := .free "n" u64 }) =
    ["free: n is not a local of the freed pointer type"] := rfl

/-- An unknown struct. -/
example : Wf.check { structs := [], globals := [], funs := [{ mk with locals := [{ name := "n", ty := .ptr (.strct "zz"), init := .null (.strct "zz") }], ret := none, body := .alloc "n" (.strct "zz") none }] } =
    ["alloc into n: unknown struct zz"] := rfl

/-! ## The printed C, and reading it back -/

open Codegen

#guard Print.stmt {} 1 mk.body ==
  "  n = amcc_alloc(sizeof(struct node));\n  if (n != NULL) {\n    n->key = k;\n  }\n  return n;\n"
#guard Print.stmt {} 1 rm.body == "  amcc_free(n, sizeof(struct node));\n"
#guard Print.stmt {} 1 arr.body ==
  "  t = amcc_alloc_n(c, sizeof(uint64_t));\n  (*t)[0u] = 7ull;\n  return t;\n"
#guard Print.stmt {} 1 rmArr.body == "  amcc_free_n(t);\n"

-- The runtime's header is included exactly when the program allocates.
#guard (Print.program prog).startsWith
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n#include \"amcc_alloc.h\"\n\ntypedef struct node"
#guard !((Print.program { prog with funs := [key] }).splitOn "amcc_alloc.h").length > 1

-- `parse (print P) = P`, by the two printed halves.
#guard Parse.program2 prog.hosts (Parse.headerBody (Codegen.header prog))
  (Parse.implBody prog.structs (Codegen.impl prog)) == some prog

-- Without the include, the same bodies do not read back.
#guard (Parse.program2 prog.hosts
  ((Parse.headerBody (Codegen.header prog)).drop "#include \"amcc_alloc.h\"\n\n".length)
  (Parse.implBody prog.structs (Codegen.impl prog))).isNone

end AllocChecks
end CSubset
