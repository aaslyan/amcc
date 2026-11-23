import Amcc.Codegen.Print
import Amcc.Templates.ArrayTable

/-!
# AMCC — Phase 4: the printer, exercised

Golden tests: the printed C for the example schemas, byte for byte. The
printer is a trusted component, so these checks are its whole regression
story inside `lake build` — a change to the printed output fails here and
must be a conscious decision. (The behavioural check — that the printed C
*compiles and computes the same answers* as `execStmt` — cannot run inside
`lake build`; that is `scripts/smoke.sh`.)

The small `rfl` checks pin the declarator recursion, which is the one piece
of the printer with actual room to be wrong (C's inside-out declarator
syntax); the full-program golden is `#guard`, since a kilobyte-scale string
equality has no business in kernel reduction.
-/

namespace Codegen
namespace PrintChecks

open CSubset Templates.ArrayTable

/-! ## The declarator recursion, kernel-checked -/

/-- checked by: `lake build` -/
example : Print.declare (.scalar .u32) "x" = "uint32_t x" := rfl

/-- Arrays extend the declarator left to right. -/
example : Print.declare (.arr (.arr (.scalar .u64) 3) 2) "m"
    = "uint64_t m[2][3]" := rfl

/-- A plain pointer needs no parentheses. -/
example : Print.declare (.ptr (.strct "order_row")) "p"
    = "struct order_row *p" := rfl

/-- Pointer *to an array* does, or `*p[2]` would bind as an array of
pointers. -/
example : Print.declare (.ptr (.arr (.scalar .u64) 2)) "p"
    = "uint64_t (*p)[2]" := rfl

/-- Literal suffixes: no integer literal has a surprising promoted type. -/
example : Print.lit (.u32 4) = "4u" := rfl
example : Print.lit (.u64 0) = "0ull" := rfl
example : Print.lit (.u64 0x8000000000000000) = "0x8000000000000000ull" := rfl

/-! ## The full translation unit for `orders`, byte for byte -/

private def ordersGolden : String :=
"#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

typedef struct order_row {
  uint64_t id;
  uint64_t price;
  uint64_t qty;
  bool occupied;
} order_row;

static struct order_row g_order[4];

struct order_row *order_Find(uint64_t id) {
  uint32_t _i = 0u;
  for (_i = 0u; _i < 4u; ++_i) {
    if (g_order[_i].occupied && (g_order[_i].id == id)) {
      return (&g_order[_i]);
    }
  }
  return NULL;
}

bool order_InsertMaybe(uint64_t id, uint64_t price, uint64_t qty) {
  struct order_row *_at = NULL;
  uint32_t _j = 0u;
  _at = order_Find(id);
  if (_at != NULL) {
    _at->price = price;
    _at->qty = qty;
    return true;
  }
  for (_j = 0u; _j < 4u; ++_j) {
    if (!g_order[_j].occupied) {
      g_order[_j].occupied = true;
      g_order[_j].id = id;
      g_order[_j].price = price;
      g_order[_j].qty = qty;
      return true;
    }
  }
  return false;
}

bool order_Remove(uint64_t id) {
  struct order_row *_at = NULL;
  _at = order_Find(id);
  if (_at != NULL) {
    _at->occupied = false;
    return true;
  }
  return false;
}
"

/- checked by: `lake build` (compiled `#guard`, not kernel `rfl`) -/
#guard Print.program (genC Schema.Examples.orders) == ordersGolden

/- The degenerate schema — no value fields, so no getters and an insert whose
present-key branch rewrites nothing. checked by: `lake build` -/
#guard Print.program (genC Schema.Examples.keysOnly)
    == "#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

typedef struct tag_row {
  uint32_t k;
  bool occupied;
} tag_row;

static struct tag_row g_tag[2];

struct tag_row *tag_Find(uint32_t k) {
  uint32_t _i = 0u;
  for (_i = 0u; _i < 2u; ++_i) {
    if (g_tag[_i].occupied && (g_tag[_i].k == k)) {
      return (&g_tag[_i]);
    }
  }
  return NULL;
}

bool tag_InsertMaybe(uint32_t k) {
  struct tag_row *_at = NULL;
  uint32_t _j = 0u;
  _at = tag_Find(k);
  if (_at != NULL) {
    return true;
  }
  for (_j = 0u; _j < 2u; ++_j) {
    if (!g_tag[_j].occupied) {
      g_tag[_j].occupied = true;
      g_tag[_j].k = k;
      return true;
    }
  }
  return false;
}

bool tag_Remove(uint32_t k) {
  struct tag_row *_at = NULL;
  _at = tag_Find(k);
  if (_at != NULL) {
    _at->occupied = false;
    return true;
  }
  return false;
}
"

/-! ## The local extensions: trap, `/`, `%` (`README-VENDORED.md`) -/

/-- `q = a / b; if (q % 2 == 1) trap 7; return q;` -/
def divTrap : Program where
  structs := []
  globals := []
  funs := [{ name := "f", params := [("a", .scalar .u64), ("b", .scalar .u64)],
             ret := some (.scalar .u64), locals := [LocalDef.zeroed "q" .u64],
             body := .seq (.assign (.var "q") (.bin .div (.rd (.var "a")) (.rd (.var "b"))))
               (.seq (.when (.bin .eq (.bin .mod (.rd (.var "q")) (.lit (.u64 2))) (.lit (.u64 1)))
                   (.trap 7))
                 (.ret (some (.rd (.var "q"))))) }]

/-- Well-formed. checked by: `lake build` -/
example : Wf.check divTrap = [] := by decide

/-- A trap code must fit in `int`. -/
example : Wf.checkStmt ⟨[], [], [], [], [], []⟩ none (.trap (2 ^ 31)) = ["trap code 2147483648 does not fit in int"] := rfl

-- The prototype appears, and the trap prints as the runtime call.
#guard Print.program divTrap ==
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n" ++
  "_Noreturn void me_trap(int code);\n\n" ++
  "uint64_t f(uint64_t a, uint64_t b) {\n  uint64_t q = 0ull;\n  q = (a / b);\n" ++
  "  if ((q % 2ull) == 1ull) {\n    me_trap(7);\n  }\n  return q;\n}\n"

-- C's quotient; an odd quotient traps with its code; a zero divisor is
-- `divZero`.
#guard (match callFun divTrap { glb := [], hp := [], next := 0 } "f" [.u64 9, .u64 2] with
  | .ok (_, some (.u64 4)) => true | _ => false)
#guard (match callFun divTrap { glb := [], hp := [], next := 0 } "f" [.u64 9, .u64 3] with
  | .error (.trap 7) => true | _ => false)
#guard (match callFun divTrap { glb := [], hp := [], next := 0 } "f" [.u64 9, .u64 0] with
  | .error .divZero => true | _ => false)

/-! ## Read-only globals (`Root.ro`, `Mem.ro`) and `const T *` (`ValTy.cptr`) -/

def roProg : Program where
  structs := [{ name := "Params", fields := [("tick", .scalar .u64)] }]
  globals := []
  ro := [{ name := "g_params", ty := .strct "Params" }]
  funs := [{ name := "get_tick", params := [("p", .cptr (.strct "Params"))],
             ret := some (.scalar .u64), locals := [],
             body := .ret (some (.rd (.fld (.deref "p") "tick"))) }]

example : Wf.check roProg = [] := rfl

#guard Print.program roProg ==
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n" ++
  "typedef struct Params {\n  uint64_t tick;\n} Params;\n\n" ++
  "// ro\nstatic struct Params g_params;\n\n" ++
  "uint64_t get_tick(const struct Params *p) {\n  return p->tick;\n}\n"

#guard (match callFun roProg
    { glb := [], hp := [], next := 0,
      ro := [("g_params", .strct [("tick", .u64 42)])] }
    "get_tick" [.ptr ⟨.ro "g_params", []⟩] with
  | .ok (_, some (.u64 42)) => true | _ => false)

#guard (match writeLoc
    ({ glb := [], loc := [], hp := [], next := 0,
       ro := [("g_params", .strct [("tick", .u64 42)])] } : Store)
    (.glb ⟨.ro "g_params", [.fld "tick"]⟩) (.u64 99) with
  | .error .roWrite => true | _ => false)

/-! ## Left shift (`BinOp.shl`, card `csubset-shl`) -/

def shlProg : Program :=
  { structs := [], globals := [],
    funs := [
      { name := "shl8", params := [("a", .scalar .u8), ("b", .scalar .u8)],
        ret := some (.scalar .u8), locals := [],
        body := .ret (some (.bin .shl (.rd (.var "a")) (.rd (.var "b")))) },
      { name := "shl32", params := [("a", .scalar .u32), ("b", .scalar .u32)],
        ret := some (.scalar .u32), locals := [],
        body := .ret (some (.bin .shl (.rd (.var "a")) (.rd (.var "b")))) },
      { name := "shl64", params := [("a", .scalar .u64), ("b", .scalar .u64)],
        ret := some (.scalar .u64), locals := [],
        body := .ret (some (.bin .shl (.rd (.var "a")) (.rd (.var "b")))) }
    ] }

example : Wf.check shlProg = [] := rfl

#guard Print.program shlProg ==
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n" ++
  "uint8_t shl8(uint8_t a, uint8_t b) {\n  return ((uint8_t)(a << b));\n}\n\n" ++
  "uint32_t shl32(uint32_t a, uint32_t b) {\n  return (a << b);\n}\n\n" ++
  "uint64_t shl64(uint64_t a, uint64_t b) {\n  return (a << b);\n}\n"

end PrintChecks
end Codegen
