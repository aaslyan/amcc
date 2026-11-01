import Amcc.Codegen.Parse
import Amcc.Codegen.PrintChecks
import Amcc.CSubset.SpanChecks

/-!
# Reading the printed C back, exercised (local addition)

Compiled `#guard`s (the printer builds strings, which the kernel evaluates
far too slowly for `decide` at any useful size): the example programs read
back from their printed halves, and the texts the parser must refuse or read
differently.
-/

namespace Codegen
namespace ParseChecks

open CSubset Parse Templates.ArrayTable

/-- `parse (print P) = P` for a program, by its two printed halves. -/
def roundTrips (p : Program) : Bool :=
  program2 p.hosts (headerBody (Codegen.header p)) (implBody (Codegen.impl p)) == some p

-- The golden programs of `PrintChecks`: a table, the degenerate table, and the
-- trap / `/` / `%` example (which brings the trap prototype into the header).
#guard roundTrips (genC Schema.Examples.orders)
#guard roundTrips (genC Schema.Examples.keysOnly)
#guard roundTrips PrintChecks.divTrap

/-- A left-nested sequence prints as the right-nested one and reads back as
that: the check is exact, so such a program does not pass it. -/
def leftNested : Program :=
  { PrintChecks.divTrap with
    funs := PrintChecks.divTrap.funs.map fun fd =>
      { fd with body := match fd.body with
        | .seq a (.seq b c) => .seq (.seq a b) c
        | s => s } }

#guard Print.program leftNested == Print.program PrintChecks.divTrap
#guard !roundTrips leftNested

-- What C reads differently, or the dialect does not have, is refused.
#guard (lex "x = 010u;").isNone            -- octal
#guard (lex "x = 0x10u;") == some [.id ['x'], .p .assign, .num 16 .u, .p .semi]
#guard (lex "x = 0x8000000000000000ull;") == some [.id ['x'], .p .assign, .num 0x8000000000000000 .ull, .p .semi]
#guard (lex "x = 0xu;").isNone             -- bare 0x
#guard (lex "#define x y\n").isNone        -- the preprocessor
#guard (lex "x = (a > b);").isNone         -- not in the dialect
#guard (lex "x = (a >= b);").isNone
#guard (lex "a /* c */ = // d\n b;") == lex "a = b;"
#guard (lex "p->f") == some [.id ['p'], .p .arrow, .id ['f']]

-- A constant's width comes from its context; `NULL`'s type likewise.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static bool f(uint8_t *p, uint32_t x);\nstatic bool f(uint8_t *p, uint32_t x) {\n  return (((*p) == 7u) && ((x == 7u) && (p != NULL)));\n}\n")
  == some [{ name := "f", params := [("p", .ptr (.scalar .u8)), ("x", .scalar .u32)],
             ret := some (.scalar .bool), locals := [],
             body := .ret (some (.bin .land (.bin .eq (.rd (.deref "p")) (.lit (.u8 7)))
               (.bin .land (.bin .eq (.rd (.var "x")) (.lit (.u32 7)))
                 (.bin .ne (.rd (.var "p")) (.null (.scalar .u8)))))) }]

-- A name that is not declared does not read back; a local shadows a global.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static void f(void);\nstatic void f(void) {\n  y = 1u;\n}\n").isNone
#guard (staticFuns { structs := [], globals := [⟨"g", .scalar .u32⟩], funs := [] }
    "static void f(uint32_t g);\nstatic void f(uint32_t g) {\n  g = 1u;\n}\n")
  == some [{ name := "f", params := [("g", .scalar .u32)], ret := none, locals := [],
             body := .assign (.var "g") (.lit (.u32 1)) }]

-- Conditional expressions (`c ? a : b`) round-trip and propagate flexible width/NULL types.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(bool c, uint8_t x);\nstatic uint8_t f(bool c, uint8_t x) {\n  return (c ? x : 0u);\n}\n")
  == some [{ name := "f", params := [("c", .scalar .bool), ("x", .scalar .u8)],
             ret := some (.scalar .u8), locals := [],
             body := .ret (some (.cond (.rd (.var "c")) (.rd (.var "x")) (.lit (.u8 0)))) }]

-- Signed-word helpers (`cs_*`) round-trip only when the exact required `static inline` helper definitions are present.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    ("static inline " ++ Print.funDef csIsNegFun ++ "static inline " ++ Print.funDef csSltFun ++
     "static inline " ++ Print.funDef csSleFun ++ "static inline " ++ Print.funDef csMulOvfFun ++
     "\nstatic bool f(uint64_t a, uint64_t b);\nstatic bool f(uint64_t a, uint64_t b) {\n  bool r = false;\n  r = cs_sle(a, b);\n  return (r || (cs_is_neg(a) || (cs_slt(a, b) || cs_mul_ovf(a, b))));\n}\n"))
  == some [{ name := "f", params := [("a", .scalar .u64), ("b", .scalar .u64)],
             ret := some (.scalar .bool), locals := [LocalDef.zeroed "r" .bool],
             body := .seq (.assign (.var "r") (.bin .sle (.rd (.var "a")) (.rd (.var "b"))))
               (.ret (some (.bin .lor (.rd (.var "r"))
                 (.bin .lor (.un .isNeg (.rd (.var "a")))
                   (.bin .lor (.bin .slt (.rd (.var "a")) (.rd (.var "b")))
                     (.bin .mulOvf (.rd (.var "a")) (.rd (.var "b")))))))) }]

-- Tampered or missing `cs_*` helper definition is rejected.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static bool f(uint64_t a, uint64_t b);\nstatic bool f(uint64_t a, uint64_t b) {\n  return cs_slt(a, b);\n}\n").isNone

/-! ## Spans (card `csubset-bytespan`) -/

-- The span program reads back, header included.
#guard roundTrips CSubset.SpanChecks.spanDemo

-- Its printed forms, as the card fixes them.
#guard Print.expr (.spanLen (.rd (.var "s"))) == "(s).n"
#guard Print.expr (.spanAt (.rd (.var "s")) (.rd (.var "i"))) == "(s).p[i]"
#guard Print.expr (.spanOf (.fld (.deref "r") "name") (.lit (.u32 0)) (.rd (.var "n")))
  == "amcc_span_of(r->name, 0u, n)"
#guard Print.expr (.spanSub (.rd (.var "s")) (.lit (.u32 1)) (.lit (.u32 2)))
  == "amcc_span_sub(s, 1u, 2u)"

-- A program without spans prints no span header.
#guard ((Print.program (genC Schema.Examples.orders)).splitOn "amcc_span").length == 1

-- Without its header, or with a changed one, the span program does not read back.
#guard (program2 [] ((headerBody (Codegen.header CSubset.SpanChecks.spanDemo)).replace
    Print.spanHeaderText "") (implBody (Codegen.impl CSubset.SpanChecks.spanDemo))).isNone
#guard (program2 [] ((headerBody (Codegen.header CSubset.SpanChecks.spanDemo)).replace
    "{ a + off, len }" "{ a + off + 1, len }")
    (implBody (Codegen.impl CSubset.SpanChecks.spanDemo))).isNone

-- `(g).n` on a struct is C's field access, not a span length: refused.
def structG : Program :=
  { structs := [{ name := "S", fields := [("n", .scalar .u32)] }],
    globals := [⟨"g", .strct "S"⟩], funs := [] }

#guard (staticFuns structG
    "static uint32_t f(void);\nstatic uint32_t f(void) {\n  return (g).n;\n}\n").isNone

#guard (staticFuns structG
    "static uint32_t f(void);\nstatic uint32_t f(void) {\n  return g.n;\n}\n").isSome

-- A span operand that is a conditional reads back.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(bool c, amcc_span a, amcc_span b);\n\
     static uint8_t f(bool c, amcc_span a, amcc_span b) {\n  return ((c ? a : b)).p[0u];\n}\n")
  == some [{ name := "f", params := [("c", .scalar .bool), ("a", .span), ("b", .span)],
             ret := some (.scalar .u8), locals := [],
             body := .ret (some (.spanAt (.cond (.rd (.var "c")) (.rd (.var "a")) (.rd (.var "b")))
               (.lit (.u32 0)))) }]

end ParseChecks
end Codegen
