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
  program2 p.hosts (headerBody (Codegen.header p)) (implBody p.structs (Codegen.impl p)) == some p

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
    ("static inline " ++ Print.funDef {} csIsNegFun ++ "static inline " ++ Print.funDef {} csSltFun ++
     "static inline " ++ Print.funDef {} csSleFun ++ "static inline " ++ Print.funDef {} csMulOvfFun ++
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
#guard Print.expr {} (.spanLen (.rd (.var "s"))) == "(s).n"
#guard Print.expr {} (.spanAt (.rd (.var "s")) (.rd (.var "i"))) == "(s).p[i]"
#guard Print.expr {} (.spanOf (.fld (.deref "r") "name") (.lit (.u32 0)) (.rd (.var "n")))
  == "amcc_span_of(r->name, 0u, n)"
#guard Print.expr {} (.spanSub (.rd (.var "s")) (.lit (.u32 1)) (.lit (.u32 2)))
  == "amcc_span_sub(s, 1u, 2u)"

-- A program without spans prints no span header.
#guard ((Print.program (genC Schema.Examples.orders)).splitOn "amcc_span").length == 1

-- Without its header, or with a changed one, the span program does not read back.
#guard (program2 [] ((headerBody (Codegen.header CSubset.SpanChecks.spanDemo)).replace
    Print.spanHeaderText "") (implBody CSubset.SpanChecks.spanDemo.structs (Codegen.impl CSubset.SpanChecks.spanDemo))).isNone
#guard (program2 [] ((headerBody (Codegen.header CSubset.SpanChecks.spanDemo)).replace
    "{ a + off, len }" "{ a + off + 1, len }")
    (implBody CSubset.SpanChecks.spanDemo.structs (Codegen.impl CSubset.SpanChecks.spanDemo))).isNone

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

/-! ### `uint8_t` arithmetic (`Print.wrapU8`)

A row with a byte field and a byte global, and a function that uses every
`u8` arithmetic and bitwise operator, `~`, a comparison of a difference, a
constant on either side, an explicit cast of a `u8` sum (printed with two
casts), and a cast of a `u32` sum (one cast, read back as a cast). -/

def u8Prog : Program :=
  let r := Expr.rd (.fld (.deref "p") "b")
  let x := Expr.rd (.var "x")
  let g := Expr.rd (.glob "g")
  let k := Expr.lit (.u8 7)
  { structs := [{ name := "R", fields := [("b", .scalar .u8), ("w", .scalar .u32)] }],
    globals := [⟨"g", .scalar .u8⟩],
    funs := [{
      name := "f", params := [("p", .ptr (.strct "R")), ("x", .scalar .u8)],
      ret := some (.scalar .bool), locals := [LocalDef.zeroed "y" .u8],
      body := .seq (.assign (.var "y") (.bin .shr (.bin .add r x) (.lit (.u8 1))))
        (.seq (.assign (.glob "g") (.un .bnot (.bin .mul (.bin .sub k x) g)))
        (.seq (.assign (.var "y") (.bin .bxor (.bin .band (.bin .div x k) (.bin .mod g x))
                  (.bin .bor k (.cast .u8 (.bin .add x g)))))
        (.seq (.assign (.fld (.deref "p") "b")
                  (.cast .u8 (.bin .add (.rd (.fld (.deref "p") "w")) (.lit (.u32 1)))))
          (.ret (some (.bin .lt (.bin .sub x g) (.rd (.var "y")))))))) }] }

#guard roundTrips u8Prog

def printsLine (p : Program) (l : String) : Bool := ((Print.program p).splitOn l).length == 2

#guard printsLine u8Prog "y = ((uint8_t)(((uint8_t)(p->b + x)) >> 1u));"
#guard printsLine u8Prog "g = ((uint8_t)(~((uint8_t)(((uint8_t)(7u - x)) * g))));"
#guard printsLine u8Prog "((uint8_t)((uint8_t)(x + g)))"
#guard printsLine u8Prog "p->b = ((uint8_t)(p->w + 1u));"
#guard printsLine u8Prog "return (((uint8_t)(x - g)) < y);"

-- Without its cast a `uint8_t` operation is C's `int` one: refused, in any
-- position; a cast of the `u32` sum stays a cast.
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static bool f(uint8_t x, uint8_t y);\nstatic bool f(uint8_t x, uint8_t y) {\n  return ((x - y) < 3u);\n}\n").isNone
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(uint8_t x);\nstatic uint8_t f(uint8_t x) {\n  return (~x);\n}\n").isNone
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(uint8_t x);\nstatic uint8_t f(uint8_t x) {\n  return ((uint8_t)(~x));\n}\n")
  == some [{ name := "f", params := [("x", .scalar .u8)], ret := some (.scalar .u8), locals := [],
             body := .ret (some (.un .bnot (.rd (.var "x")))) }]
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(uint32_t x);\nstatic uint8_t f(uint32_t x) {\n  return ((uint8_t)(x + 1u));\n}\n")
  == some [{ name := "f", params := [("x", .scalar .u32)], ret := some (.scalar .u8), locals := [],
             body := .ret (some (.cast .u8 (.bin .add (.rd (.var "x")) (.lit (.u32 1))))) }]

/-! ### `const struct T *` (`ValTy.cptr`) and read-only globals (`Program.ro`) round-trip -/

def cptrProg : Program :=
  { structs := [{ name := "Params", fields := [("tick", .scalar .u64)] }],
    globals := [{ name := "g_mut", ty := .strct "Params" }],
    ro      := [{ name := "g_params", ty := .strct "Params" }],
    funs := [{
      name := "get_tick",
      params := [("p", .cptr (.strct "Params"))],
      ret := some (.scalar .u64),
      locals := [{ name := "q", ty := .cptr (.strct "Params"), init := .addr (.glob "g_params") }],
      body := .seq (.assign (.var "q") (.rd (.var "p")))
                (.ret (some (.rd (.fld (.deref "q") "tick")))) }] }

example : CSubset.Wf.check cptrProg = [] := rfl

#guard roundTrips cptrProg

-- Read-only globals print without `const` (`// ro\nextern ...` in header, `// ro\n...` in impl).
#guard ((Print.header "cptr" (Codegen.header cptrProg)).splitOn "// ro\nextern struct Params g_params;\n").length == 2
#guard ((Print.impl "cptr" cptrProg.structs (Codegen.impl cptrProg)).splitOn "// ro\nstruct Params g_params;\n").length == 2

/-! ### Left shift (`BinOp.shl`, card `csubset-shl`) round-trip -/

def shlRoundTripProg : Program :=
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

#guard roundTrips shlRoundTripProg
#guard (staticFuns { structs := [], globals := [], funs := [] }
    "static uint8_t f(uint8_t a, uint8_t b);\nstatic uint8_t f(uint8_t a, uint8_t b) {\n  return (a << b);\n}\n").isNone

end ParseChecks
end Codegen
