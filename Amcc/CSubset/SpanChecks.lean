import Amcc.CSubset.Wf

/-!
# Byte spans, exercised (card `csubset-bytespan`)

A small program over a global byte array, `spanDemo`, checked well-formed
and run by the semantics, all by `rfl`; and negative controls for the span
typing rules, each violating one rule, with the exact error list.
-/

namespace CSubset
namespace SpanChecks

/-- `buf[i] = b;` -/
def putFun : FunDef :=
  { name := "put", params := [("i", .scalar .u32), ("b", .scalar .u8)], ret := none,
    locals := [], body := .assign (.idx (.glob "buf") (.var "i")) (.rd (.var "b")) }

/-- How many bytes of `s` are `c`: a bounded loop over `spanAt`. -/
def countFun : FunDef :=
  { name := "count", params := [("s", .span), ("c", .scalar .u8)], ret := some (.scalar .u32),
    locals := [LocalDef.zeroed "k" .u32, LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32],
    body := Stmt.block [
      .assign (.var "n") (.spanLen (.rd (.var "s"))),
      .forN "i" (.var "n")
        (.cond (.bin .eq (.spanAt (.rd (.var "s")) (.rd (.var "i"))) (.rd (.var "c")))
          (.assign (.var "k") (.bin .add (.rd (.var "k")) (.lit (.u32 1)))) .skip),
      .ret (some (.rd (.var "k")))] }

/-- `count` over `buf[off … off + len - 1]`: the span is a local, made by
its initialiser. -/
def countInFun : FunDef :=
  { name := "count_in",
    params := [("off", .scalar .u32), ("len", .scalar .u32), ("c", .scalar .u8)],
    ret := some (.scalar .u32),
    locals := [{ name := "s", ty := .span,
                 init := .spanOf (.glob "buf") (.rd (.var "off")) (.rd (.var "len")) },
               LocalDef.zeroed "r" .u32],
    body := Stmt.block [
      .call (some "r") "count" [.rd (.var "s"), .rd (.var "c")],
      .ret (some (.rd (.var "r")))] }

/-- Byte `j` of the sub-span `off, len` of the whole of `buf`. -/
def subAtFun : FunDef :=
  { name := "sub_at",
    params := [("off", .scalar .u32), ("len", .scalar .u32), ("j", .scalar .u32)],
    ret := some (.scalar .u8), locals := [],
    body := .ret (some (.spanAt
      (.spanSub (.spanOf (.glob "buf") (.lit (.u32 0)) (.lit (.u32 8)))
        (.rd (.var "off")) (.rd (.var "len")))
      (.rd (.var "j")))) }

/-- The length of a sub-span, through `spanLen`. -/
def subLenFun : FunDef :=
  { name := "sub_len", params := [("off", .scalar .u32), ("len", .scalar .u32)],
    ret := some (.scalar .u32), locals := [],
    body := .ret (some (.spanLen
      (.spanSub (.spanOf (.glob "buf") (.lit (.u32 0)) (.lit (.u32 8)))
        (.rd (.var "off")) (.rd (.var "len"))))) }

def spanDemo : Program where
  structs := []
  globals := [⟨"buf", .arr (.scalar .u8) 8⟩]
  funs := [putFun, countFun, countInFun, subAtFun, subLenFun]

/-! ## Well-formed -/

/-- checked by: `lake build` -/
example : Wf.check spanDemo = [] := rfl

/-! ## Run by the semantics -/

/-- Three bytes written, then counted through a span: a write to the array is
seen by a span made after it. checked by: `lake build` -/
example :
    Except.map (·.2) (runCalls spanDemo
      [("put", [.u32 1, .u8 7]), ("put", [.u32 3, .u8 7]), ("put", [.u32 6, .u8 7]),
       ("count_in", [.u32 0, .u32 8, .u8 7]), ("count_in", [.u32 2, .u32 4, .u8 7]),
       ("count_in", [.u32 8, .u32 0, .u8 7])])
      = .ok [none, none, none, some (.u32 3), some (.u32 1), some (.u32 0)] := rfl

/-- A span past the array's end is `Err.span`. checked by: `lake build` -/
example : Except.map (·.2) (runProgram spanDemo "count_in" [.u32 5, .u32 4, .u8 0])
    = .error .span := rfl

/-- `spanSub` within bounds, `spanAt` within the sub-span. checked by: `lake build` -/
example :
    Except.map (·.2) (runCalls spanDemo
      [("put", [.u32 5, .u8 9]), ("sub_at", [.u32 3, .u32 4, .u32 2]),
       ("sub_len", [.u32 3, .u32 4])])
      = .ok [none, some (.u8 9), some (.u32 4)] := rfl

/-- `spanAt` at the sub-span's length, and `spanSub` past the span's end, are
`Err.span`. checked by: `lake build` -/
example : Except.map (·.2) (runProgram spanDemo "sub_at" [.u32 3, .u32 4, .u32 4])
    = .error .span := rfl

/-- checked by: `lake build` -/
example : Except.map (·.2) (runProgram spanDemo "sub_len" [.u32 5, .u32 4])
    = .error .span := rfl

/-! ## Negative controls, one rule each -/

private def oneFun (fd : FunDef) (gs : List GlobalDef := [⟨"buf", .arr (.scalar .u8) 8⟩]) :
    Program :=
  { structs := [], globals := gs, funs := [fd] }

/-- `spanOf` of a local-rooted lvalue (obligation 7, reused). -/
def pSpanLocal : Program := oneFun
  { name := "f", params := [("x", .scalar .u8)], ret := some (.scalar .u32), locals := [],
    body := .ret (some (.spanLen (.spanOf (.var "x") (.lit (.u32 0)) (.lit (.u32 1))))) }

/-- checked by: `lake build` -/
example : Wf.check pSpanLocal =
    ["span of a local-rooted lvalue: obligation 7 forbids taking the address of a frame",
     "ill-typed return expression"] := rfl

/-- `spanOf` of an array that is not of `u8`. -/
def pSpanU32 : Program := oneFun (gs := [⟨"w", .arr (.scalar .u32) 8⟩])
  { name := "f", params := [], ret := some (.scalar .u32), locals := [],
    body := .ret (some (.spanLen (.spanOf (.glob "w") (.lit (.u32 0)) (.lit (.u32 1))))) }

/-- checked by: `lake build` -/
example : Wf.check pSpanU32 = ["ill-typed return expression"] := rfl

/-- A `u64` offset. -/
def pSpanOff : Program := oneFun
  { name := "f", params := [], ret := some (.scalar .u32), locals := [],
    body := .ret (some (.spanLen (.spanOf (.glob "buf") (.lit (.u64 0)) (.lit (.u32 1))))) }

/-- checked by: `lake build` -/
example : Wf.check pSpanOff = ["ill-typed return expression"] := rfl

/-- `spanAt` of something that is not a span. -/
def pSpanAtArr : Program := oneFun
  { name := "f", params := [], ret := some (.scalar .u8), locals := [],
    body := .ret (some (.spanAt (.rd (.glob "buf")) (.lit (.u32 0)))) }

/-- checked by: `lake build` -/
example : Wf.check pSpanAtArr = ["ill-typed return expression"] := rfl

/-- A span is not a storage type: a global of span type is refused. -/
def pSpanGlobal : Program := oneFun (gs := [⟨"g", .span⟩])
  { name := "f", params := [], ret := none, locals := [], body := .ret none }

/-- checked by: `lake build` -/
example : Wf.check pSpanGlobal = ["global g: bad array size"] := rfl

/-- Nor a struct field. -/
def pSpanField : Program :=
  { structs := [⟨"S", [("s", .span)]⟩], globals := [], funs := [] }

/-- checked by: `lake build` -/
example : Wf.check pSpanField = ["S.s: bad array size"] := rfl

/-- Spans are not compared: `==` on two spans is refused. -/
def pSpanEq : Program := oneFun
  { name := "f", params := [("a", .span), ("b", .span)], ret := some (.scalar .bool),
    locals := [], body := .ret (some (.bin .eq (.rd (.var "a")) (.rd (.var "b")))) }

/-- checked by: `lake build` -/
example : Wf.check pSpanEq = ["ill-typed return expression"] := rfl

end SpanChecks
end CSubset
