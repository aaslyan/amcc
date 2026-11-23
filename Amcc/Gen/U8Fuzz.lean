import Amcc.Codegen.Parse
import Amcc.CSubset.Eval

/-!
# The `uint8_t` differential test (`Print.wrapU8`, `Codegen.IntC`)

`lake env lean --run Amcc/Gen/U8Fuzz.lean <seed> <funs> <calls> <dir>` draws
`funs` random functions of three `uint8_t` parameters, each returning a `u8`
expression, a comparison of two, or a `u8` expression widened to `u32`. The
expressions use every `u8` arithmetic and bitwise operator and `~`, nested,
over the parameters and constants; a divisor is `(e | 1u)` and a shift count
`(e & 7u)`, so every call is defined. Each function is called `calls` times on
random bytes by the semantics (`callFun`). It writes:

* `prog.c`, the functions as the printer prints them (`castU8 := true`), and
  `planted.c`, as the printer printed them before the cast (`castU8 := false`);
* `driver.c`, which includes `PROG` and prints every call's answer, and
  checks the target assumptions of `IntC` (`_Static_assert`);
* `expected.txt`, the semantics' answers.

It also checks, in Lean, that the program reads back from its printed halves
(`parse (print P) = P`) and that no planted function does (`Parse` refuses a
`uint8_t` operation without its cast, or reads its constants as `uint32_t`). `scripts/u8-fuzz.sh` compiles both and
diffs: the printer must agree on every call, the planted printer must not.
-/

namespace Amcc.Gen.U8Fuzz

open CSubset Codegen

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def draw (st : UInt64) (k : Nat) : UInt64 × Nat :=
  let st := next st
  (st, (st >>> 33).toNat % k)

def lit8 (n : Nat) : Expr := .lit (.u8 (UInt8.ofNat n))

/-- A leaf: a parameter (mostly) or a constant, biased to the edges. -/
def leaf (st : UInt64) : UInt64 × Expr :=
  let (st, k) := draw st 6
  match k with
  | 0 => (st, .rd (.var "a"))
  | 1 => (st, .rd (.var "b"))
  | 2 => (st, .rd (.var "c"))
  | 3 => (st, .rd (.var "a"))
  | 4 => let (st, v) := draw st 4; (st, lit8 [0, 1, 128, 255][v]!)
  | _ => let (st, v) := draw st 256; (st, lit8 v)

def arith : List BinOp := [.add, .sub, .mul, .div, .mod, .band, .bor, .bxor, .shr, .shl]

/-- A `u8` expression of depth at most `d`. -/
def gen : Nat → UInt64 → UInt64 × Expr
  | 0, st => leaf st
  | d + 1, st =>
    let (st, k) := draw st 12
    if k < 2 then leaf st
    else if k == 2 then let (st, e) := gen d st; (st, .un .bnot e)
    else
      let (st, i) := draw st arith.length
      let o := arith[i]!
      let (st, a) := gen d st
      let (st, b) := gen d st
      let b := match o with
        | .div | .mod => .bin .bor b (lit8 1)
        | .shr | .shl => .bin .band b (lit8 7)
        | _ => b
      (st, .bin o a b)

def u8p (x : Ident) : Ident × ValTy := (x, .scalar .u8)

/-- A constant alone takes no type from its context in a comparison or a
cast (`Parse` reads `Nu` there as `uint32_t`, a limitation of the parse-back
check that predates the cast), so such an operand is a parameter instead. -/
def nonLit : Expr → Expr
  | .lit _ => .rd (.var "a")
  | e => e

/-- Function `i`: a `u8` result, a comparison, or a widening to `u32`. -/
def genFun (i : Nat) (st : UInt64) : UInt64 × FunDef :=
  let (st, k) := draw st 3
  let (st, ret, e) : UInt64 × ValTy × Expr := match k with
    | 0 => let (st, e) := gen 4 st; (st, .scalar .u8, e)
    | 1 =>
      let (st, j) := draw st 4
      let (st, a) := gen 3 st
      let (st, b) := gen 3 st
      (st, .scalar .bool, .bin ([.lt, .le, .eq, .ne][j]!) (nonLit a) b)
    | _ => let (st, e) := gen 4 st; (st, .scalar .u32, .cast .u32 (nonLit e))
  (st, { name := s!"f{i}", params := [u8p "a", u8p "b", u8p "c"], ret := some ret,
         locals := [], body := .ret (some e) })

def genFuns : Nat → Nat → UInt64 → UInt64 × List FunDef
  | 0, _, st => (st, [])
  | k + 1, i, st =>
    let (st, f) := genFun i st
    let (st, fs) := genFuns k (i + 1) st
    (st, f :: fs)

def render : Value → String
  | .u8 a => toString a.toNat
  | .u32 a => toString a.toNat
  | .bool b => if b then "1" else "0"
  | _ => "?"

/-- `calls` calls of every function, on random bytes (edges now and then). -/
def run (p : Program) (calls : Nat) (st : UInt64) :
    Except String (List (Ident × List Nat × String)) := do
  let some glb := initGlobals p | throw "no initial globals"
  let m : Mem := { glb := glb, hp := [], next := 0 }
  let byte (st : UInt64) : UInt64 × Nat :=
    let (st, k) := draw st 8
    if k == 0 then let (st, v) := draw st 4; (st, [0, 1, 128, 255][v]!) else draw st 256
  let rec go : Nat → UInt64 → List FunDef → List (Ident × List Nat × String) →
      Except String (List (Ident × List Nat × String))
    | _, _, [], acc => pure acc.reverse
    | 0, st, _ :: fs, acc => go calls st fs acc
    | k + 1, st, f :: fs, acc =>
      let (st, x) := byte st
      let (st, y) := byte st
      let (st, z) := byte st
      let args := [x, y, z]
      match callFun p m f.name (args.map fun n => .u8 (UInt8.ofNat n)) with
      | .ok (_, some v) => go k st (f :: fs) ((f.name, args, render v) :: acc)
      | .ok (_, none) => throw s!"{f.name}: no value"
      | .error e => throw s!"{f.name} {args}: {repr e}"
  go calls st p.funs []

def unit (env : Print.Env) (p : Program) : String :=
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n"
    ++ String.intercalate "\n" (p.funs.map (Print.funDef env))

def driver (calls : List (Ident × List Nat × String)) : String :=
  "#include <limits.h>\n#include <stdio.h>\n#include PROG\n\n"
    ++ "_Static_assert(CHAR_BIT == 8 && sizeof(int) == 4 && INT_MAX == 2147483647, \"32-bit int\");\n"
    ++ "_Static_assert(sizeof(unsigned int) == 4 && UINT_MAX == 4294967295u, \"uint32_t is unsigned int\");\n"
    ++ "_Static_assert((-1 & 3) == 3, \"two's complement\");\n\n"
    ++ "int main(void) {\n"
    ++ String.join (calls.map fun (f, args, _) =>
      s!"  printf(\"%u\\n\", (unsigned)({f}({", ".intercalate (args.map fun n => s!"{n}u")})));\n")
    ++ "  return 0;\n}\n"

def main (args : List String) : IO UInt32 := do
  let [seed, nf, nc, dir] := args | IO.eprintln "usage: <seed> <funs> <calls> <dir>"; return 2
  let (some seed, some nf, some nc) := (seed.toNat?, nf.toNat?, nc.toNat?)
    | IO.eprintln "bad numbers"; return 2
  let st0 := UInt64.ofNat (seed * 2654435761 + 7)
  let (st, funs) := genFuns nf 0 st0
  let p : Program := { structs := [], globals := [], funs }
  match run p nc st with
  | .error e => IO.eprintln s!"u8-fuzz: {e}"; return 1
  | .ok calls =>
    let ok := Parse.program2 [] (Parse.headerBody (Codegen.header p))
      (Parse.implBody [] (Codegen.impl p)) == some p
    if !ok then IO.eprintln "u8-fuzz: the printed program does not read back"; return 1
    let planted : Print.Env := { castU8 := false }
    let refused := p.funs.all fun fd =>
      let t := s!"static {Print.funSig fd};\n" ++ "static " ++ Print.funDef planted fd
      if Print.funDef planted fd == Print.funDef {} fd then true
      else Parse.staticFuns { structs := [], globals := [], funs := [] } t != some [fd]
    if !refused then IO.eprintln "u8-fuzz: a planted function read back as itself"; return 1
    let d := System.FilePath.mk dir
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "prog.c") (unit {} p)
    IO.FS.writeFile (d / "planted.c") (unit planted p)
    IO.FS.writeFile (d / "driver.c") (driver calls)
    IO.FS.writeFile (d / "expected.txt") (String.join (calls.map fun (_, _, v) => v ++ "\n"))
    IO.println s!"u8-fuzz: seed {seed}: {nf} functions, {calls.length} calls; reads back; no planted function does"
    return 0

end Amcc.Gen.U8Fuzz

def main (args : List String) : IO UInt32 := Amcc.Gen.U8Fuzz.main args
