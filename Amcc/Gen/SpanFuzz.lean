import Amcc.Codegen.Print
import Amcc.CSubset.SpanChecks

/-!
# The span differential test (card `csubset-bytespan`, §3 item 8)

`amcc --span-fuzz <seed> <n> <dir>` draws `n` random calls of `spanProg`, a
program over three byte arrays (a global, an array field of a global struct,
a heap array), run by the semantics (`callFun`): byte writes, and span reads
through every form, with offsets, lengths and indices drawn past the arrays'
ends as well as inside. A call the semantics answers is kept, with its
answer; one it rejects out of bounds (`Err.span`) is counted and dropped,
since it is undefined in C; any other error fails the run. It writes the
printed program (`span.c`), a C driver making the kept calls in order
(`driver.c`) and the semantics' answers (`expected.txt`).
`scripts/span-fuzz.sh` compiles the driver, with and without
`-DAMCC_SPAN_CHECK`, and diffs.
-/

namespace Amcc.Gen.SpanFuzz

open CSubset

private def u32 (x : Ident) : Ident × ValTy := (x, .scalar .u32)
private def u8p (x : Ident) : Ident × ValTy := (x, .scalar .u8)
private def rv (x : Ident) : Expr := .rd (.var x)

/-- The heap array's type. -/
def hTy : Ty := .arr (.scalar .u8) 16

/-- The three arrays a span is made of: `buf`, `row.name`, `*p` (`p = hb`). -/
def arrays : List (String × LVal) :=
  [("b", .glob "buf"), ("n", .fld (.glob "row") "name"), ("h", .deref "p")]

/-- A local `p` holding the heap array, for the functions that use it. -/
def pLocal : LocalDef := { name := "p", ty := .ptr hTy, init := .rd (.glob "hb") }

def fn (name : Ident) (params : List (Ident × ValTy)) (ret : Option ValTy)
    (locals : List LocalDef) (body : Stmt) : FunDef :=
  { name, params, ret, locals, body }

/-- The span of array `a` from `off`, `len`. -/
def spanOfA (a : LVal) : Expr := .spanOf a (rv "off") (rv "len")

/-- The functions over one array: write a byte, read a byte through a span,
a span's length, a byte of a sub-span, a sub-span's length, find a byte
(a `forW` guarded by `spanAt`), count a byte (a call taking a span). -/
def arrayFuns (tag : String) (a : LVal) : List FunDef :=
  let ls := if tag == "h" then [pLocal] else []
  [ fn s!"put_{tag}" [u32 "i", u8p "v"] none ls (.assign (.idx a (.var "i")) (rv "v")),
    fn s!"at_{tag}" [u32 "off", u32 "len", u32 "j"] (some (.scalar .u8)) ls
      (.ret (some (.spanAt (spanOfA a) (rv "j")))),
    fn s!"len_{tag}" [u32 "off", u32 "len"] (some (.scalar .u32)) ls
      (.ret (some (.spanLen (spanOfA a)))),
    fn s!"subat_{tag}" [u32 "off", u32 "len", u32 "a", u32 "b", u32 "j"] (some (.scalar .u8)) ls
      (.ret (some (.spanAt (.spanSub (spanOfA a) (rv "a") (rv "b")) (rv "j")))),
    fn s!"sublen_{tag}" [u32 "off", u32 "len", u32 "a", u32 "b"] (some (.scalar .u32)) ls
      (.ret (some (.spanLen (.spanSub (spanOfA a) (rv "a") (rv "b"))))),
    fn s!"find_{tag}" [u32 "off", u32 "len", u8p "c"] (some (.scalar .u32))
      (ls ++ [{ name := "s", ty := .span, init := spanOfA a },
              LocalDef.zeroed "i" .u32, LocalDef.zeroed "n" .u32])
      (Stmt.block [
        .assign (.var "n") (.spanLen (rv "s")),
        .forW "i" (.var "n") (.bin .ne (.spanAt (rv "s") (rv "i")) (rv "c")) .skip,
        .ret (some (rv "i"))]),
    fn s!"count_{tag}" [u32 "off", u32 "len", u8p "c"] (some (.scalar .u32))
      (ls ++ [{ name := "s", ty := .span, init := spanOfA a }, LocalDef.zeroed "r" .u32])
      (Stmt.block [
        .call (some "r") "count" [rv "s", rv "c"],
        .ret (some (rv "r"))]) ]

/-- `mk()`: allocate the heap array into `hb`. -/
def mkFun : FunDef :=
  fn "mk" [] none [{ name := "x", ty := .ptr hTy, init := .null hTy }]
    (Stmt.block [.alloc "x" hTy (some (.lit 16)), .assign (.glob "hb") (rv "x")])

def spanProg : Program where
  structs := [{ name := "R", fields := [("x", .scalar .u32), ("name", .arr (.scalar .u8) 8)] }]
  globals := [⟨"buf", .arr (.scalar .u8) 16⟩, ⟨"row", .strct "R"⟩, ⟨"hb", .ptr hTy⟩]
  funs := [CSubset.SpanChecks.countFun, mkFun] ++ arrays.flatMap (fun (t, a) => arrayFuns t a)

/-- checked by: `lake build` -/
example : Wf.check spanProg = [] := rfl

/-! ## Drawing calls -/

/-- A 64-bit LCG (Knuth's MMIX constants). -/
def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def draw (st : UInt64) (k : Nat) : UInt64 × Nat :=
  let st := next st
  (st, (st >>> 33).toNat % k)

def drawMany (st : UInt64) : List Nat → UInt64 × List Nat
  | [] => (st, [])
  | k :: ks =>
    let (st, a) := draw st k
    let (st, as) := drawMany st ks
    (st, a :: as)

/-- An offset and a length: mostly within an array of `cap` bytes, past its
end by up to two bytes otherwise. -/
def drawWindow (st : UInt64) (cap : Nat) : UInt64 × Nat × Nat :=
  let (st, off) := draw st (cap + 2)
  let (st, len) := draw st (cap + 3 - min off cap)
  (st, off, len)

/-- One call: its function and arguments. Offsets, lengths and indices run
past every array's end (16, 8, 16) now and then; bytes are few, so finds and
counts hit. -/
def drawCall (st : UInt64) : UInt64 × Ident × List Value :=
  let (st, ti) := draw st 3
  let tag := (arrays[ti]!).1
  let cap := if tag == "n" then 8 else 16
  let (st, k) := draw st 10
  let w (n : Nat) : Value := .u32 (UInt32.ofNat n)
  let byte (n : Nat) : Value := .u8 (UInt8.ofNat n)
  let (st, off, len) := drawWindow st cap
  match k with
  | 0 | 1 | 2 =>
    let (st, xs) := drawMany st [cap, 4]
    (st, s!"put_{tag}", [w xs[0]!, byte xs[1]!])
  | 3 =>
    let (st, j) := draw st (len + 2)
    (st, s!"at_{tag}", [w off, w len, w j])
  | 4 => (st, s!"len_{tag}", [w off, w len])
  | 5 =>
    let (st, a, b) := drawWindow st len
    let (st, j) := draw st (b + 2)
    (st, s!"subat_{tag}", [w off, w len, w a, w b, w j])
  | 6 =>
    let (st, a, b) := drawWindow st len
    (st, s!"sublen_{tag}", [w off, w len, w a, w b])
  | 7 =>
    let (st, c) := draw st 4
    (st, s!"find_{tag}", [w off, w len, byte c])
  | _ =>
    let (st, c) := draw st 4
    (st, s!"count_{tag}", [w off, w len, byte c])

def render : Value → String
  | .u8 a => toString a.toNat
  | .u32 a => toString a.toNat
  | .u64 a => toString a.toNat
  | .bool b => if b then "1" else "0"
  | _ => "?"

def cArg : Value → String
  | .u8 a => s!"{a.toNat}u"
  | .u32 a => s!"{a.toNat}u"
  | v => render v

/-- What a run found. -/
structure Result where
  calls : List (Ident × List Value × Option Value) := []
  oob : Nat := 0

/-- Draw and run `n` calls after `mk()`. -/
def run (seed n : Nat) : Except String Result := do
  let some glb := initGlobals spanProg | throw "no initial globals"
  let m0 : Mem := { glb := glb, hp := [], next := 0 }
  let (m, _) ← match callFun spanProg m0 "mk" [] with
    | .ok r => pure r
    | .error e => throw s!"mk: {repr e}"
  let rec go : Nat → UInt64 → Mem → Result → Except String Result
    | 0, _, _, r => pure r
    | k + 1, st, m, r =>
      let (st, f, args) := drawCall st
      match callFun spanProg m f args with
      | .ok (m', v) => go k st m' { r with calls := r.calls ++ [(f, args, v)] }
      | .error .span => go k st m { r with oob := r.oob + 1 }
      | .error e => throw s!"{f} {args.map render}: {repr e}"
  go n (UInt64.ofNat (seed * 2654435761 + 1)) m { calls := [("mk", [], none)] }

/-- The C driver: the calls in order, each answer printed. -/
def driver (r : Result) : String :=
  "#include \"span.c\"\n#include <stdio.h>\n\nint main(void) {\n"
    ++ String.join (r.calls.map fun (f, args, v) =>
      let call := s!"{f}({", ".intercalate (args.map cArg)})"
      match v with
      | some _ => s!"  printf(\"%u\\n\", (unsigned)({call}));\n"
      | none => s!"  {call}; printf(\"-\\n\");\n")
    ++ "  return 0;\n}\n"

def expected (r : Result) : String :=
  String.join (r.calls.map fun (_, _, v) =>
    match v with
    | some v => render v ++ "\n"
    | none => "-\n")

/-- `amcc --span-fuzz <seed> <n> <dir>`. -/
def main (seed n : Nat) (dir : String) : IO UInt32 := do
  match run seed n with
  | .error e => IO.eprintln s!"amcc: span fuzz: {e}"; return 1
  | .ok r =>
    let d := System.FilePath.mk dir
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "span.c") (Codegen.Print.program spanProg)
    IO.FS.writeFile (d / "driver.c") (driver r)
    IO.FS.writeFile (d / "expected.txt") (expected r)
    IO.eprintln s!"amcc: {r.calls.length - 1} calls kept, {r.oob} out of bounds (Err.span)"
    return 0

end Amcc.Gen.SpanFuzz
