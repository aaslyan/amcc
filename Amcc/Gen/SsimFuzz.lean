import Amcc.Codegen.Print
import Amcc.Gen.SsimModel

/-!
# The ssim reader's and printer's differential test (card `ssim-read`)

`amcc --ssim-read-fuzz <seed> <n> <dir>` draws `n` cases over `testProg`: a
ctype `Sym` with every readable kind, its generated reader and printer, a
global row `g_row`, a line `g_line` and an output `g_out`. A case draws a
valid abstract row, prints it with the model (`printLine`), mutates the line
(attributes shuffled, dropped, repeated; numbers at each width's boundary;
unknown names, no `:`, overlong and unsafe strings, `""`, a wrong tag,
whitespace runs), writes it into `g_line` byte by byte, then reads it
(`q_read`), prints the row back (`q_print`), and sometimes sets a string
from raw bytes and prints (`q_setdesc`: the printer's refusal).

The semantics (`callFun`) runs every call; its answers and the row after
each read go to `expected.txt`, and the compiled C must print the same
(`driver.c`). Every answer of the semantics is also checked against the
model — the requirement oracle, `readLine`/`printLine` on the abstract row
decoded from memory — and a disagreement stops the run. The planted bug is a
second ctype `Bad`, the same but with the `u32` reader's width check
removed (`q_bad_read`); the run counts where its answers disagree with the
model, and the gate requires that it does.
-/

namespace Amcc.Gen.SsimFuzz

open CSubset
open Templates.Ssim (Kind Fld)
open Amcc.Gen.SsimModel

private def rv (x : Ident) : Expr := .rd (.var x)
private def u32p (x : Ident) : Ident × ValTy := (x, .scalar .u32)
private def bs (s : String) : List UInt8 := s.toUTF8.toList

def fs : List Fld :=
  [⟨bs "id", "id", .u64⟩, ⟨bs "sym", "sym", .str 16⟩, ⟨bs "desc", "desc", .str 40⟩,
   ⟨bs "lot", "lot", .u32⟩, ⟨bs "tick", "tick", .u64⟩, ⟨bs "prec", "prec", .u8⟩,
   ⟨bs "offset", "offset", .i64⟩, ⟨bs "active", "active", .bool⟩, ⟨bs "cls", "cls", .str 1⟩,
   -- card `ssim-arrays`: a `Varlen` tail
   ⟨bs "note", "note", .tail 24⟩, ⟨bs "code", "code", .fixed 4⟩]

def tag : List UInt8 := bs "Sym"

def scalarOf : Kind → ScalarTy
  | .u8 => .u8 | .u32 => .u32 | .bool => .bool | _ => .u64

/-- The row struct: each field, and a string's count byte after it. -/
def structOf (owner : Ident) : StructDef :=
  { name := owner, fields := fs.flatMap fun f => match f.kind with
      | .str n => [(f.c, .arr (.scalar .u8) (n + 1)), ("n_" ++ f.c, .scalar .u8)]
      | .tail n => [(f.c, .arr (.scalar .u8) n), ("n_" ++ f.c, .scalar .u32)]
      | .fixed n => [(f.c, .arr (.scalar .u8) n)]
      | k => [(f.c, .scalar (scalarOf k))] }

def strDefs (owner : Ident) : List FunDef :=
  fs.flatMap fun f => match f.kind with
    | .str n => Templates.Smallstr.defsFor (Templates.Smallstr.names owner f.c) owner f.c n
    | _ => []

/-- The planted bug: `Bad`'s `lot` reader stores without the width check. -/
def badLot : FunDef :=
  let f : Fld := ⟨bs "lot", "lot", .u32⟩
  { Templates.Ssim.fieldReadDef "Bad" f with
    body := Stmt.block (Templates.Ssim.numBody f "span_parse_u64_ok" "span_parse_u64" none .u32) }

def badDefs : List FunDef :=
  (Templates.Ssim.defsFor "Bad" tag fs).map fun d =>
    if d.name == "Bad_lot_ReadStrptrMaybe" then badLot else d

def lineCap : Nat := Amcc.Gen.SsimLib.lineLen

def wrappers : List FunDef :=
  [ { name := "put_line", params := [u32p "i", ("v", .scalar .u8)], ret := none, locals := [],
      body := .assign (.idx (.glob "g_line") (.var "i")) (rv "v") },
    { name := "q_read", params := [u32p "len"], ret := some (.scalar .bool),
      locals := [LocalDef.zeroed "r" .bool],
      body := Stmt.block [.call (some "r") "Sym_ReadStrptrMaybe"
        [.addr (.glob "g_row"), .spanOf (.glob "g_line") (.lit (.u32 0)) (rv "len")],
        .ret (some (rv "r"))] },
    { name := "q_bad_read", params := [u32p "len"], ret := some (.scalar .bool),
      locals := [LocalDef.zeroed "r" .bool],
      body := Stmt.block [.call (some "r") "Bad_ReadStrptrMaybe"
        [.addr (.glob "g_bad"), .spanOf (.glob "g_line") (.lit (.u32 0)) (rv "len")],
        .ret (some (rv "r"))] },
    { name := "q_print", params := [], ret := some (.scalar .u32),
      locals := [LocalDef.zeroed "r" .u32],
      body := Stmt.block [.call (some "r") "Sym_Print" [.addr (.glob "g_row"), .addr (.glob "g_out")],
        .ret (some (rv "r"))] },
    { name := "q_setdesc", params := [u32p "len"], ret := none, locals := [],
      body := .call none "Sym_desc_SetStrptr"
        [.addr (.glob "g_row"), .spanOf (.glob "g_line") (.lit (.u32 0)) (rv "len")] } ]

def testProg : Program := Amcc.Gen.SsimLib.withLib
  { structs := [structOf "Sym", structOf "Bad"]
    globals := [⟨"g_row", .strct "Sym"⟩, ⟨"g_bad", .strct "Bad"⟩,
                ⟨"g_line", .arr (.scalar .u8) lineCap⟩, ⟨"g_out", .arr (.scalar .u8) lineCap⟩]
    funs := strDefs "Sym" ++ strDefs "Bad" ++ Templates.Ssim.defsFor "Sym" tag fs ++ badDefs ++
      wrappers }

#guard Wf.check testProg == []

/-! ## Memory and the abstract row -/

def rd (m : Mem) (g f : Ident) : Option Value := readMem m ⟨.glob g, [.fld f]⟩

def bytesOf (v : Value) : List UInt8 := match v with
  | .arr vs => vs.filterMap fun | .u8 b => some b | _ => none
  | _ => []

/-- The abstract row a struct in memory holds. -/
def decode (m : Mem) (g : Ident) : Row :=
  fs.map fun f => match f.kind, rd m g f.c with
    | .str _, some a => match rd m g ("n_" ++ f.c) with
      | some (.u8 n) => .str ((bytesOf a).take n.toNat)
      | _ => .str []
    | .fixed _, some a => .str (bytesOf a)
    | .tail _, some a => match rd m g ("n_" ++ f.c) with
      | some (.u32 n) => .str ((bytesOf a).take n.toNat)
      | _ => .str []
    | .i64, some (.u64 w) => .int (Amcc.Gen.SpanLib.toInt64 w)
    | _, some (.u8 x) => .num x.toNat
    | _, some (.u32 x) => .num x.toNat
    | _, some (.u64 x) => .num x.toNat
    | _, some (.bool x) => .bool x
    | _, _ => .num 0

def showVal : Val → String
  | .num n => toString n
  | .int i => toString i
  | .bool b => if b then "1" else "0"
  | .str w => s!"{w.length}:" ++ ",".intercalate (w.map fun c => toString c.toNat)

def showRow (r : Row) : String := " ".intercalate (r.map showVal)

/-! ## Drawing -/

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def draw (st : UInt64) (k : Nat) : UInt64 × Nat :=
  let st := next st
  (st, if k == 0 then 0 else (st >>> 33).toNat % k)

def pick {α} [Inhabited α] (st : UInt64) (xs : List α) : UInt64 × α :=
  let (st, i) := draw st xs.length
  (st, xs[i]!)

/-- Quote-safe bytes (a few of each class). -/
def safeAlpha : List UInt8 := bs "aZz09_;&*^%$@.!:,+/-AbQ"

def drawStr (st : UInt64) (n : Nat) (alpha : List UInt8) : UInt64 × List UInt8 := Id.run do
  let (st0, len) := draw st (n + 1)
  let mut st := st0
  let mut out := []
  for _ in [0:len] do
    let (s', c) := pick st alpha
    st := s'
    out := out ++ [c]
  return (st, out)

def edgeNums : Kind → List Nat
  | .u8 => [0, 1, 9, 10, 254, 255]
  | .u32 => [0, 1, 4294967294, 4294967295, 1000000000]
  | _ => [0, 1, 18446744073709551615, 18446744073709551614, 10000000000000000000]

def drawVal (st : UInt64) (k : Kind) : UInt64 × Val :=
  let (st, z) := draw st 3
  match k with
  | .bool => let (st, b) := draw st 2; (st, .bool (b == 1))
  | .str n => let (st, w) := drawStr st n safeAlpha; (st, .str w)
  | .tail n => let (st, w) := drawStr st n safeAlpha; (st, .str w)
  | .fixed n =>
    let (st, w) := drawStr st n safeAlpha
    (st, .str (if z == 0 then w else w ++ List.replicate (n - w.length) 65))
  | .i64 =>
    let (st, e) := pick st ([-(2 ^ 63), 2 ^ 63 - 1, 0, -1, 1, -10] : List Int)
    let (st, x) := draw st 2000000
    (st, .int (if z == 0 then x - 1000000 else e))
  | k =>
    let w := match k with | .u8 => 2 ^ 8 | .u32 => 2 ^ 32 | _ => 2 ^ 64
    let (st, e) := pick st (edgeNums k)
    let (st, x) := draw st (2 ^ 31)
    let (st, y) := draw st (2 ^ 31)
    (st, .num (if z == 0 then (x * 2 ^ 33 + y) % w else e))

def drawRow (st : UInt64) : UInt64 × Row :=
  fs.foldl (fun (st, r) f => let (st, v) := drawVal st f.kind; (st, r ++ [v])) (st, [])

/-- Number texts at and past each width's boundary, and malformed ones. -/
def badNums : Kind → List String
  | .u8 => ["255", "256", "0255", "-1", "", "1a", "+1", "1000", "00000000000000000000255"]
  | .u32 => ["4294967295", "4294967296", "04294967295", "-0", "42949672950", "x"]
  | .u64 => ["18446744073709551615", "18446744073709551616", "0018446744073709551615",
             "99999999999999999999", "-5"]
  | .i64 => ["-9223372036854775808", "-9223372036854775809", "9223372036854775807",
             "9223372036854775808", "-0", "-", "--1", "+3", "-00012"]
  | .bool => ["Y", "N", "1", "0", "y", "true", "YY", ""]
  | .str _ | .tail _ | .fixed _ => ["\"\"", "''", "\"a\"", "'", "a(b", "a#", "x=y"]

def join (seps : List (List UInt8)) (ts : List (List UInt8)) : List UInt8 :=
  (ts.zipIdx.map fun (t, i) => seps.getD i [32, 32] ++ t).flatten

def wsAlpha : List UInt8 := [32, 32, 32, 9, 13, 10]

/-- One mutated line. -/
def drawLine (st : UInt64) (r : Row) : UInt64 × List UInt8 :=
  let line := (printLine tag fs r).getD tag
  let toks := (Amcc.Gen.SsimModel.tokF line.length line)
  let attrs := toks.drop 1
  let (st, kind) := draw st 12
  let (st, fi) := draw st fs.length
  let f := fs[fi]!
  let attrOf (v : List UInt8) := f.name ++ [58] ++ v
  let (st, attrs, tg) : UInt64 × List (List UInt8) × List UInt8 := match kind with
    | 0 | 1 => (st, attrs, tag)
    | 2 => -- shuffle: rotate and swap
      let (st, k) := draw st (attrs.length + 1)
      let rot := attrs.drop k ++ attrs.take k
      (st, rot.reverse, tag)
    | 3 => -- drop some
      let (st, mask) := draw st 512
      (st, attrs.zipIdx.filterMap (fun (a, i) => if mask / 2 ^ i % 2 == 0 then some a else none), tag)
    | 4 => -- a repeated field, another value (the last wins)
      let (st, v) := drawVal st f.kind
      (st, attrs ++ [attrOf (printVal v)], tag)
    | 5 | 6 => -- an edge or malformed value
      let (st, s) := pick st (badNums f.kind)
      let (st, k) := draw st (attrs.length + 1)
      (st, attrs.take k ++ [attrOf (bs s)] ++ attrs.drop k, tag)
    | 7 => -- unknown name, or no colon
      let (st, s) := pick st ["nope:1", "idx:2", "id", "ID:3", ":4", "sym"]
      let (st, k) := draw st (attrs.length + 1)
      (st, attrs.take k ++ [bs s] ++ attrs.drop k, tag)
    | 8 => -- a string at, past its capacity, or unsafe
      let (st, sf) := pick st [(bs "sym", 16), (bs "desc", 40), (bs "cls", 1), (bs "note", 24), (bs "code", 4)]
      let (st, d) := draw st 3
      let (st, w) := drawStr st (sf.2 + 1) safeAlpha
      let (st, u) := pick st ([34, 40, 35, 61, 128, 255, 39] : List UInt8)
      let w := match d with
        | 0 => List.replicate (sf.2 + d) 65
        | 1 => List.replicate (sf.2 + 1) 66
        | _ => w.take 3 ++ [u] ++ w.drop 3
      (st, attrs ++ [sf.1 ++ [58] ++ w], tag)
    | 9 => -- a wrong tag, or none
      let (st, t) := pick st [bs "Sy", bs "Symb", bs "sym", [], bs "Sym:", bs "Bad"]
      (st, attrs, t)
    | _ => (st, attrs, tag)
  -- separators: two spaces, or a random whitespace run
  let n := attrs.length + 1
  let (st, wild) := draw st 3
  let (st, seps) := (List.range n).foldl (fun (st, acc) _ =>
    if wild == 0 then
      let (st, w) := drawStr st 3 wsAlpha
      (st, acc ++ [if w == [] then [32] else w])
    else (st, acc ++ [[32, 32]])) (st, [])
  let (st, lead) := if wild == 0 then drawStr st 2 wsAlpha else (st, [])
  let (st, trail) := if wild == 0 then drawStr st 2 wsAlpha else (st, [])
  (st, (lead ++ tg ++ join (seps.drop 1) attrs ++ trail).take (lineCap - 1))

/-! ## Running -/

structure Out where
  calls : Array (Ident × List Value × String) := #[]
  /-- The lines written, in order. -/
  lines : Array (List UInt8) := #[]
  oracle : Nat := 0
  planted : Nat := 0

def w32 (n : Nat) : Value := .u32 (UInt32.ofNat n)

def showRes : Option Value → String
  | some (.bool b) => if b then "1" else "0"
  | some (.u32 x) => toString x.toNat
  | _ => "-"

/-- One call; the answer line printed for it. -/
def call1 (m : Mem) (f : Ident) (args : List Value) : Except String (Mem × Option Value) :=
  match callFun testProg m f args with
  | .ok r => .ok r
  | .error e => .error s!"{f}: {repr e}"

def outBytes (m : Mem) (n : Nat) : List UInt8 :=
  match readMem m ⟨.glob "g_out", []⟩ with
  | some v => (bytesOf v).take n
  | none => []

def run (seed n : Nat) : Except String Out := do
  let some glb := initGlobals testProg | throw "no initial globals"
  let mut m : Mem := { glb := glb, hp := [], next := 0 }
  let mut st : UInt64 := UInt64.ofNat (seed * 2654435761 + 11)
  let mut o : Out := {}
  for _ in [0:n] do
    let (s1, r) := drawRow st
    let (s2, line) := drawLine s1 r
    let (s3, junk) := draw s2 256
    st := s3
    let len := line.length
    for (c, i) in (line ++ [UInt8.ofNat junk]).zipIdx do
      let (m', _) ← call1 m "put_line" [w32 i, .u8 c]
      m := m'
    o := { o with calls := o.calls.push ("put_line", [w32 len, .u8 (UInt8.ofNat junk)], "-"),
                  lines := o.lines.push line }
    -- read
    let before := decode m "g_row"
    let (m', v) ← call1 m "q_read" [w32 len]
    m := m'
    let want := readLine tag fs line before
    if v != some (.bool want.1) || decode m "g_row" != want.2 then
      throw s!"requirement: read {String.fromUTF8! ⟨line.toArray⟩}: {showRes v} {showRow (decode m "g_row")} against {want.1} {showRow want.2}"
    o := { o with oracle := o.oracle + 1,
                  calls := o.calls.push ("q_read", [w32 len], showRes v ++ " " ++ showRow (decode m "g_row")) }
    -- the planted reader
    let beforeB := decode m "g_bad"
    let (m', vb) ← call1 m "q_bad_read" [w32 len]
    m := m'
    let wantB := readLine tag fs line beforeB
    if vb != some (.bool wantB.1) || decode m "g_bad" != wantB.2 then
      o := { o with planted := o.planted + 1 }
    o := { o with calls := o.calls.push ("q_bad_read", [w32 len], showRes vb ++ " " ++ showRow (decode m "g_bad")) }
    -- sometimes a raw string, then print
    let (s4, z) := draw st 4
    let (s5, k) := draw s4 (min len 41)
    st := s5
    if z == 0 then
      let (m', _) ← call1 m "q_setdesc" [w32 k]
      m := m'
      o := { o with calls := o.calls.push ("q_setdesc", [w32 k], "-") }
    let (m', pv) ← call1 m "q_print" []
    m := m'
    let pl := match pv with | some (.u32 x) => x.toNat | _ => 0
    let got := outBytes m pl
    let wantP := printLine tag fs (decode m "g_row")
    let ok := match wantP with
      | none => pl == 0
      | some l => pl == l.length && got == l
    if !ok then throw s!"requirement: print {showRow (decode m "g_row")}: {pl}"
    o := { o with oracle := o.oracle + 1,
                  calls := o.calls.push ("q_print", [], toString pl ++ " " ++
                    ",".intercalate (got.map fun c => toString c.toNat)) }
  return o

/-! ## The C driver -/

def callIds : List Ident := ["put_line", "q_read", "q_bad_read", "q_setdesc", "q_print"]

def argNat : Value → Nat
  | .u8 a => a.toNat
  | .u32 a => a.toNat
  | _ => 0

/-- `printf` of a struct's fields, as `showRow` prints them. -/
def dumpRow (g : Ident) : String :=
  let parts := fs.map fun f => match f.kind with
    | .str _ | .tail _ => s!"dump_str({g}.n_{f.c}, {g}.{f.c});"
    | .fixed n => s!"dump_str({n}, {g}.{f.c});"
    | .i64 => s!"printf(\"%lld\", (long long){g}.{f.c});"
    | .bool => s!"printf(\"%d\", {g}.{f.c} ? 1 : 0);"
    | _ => s!"printf(\"%llu\", (unsigned long long){g}.{f.c});"
  " printf(\" \"); ".intercalate parts

def driver (o : Out) : String :=
  let rows := o.calls.toList.map fun (f, args, _) =>
    let as := (args.map argNat ++ [0, 0]).take 2
    s!"  \{{callIds.idxOf f}, {", ".intercalate (as.map toString)}},\n"
  "#include \"prog.c\"\n#include <stdio.h>\n
struct call { uint32_t f, x, y; };
static const struct call calls[] = {
" ++ String.join rows ++ "};
static const uint8_t lb[] = {0" ++ String.join (o.lines.toList.map fun l =>
    String.join (l.map fun c => s!",{c.toNat}")) ++ "};
static size_t lp = 1;
static void dump_str(uint32_t n, const uint8_t *p) {
  printf(\"%u:\", (unsigned)n);
  for (unsigned i = 0; i < n; i++) printf(i ? \",%u\" : \"%u\", (unsigned)p[i]);
}
int main(void) {
  for (size_t k = 0; k < sizeof calls / sizeof calls[0]; k++) {
    const struct call *c = &calls[k];
    switch (c->f) {
    case 0: for (uint32_t i = 0; i < c->x; i++) put_line(i, lb[lp + i]);
            lp += c->x; put_line(c->x, (uint8_t)c->y); printf(\"-\\n\"); break;
    case 1: printf(\"%d \", q_read(c->x) ? 1 : 0); " ++ dumpRow "g_row" ++ " printf(\"\\n\"); break;
    case 2: printf(\"%d \", q_bad_read(c->x) ? 1 : 0); " ++ dumpRow "g_bad" ++ " printf(\"\\n\"); break;
    case 3: q_setdesc(c->x); printf(\"-\\n\"); break;
    default: { uint32_t n = q_print(); printf(\"%u \", n);
      for (uint32_t i = 0; i < n; i++) printf(i ? \",%u\" : \"%u\", (unsigned)g_out[i]);
      printf(\"\\n\"); } break;
    }
  }
  return 0;
}
"

def expected (o : Out) : String :=
  String.join (o.calls.toList.map fun (_, _, s) => s ++ "\n")

/-- `amcc --ssim-read-fuzz <seed> <n> <dir>`. -/
def main (seed n : Nat) (dir : String) : IO UInt32 := do
  match run seed n with
  | .error e => IO.eprintln s!"amcc: ssim-read fuzz: {e}"; return 1
  | .ok o =>
    let d := System.FilePath.mk dir
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "prog.c") (Codegen.Print.program testProg)
    IO.FS.writeFile (d / "driver.c") (driver o)
    IO.FS.writeFile (d / "expected.txt") (expected o)
    IO.println s!"amcc: {n} cases, {o.calls.size} calls, {o.oracle} answers agree with the model; planted u32 reader: {o.planted} disagreements"
    return 0

end Amcc.Gen.SsimFuzz
