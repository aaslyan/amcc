import Amcc.Codegen.Print
import Amcc.Gen.SpanLib

/-!
# The span library's differential test (card `span-lib`)

`amcc --span-lib-fuzz <seed> <n> <dir>` draws `n` cases over `libProg`, a
program with two byte arrays `a` and `b` and one wrapper per library
function, taking the span as an offset and a length into `a` (and `b` for
`span_eq`). A case writes a string into `a` (and a copy, maybe changed, into
`b`) byte by byte, then calls every wrapper on it. The strings aim at the
parsers' edges: decimal values just below, at and above 2^64 and 2^63, with
and without a `-` and leading zeros, the empty span, `-` alone, a non-digit
at each position, random bytes.

The semantics (`callFun`) runs every call; its answers go to
`expected.txt`. The C driver (`driver.c`) makes the same calls on the printed
program, prints its answers, and checks each parse against a reference
written in C from the requirement with `__uint128_t` arithmetic (not from the
loop). With `-DPLANTED` the reference checks a planted parser instead, the
same loop without the overflow test (`badDefs`); the gate requires that the
reference catches it. `scripts/span-lib-fuzz.sh` compiles and diffs.
-/

namespace Amcc.Gen.SpanLibFuzz

open CSubset
open Amcc.Gen.SpanLib (withLib digitsLoop)

private def rv (x : Ident) : Expr := .rd (.var x)
private def u32 (x : Ident) : Ident × ValTy := (x, .scalar .u32)

/-- The arrays' size. -/
def cap : Nat := 48

/-- A span local `x` over `arr` from `off`, `len`. -/
def spanL (x : Ident) (arr off len : Ident) : LocalDef :=
  { name := x, ty := .span, init := .spanOf (.glob arr) (rv off) (rv len) }

/-- `put_<arr>(i, v)`: `arr[i] = v`. -/
def putFun (arr : Ident) : FunDef :=
  { name := s!"put_{arr}", params := [u32 "i", ("v", .scalar .u8)], ret := none, locals := [],
    body := .assign (.idx (.glob arr) (.var "i")) (rv "v") }

/-- `q(off, len)`: `callee` on the span of `a` from `off`, `len`. -/
def qFun (name callee : Ident) (ret : ScalarTy) : FunDef :=
  { name, params := [u32 "off", u32 "len"], ret := some (.scalar ret),
    locals := [spanL "s" "a" "off" "len", LocalDef.zeroed "r" ret],
    body := Stmt.block [.call (some "r") callee [rv "s"], .ret (some (rv "r"))] }

/-- `q_find(off, len, c)`. -/
def qFind : FunDef :=
  { name := "q_find", params := [u32 "off", u32 "len", ("c", .scalar .u8)],
    ret := some (.scalar .u32), locals := [spanL "s" "a" "off" "len", LocalDef.zeroed "r" .u32],
    body := Stmt.block [.call (some "r") "span_find_byte" [rv "s", rv "c"],
      .ret (some (rv "r"))] }

/-- `q_eq(off, len, off2, len2)`: `a` against `b`. -/
def qEq : FunDef :=
  { name := "q_eq", params := [u32 "off", u32 "len", u32 "off2", u32 "len2"],
    ret := some (.scalar .bool),
    locals := [spanL "s" "a" "off" "len", spanL "s2" "b" "off2" "len2",
      LocalDef.zeroed "r" .bool],
    body := Stmt.block [.call (some "r") "span_eq" [rv "s", rv "s2"], .ret (some (rv "r"))] }

/-! ## The planted bug: the digit loop without its overflow test -/

/-- `digitsLoop` with `acc = acc * 10 + d` unconditional. -/
def badLoop : List Stmt :=
  let fail := Stmt.block [.assign (.var "ok") (.lit (.bool false)),
    .assign (.var "acc") (.lit (.u64 0))]
  [ .assign (.var "n") (.spanLen (rv "t")),
    .assign (.var "ok") (.bin .lt (.lit (.u32 0)) (rv "n")),
    .forN "i" (.var "n") (Stmt.block [.cond (rv "ok") (Stmt.block [
      .assign (.var "c") (.spanAt (rv "t") (rv "i")),
      .cond (.bin .lt (rv "c") (.lit (.u8 48))) fail
        (.cond (.bin .lt (.lit (.u8 57)) (rv "c")) fail
          (Stmt.block [
            .assign (.var "d") (.bin .sub (.cast .u64 (rv "c")) (.lit (.u64 48))),
            .assign (.var "acc") (.bin .add (.bin .mul (rv "acc") (.lit (.u64 10))) (rv "d"))]))])
      .skip])]

def badLocals : List LocalDef :=
  [{ name := "t", ty := .span, init := rv "s" }, LocalDef.zeroed "n" .u32,
   LocalDef.zeroed "i" .u32, LocalDef.zeroed "c" .u8, LocalDef.zeroed "d" .u64,
   LocalDef.zeroed "acc" .u64, LocalDef.zeroed "ok" .bool]

def badDefs : List FunDef :=
  [{ name := "bad_parse_u64_ok", params := [("s", .span)], ret := some (.scalar .bool),
     locals := badLocals, body := Stmt.block (badLoop ++ [.ret (some (rv "ok"))]) },
   { name := "bad_parse_u64", params := [("s", .span)], ret := some (.scalar .u64),
     locals := badLocals, body := Stmt.block (badLoop ++ [.ret (some (rv "acc"))]) }]

/-- The test program: the wrappers, the planted parser, and (by `withLib`)
the library functions they call. -/
def libProg : Program := withLib
  { structs := []
    globals := [⟨"a", .arr (.scalar .u8) cap⟩, ⟨"b", .arr (.scalar .u8) cap⟩]
    funs := badDefs ++ [putFun "a", putFun "b", qEq, qFind,
      qFun "q_u64ok" "span_parse_u64_ok" .bool, qFun "q_u64" "span_parse_u64" .u64,
      qFun "q_i64ok" "span_parse_i64_ok" .bool, qFun "q_i64" "span_parse_i64" .u64,
      qFun "q_bad_u64ok" "bad_parse_u64_ok" .bool, qFun "q_bad_u64" "bad_parse_u64" .u64] }

/-- checked by: `lake build` -/
example : Wf.check libProg = [] := rfl
/-- checked by: `lake build`: every library function is printed in. -/
example : libProg.funs.length = 12 + 6 := rfl

/-! ## Drawing cases -/

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def draw (st : UInt64) (k : Nat) : UInt64 × Nat :=
  let st := next st
  (st, (st >>> 33).toNat % k)

def bytesOf (s : String) : List UInt8 := s.toUTF8.toList

/-- Decimal values at the parsers' edges. -/
def edges : List Nat :=
  [0, 1, 9, 10, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
   2 ^ 64 + 5, 2 ^ 64 + 6, 2 ^ 64 * 10, 1844674407370955161, 1844674407370955162,
   18446744073709551609, 18446744073709551610, 2 ^ 64 - 6, 2 ^ 65, 10 ^ 19, 10 ^ 20,
   10 ^ 20 - 1, 2 ^ 128]

/-- Bytes that are not digits, around them. -/
def nonDigits : List UInt8 := [47, 58, 45, 43, 32, 0, 255, 97, 48 - 1]

def drawDigits (st : UInt64) (k : Nat) : UInt64 × List UInt8 := Id.run do
  let mut st := st
  let mut out := []
  for _ in [0:k] do
    let (s', d) := draw st 10
    st := s'
    out := out ++ [UInt8.ofNat (48 + d)]
  return (st, out)

/-- One string, aimed at the edges. -/
def drawString (st : UInt64) : UInt64 × List UInt8 :=
  let (st, kind) := draw st 8
  let (st, ei) := draw st edges.length
  let (st, k) := draw st 6
  let (st, sgn) := draw st 3
  let e := edges[ei]!
  let near := if k < 3 then e - k else e + k
  let lead := List.replicate (if k == 5 then 3 else 0) (48 : UInt8)
  let sign : List UInt8 := if sgn == 0 then [45] else []
  match kind with
  | 0 => (st, sign ++ lead ++ bytesOf (toString e))
  | 1 => (st, sign ++ lead ++ bytesOf (toString near))
  | 2 =>
    -- a non-digit at a random position of an edge value
    let ds := bytesOf (toString near)
    let (st, pos) := draw st (ds.length + 1)
    let (st, ni) := draw st nonDigits.length
    (st, sign ++ ds.take pos ++ [nonDigits[ni]!] ++ ds.drop (pos + 1))
  | 3 =>
    let (st, len) := draw st 26
    let (st, ds) := drawDigits st len
    (st, sign ++ ds)
  | 4 =>
    -- the empty span, `-`, `0`, `-0`, leading zeros alone
    let (st, j) := draw st 5
    (st, [[], [45], [48], [45, 48], [48, 48, 48]][j]!)
  | 5 =>
    -- random bytes over a small alphabet
    let (st, len) := draw st 12
    Id.run do
      let mut st := st
      let mut out := []
      for _ in [0:len] do
        let (s', j) := draw st 14
        st := s'
        out := out ++ [([48, 49, 53, 57, 45, 47, 58, 0, 255, 32, 49, 50, 51, 120] : List UInt8)[j]!]
      return (st, out)
  | _ =>
    -- leading zeros before an edge value
    let (st, z) := draw st 25
    (st, sign ++ List.replicate z 48 ++ bytesOf (toString e))

def w32 (n : Nat) : Value := .u32 (UInt32.ofNat n)
def w8 (n : UInt8) : Value := .u8 n

/-- One case: the writes and the queries. -/
def drawCase (st : UInt64) : UInt64 × List (Ident × List Value) :=
  let (st, str) := drawString st
  let str := str.take (cap - 8)
  let (st, off) := draw st (cap - str.length + 1)
  let len := str.length
  -- the copy in `b`: the same, a byte changed, or a byte longer
  let (st, mode) := draw st 4
  let (st, off2) := draw st (cap - len)
  let (st, pos) := draw st (len + 1)
  let str2 := match mode with
    | 0 => str.set pos (str.getD pos 0 + 1)
    | 1 => str ++ [48]
    | _ => str
  let (st, junk) := draw st 256
  let (st, ci) := draw st 4
  let c : UInt8 := [48, 45, str.getD pos 0, UInt8.ofNat junk][ci]!
  let puts := (str ++ [UInt8.ofNat junk]).zipIdx.filterMap fun (x, i) =>
    if off + i < cap then some ("put_a", [w32 (off + i), w8 x]) else none
  let puts2 := str2.zipIdx.map fun (x, i) => ("put_b", [w32 (off2 + i), w8 x])
  let qs := [("q_eq", [w32 off, w32 len, w32 off2, w32 str2.length]),
    ("q_find", [w32 off, w32 len, w8 c]),
    ("q_u64ok", [w32 off, w32 len]), ("q_u64", [w32 off, w32 len]),
    ("q_i64ok", [w32 off, w32 len]), ("q_i64", [w32 off, w32 len]),
    ("q_bad_u64ok", [w32 off, w32 len]), ("q_bad_u64", [w32 off, w32 len])]
  (st, puts ++ puts2 ++ qs)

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

/-- Run `n` cases; every call must succeed. -/
def run (seed n : Nat) : Except String (List (Ident × List Value × Option Value)) := do
  let some glb := initGlobals libProg | throw "no initial globals"
  let m0 : Mem := { glb := glb, hp := [], next := 0 }
  let rec go : Nat → UInt64 → Mem → Array (Ident × List Value × Option Value) →
      Except String (Array (Ident × List Value × Option Value))
    | 0, _, _, acc => pure acc
    | k + 1, st, m, acc => do
      let (st, calls) := drawCase st
      let mut m := m
      let mut acc := acc
      for (f, args) in calls do
        match callFun libProg m f args with
        | .ok (m', v) => m := m'; acc := acc.push (f, args, v)
        | .error e => throw s!"{f} {args.map render}: {repr e}"
      go k st m acc
  let r ← go n (UInt64.ofNat (seed * 2654435761 + 7)) m0 #[]
  return r.toList

/-- The reference, in C, from the requirement (card §2), in `__uint128_t`;
and the driver's checks against it. -/
def oracle : String := "
#include <stdio.h>
#include <string.h>
#ifdef PLANTED
#define CHK_U64OK q_bad_u64ok
#define CHK_U64 q_bad_u64
#else
#define CHK_U64OK q_u64ok
#define CHK_U64 q_u64
#endif
static int fails = 0;
static unsigned long checks = 0;
/* Digits from i on: 1 if all digits and at least one; the value, saturated past 2^64. */
static int ref_digits(const uint8_t *p, uint32_t i, uint32_t n, __uint128_t *v) {
  __uint128_t x = 0;
  if (i >= n) return 0;
  for (; i < n; i++) {
    if (p[i] < '0' || p[i] > '9') return 0;
    x = x * 10 + (p[i] - '0');
    if (x > ((__uint128_t)1 << 64)) x = ((__uint128_t)1 << 64) + 1;
  }
  *v = x; return 1;
}
static void bad(const char *what, uint32_t off, uint32_t len) {
  fails++;
  if (fails <= 5) fprintf(stderr, \"reference: %s(off=%u, len=%u) disagrees\\n\", what, off, len);
}
static void chk_u64(uint32_t off, uint32_t len) {
  __uint128_t v = 0;
  int ok = ref_digits(a + off, 0, len, &v) && v < ((__uint128_t)1 << 64);
  checks++;
  if (CHK_U64OK(off, len) != ok) bad(\"u64_ok\", off, len);
  if (CHK_U64(off, len) != (ok ? (uint64_t)v : 0)) bad(\"u64\", off, len);
}
static void chk_i64(uint32_t off, uint32_t len) {
  __uint128_t v = 0;
  const uint8_t *p = a + off;
  int neg = len > 0 && p[0] == '-';
  int ok = ref_digits(p, neg ? 1 : 0, len, &v) &&
    (neg ? v <= ((__uint128_t)1 << 63) : v < ((__uint128_t)1 << 63));
  uint64_t want = ok ? (neg ? (uint64_t)(-(__int128)v) : (uint64_t)v) : 0;
  checks++;
  if (q_i64ok(off, len) != ok) bad(\"i64_ok\", off, len);
  if (q_i64(off, len) != want) bad(\"i64\", off, len);
}
static void chk_find(uint32_t off, uint32_t len, uint8_t c) {
  uint32_t i = 0;
  while (i < len && a[off + i] != c) i++;
  checks++;
  if (q_find(off, len, c) != i) bad(\"find\", off, len);
}
static void chk_eq(uint32_t off, uint32_t len, uint32_t off2, uint32_t len2) {
  int want = len == len2 && memcmp(a + off, b + off2, len) == 0;
  checks++;
  if (q_eq(off, len, off2, len2) != want) bad(\"eq\", off, len);
}
"

/-- The wrappers, numbered for the driver's table. -/
def callIds : List Ident :=
  ["put_a", "put_b", "q_eq", "q_find", "q_u64ok", "q_u64", "q_i64ok", "q_i64", "q_bad_u64ok",
   "q_bad_u64"]

def argNat : Value → Nat
  | .u8 a => a.toNat
  | .u32 a => a.toNat
  | _ => 0

/-- The C driver: the calls in order, as a table, each answer printed, each
parse, find and comparison checked against the reference. -/
def driver (calls : List (Ident × List Value × Option Value)) : String :=
  let row := fun (f, args, _) =>
    let as := (args.map argNat ++ [0, 0, 0, 0]).take 4
    s!"  \{{callIds.idxOf f}, {", ".intercalate (as.map toString)}},\n"
  "#include \"lib.c\"\n" ++ oracle ++ "
struct call { uint32_t f, x, y, z, w; };
static const struct call calls[] = {
" ++ String.join (calls.map row) ++ "};

#define OUT(e) printf(\"%llu\\n\", (unsigned long long)(e))
int main(void) {
  for (size_t k = 0; k < sizeof calls / sizeof calls[0]; k++) {
    const struct call *c = &calls[k];
    switch (c->f) {
    case 0: put_a(c->x, (uint8_t)c->y); printf(\"-\\n\"); break;
    case 1: put_b(c->x, (uint8_t)c->y); printf(\"-\\n\"); break;
    case 2: OUT(q_eq(c->x, c->y, c->z, c->w)); chk_eq(c->x, c->y, c->z, c->w); break;
    case 3: OUT(q_find(c->x, c->y, (uint8_t)c->z)); chk_find(c->x, c->y, (uint8_t)c->z); break;
    case 4: OUT(q_u64ok(c->x, c->y)); break;
    case 5: OUT(q_u64(c->x, c->y)); chk_u64(c->x, c->y); break;
    case 6: OUT(q_i64ok(c->x, c->y)); break;
    case 7: OUT(q_i64(c->x, c->y)); chk_i64(c->x, c->y); break;
    case 8: OUT(q_bad_u64ok(c->x, c->y)); break;
    default: OUT(q_bad_u64(c->x, c->y)); break;
    }
  }
  fprintf(stderr, \"reference: %lu checks, %d disagree\\n\", checks, fails);
  return fails ? 2 : 0;
}
"

def expected (calls : List (Ident × List Value × Option Value)) : String :=
  String.join (calls.map fun (_, _, v) =>
    match v with
    | some v => render v ++ "\n"
    | none => "-\n")

/-- `amcc --span-lib-fuzz <seed> <n> <dir>`. -/
def main (seed n : Nat) (dir : String) : IO UInt32 := do
  match run seed n with
  | .error e => IO.eprintln s!"amcc: span-lib fuzz: {e}"; return 1
  | .ok calls =>
    let d := System.FilePath.mk dir
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "lib.c") (Codegen.Print.program libProg)
    IO.FS.writeFile (d / "driver.c") (driver calls)
    IO.FS.writeFile (d / "expected.txt") (expected calls)
    IO.eprintln s!"amcc: {n} cases, {calls.length} calls"
    return 0

end Amcc.Gen.SpanLibFuzz
