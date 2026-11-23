import Amcc.Codegen.Print
import Amcc.Codegen.Parse
import Amcc.Gen.BitLib

/-!
# The bit library's differential test (card `csubset-shl`)

`amcc --bit-lib-fuzz <seed> <n> <dir>` emits `prog.c` (the four `BitLib`
functions via `withLib`), checks `parse (print P) = P`, runs `amcc_ctz64`,
`amcc_fls64`, `amcc_pow2_64`, and `amcc_mask_hi64` on all edge cases
(`0`, `1`, `2^63`, `UINT64_MAX`, every single bit `2^i`, every shift count
`0..63`, every prefix length `0..64`) plus `n` pseudo-random inputs under
CSubset's `callFun`, and emits a C driver that calls the printed C functions
and checks every output against both Lean's semantics (`expected.txt`) and an
independent loop-based C reference.
-/

namespace Amcc.Gen.BitLibFuzz

open CSubset Codegen
open Amcc.Gen.BitLib (withLib defs)

private def rv (x : Ident) : Expr := .rd (.var x)

def libProg : Program :=
  { structs := [], globals := [], funs := defs }

/-- checked by: `lake build` -/
example : Wf.check libProg = [] := rfl

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def edgeWords : List UInt64 :=
  [0, 1, 2, 3, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
   0x0000000100000000, 0x00000000FFFFFFFF, 0xFFFFFFFF00000000,
   0x5555555555555555, 0xAAAAAAAAAAAAAAAA] ++
  (List.range 64).map (fun i => (1 : UInt64) <<< UInt64.ofNat i) ++
  (List.range 64).map (fun i => ((1 : UInt64) <<< UInt64.ofNat i) - 1)

def drawWords : Nat → UInt64 → List UInt64
  | 0, _ => []
  | k + 1, st =>
    let st := next st
    let w := match k % 4 with
      | 0 => st
      | 1 => st <<< UInt64.ofNat ((st >>> 58).toNat % 64)
      | 2 => st >>> UInt64.ofNat ((st >>> 58).toNat % 64)
      | _ => st &&& (st - 1)
    w :: drawWords k st

def renderVal : Value → String
  | .u32 v => toString v.toNat
  | .u64 v => toString v.toNat
  | _ => "?"

def evalOne (m : Mem) (fn : Ident) (args : List Value) : Except String String :=
  match callFun libProg m fn args with
  | .ok (_, some v) => pure (renderVal v)
  | .ok (_, none) => throw s!"{fn}: void return"
  | .error e => throw s!"{fn}: error {repr e}"

def driverC (words : List UInt64) : String :=
  let wordLines := words.map (fun w =>
    s!"  check_word({w.toNat}ull);\n")
  "#include <stdio.h>\n#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n\n" ++
  "#include \"prog.c\"\n\n" ++
  "static uint32_t ref_ctz64(uint64_t x) {\n" ++
  "  if (x == 0ull) return 64u;\n" ++
  "  uint32_t c = 0u;\n" ++
  "  while ((x & 1ull) == 0ull) { x >>= 1; c++; }\n" ++
  "  return c;\n}\n\n" ++
  "static uint32_t ref_fls64(uint64_t x) {\n" ++
  "  uint32_t c = 0u;\n" ++
  "  while (x != 0ull) { x >>= 1; c++; }\n" ++
  "  return c;\n}\n\n" ++
  "static uint64_t ref_mask_hi64(uint32_t n) {\n" ++
  "  uint64_t r = 0ull;\n" ++
  "  for (uint32_t i = 0u; i < n; ++i) r |= (1ull << (63u - i));\n" ++
  "  return r;\n}\n\n" ++
  "static void check_word(uint64_t x) {\n" ++
  "  uint32_t c = amcc_ctz64(x);\n" ++
  "  uint32_t f = amcc_fls64(x);\n" ++
  "  if (c != ref_ctz64(x)) { fprintf(stderr, \"ctz64 mismatch on %llu\\n\", (unsigned long long)x); exit(1); }\n" ++
  "  if (f != ref_fls64(x)) { fprintf(stderr, \"fls64 mismatch on %llu\\n\", (unsigned long long)x); exit(1); }\n" ++
  "  printf(\"%u %u\\n\", c, f);\n}\n\n" ++
  "int main(void) {\n" ++
  String.join wordLines ++
  "  for (uint32_t k = 0u; k < 64u; ++k) {\n" ++
  "    uint64_t p = amcc_pow2_64(k);\n" ++
  "    if (p != (1ull << k)) { fprintf(stderr, \"pow2_64 mismatch on %u\\n\", k); return 1; }\n" ++
  "    printf(\"%llu\\n\", (unsigned long long)p);\n" ++
  "  }\n" ++
  "  for (uint32_t n = 0u; n <= 64u; ++n) {\n" ++
  "    uint64_t m = amcc_mask_hi64(n);\n" ++
  "    if (m != ref_mask_hi64(n)) { fprintf(stderr, \"mask_hi64 mismatch on %u\\n\", n); return 1; }\n" ++
  "    printf(\"%llu\\n\", (unsigned long long)m);\n" ++
  "  }\n" ++
  "  return 0;\n}\n"

def main (seed n : Nat) (dir : String) : IO UInt32 := do
  -- Verify parse-back of the printed bit library.
  let (h, c) := Print.splitFiles "bitlib" libProg
  let hh := Parse.headerHead "bitlib"
  let ch := Parse.implHead "bitlib"
  match Parse.program2 libProg.hosts (h.drop hh.length) (c.drop ch.length) with
  | some q =>
    if q != libProg then
      IO.eprintln "bit-lib-fuzz: printed library parsed back to a different program"
      return 1
  | none =>
    IO.eprintln "bit-lib-fuzz: printed library did not parse back"
    return 1
  let words := edgeWords ++ drawWords n (UInt64.ofNat (seed * 2654435761 + 1))
  let m : Mem := { glb := [], hp := [], next := 0 }
  let mut lines : Array String := #[]
  for w in words do
    match evalOne m "amcc_ctz64" [.u64 w], evalOne m "amcc_fls64" [.u64 w] with
    | .ok c, .ok f => lines := lines.push s!"{c} {f}"
    | .error e, _ | _, .error e => IO.eprintln s!"bit-lib-fuzz: {e}"; return 1
  for k in List.range 64 do
    match evalOne m "amcc_pow2_64" [.u32 (UInt32.ofNat k)] with
    | .ok v => lines := lines.push v
    | .error e => IO.eprintln s!"bit-lib-fuzz: {e}"; return 1
  for len in List.range 65 do
    match evalOne m "amcc_mask_hi64" [.u32 (UInt32.ofNat len)] with
    | .ok v => lines := lines.push v
    | .error e => IO.eprintln s!"bit-lib-fuzz: {e}"; return 1
  IO.FS.createDirAll dir
  let dp := System.FilePath.mk dir
  IO.FS.writeFile (dp / "prog.c") (Print.program libProg)
  IO.FS.writeFile (dp / "driver.c") (driverC words)
  IO.FS.writeFile (dp / "expected.txt") (String.join (lines.toList.map (· ++ "\n")))
  IO.eprintln s!"amcc: bit-lib-fuzz wrote {lines.size} answers (parse-back ok)"
  return 0

end Amcc.Gen.BitLibFuzz
