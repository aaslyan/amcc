import Amcc.Gen.Fuzz

/-!
# The requirement oracle for the string copies, at its boundaries

Card `smallstr-strptr`, §6. The fuzzer's oracle (`Fuzz.strptrOracle`: after
`SetStrptr(s)` the string is `s.take N`, after `AddStrptr(s)` it is
`(v ++ s).take N`, on Lean lists) is run here on fixed call sequences at the
boundaries: a capacity of 255 (the `u8` count's ceiling), a full string, a
span longer than the capacity, and self-append through `Getary`. The emitted
functions pass; two planted bugs fail:

* `AddStrptr` storing the unclipped count (`(uint8_t)(_k + s.n)`),
* `SetStrptr` clipping at `N + 1` (the dead byte) instead of `N`.

Each stays in bounds, so only the requirement can catch it.
-/

namespace Amcc.Gen.SmallstrStrptrChecks

open CSubset Templates.Smallstr

/-- `buf[i] = b;`, to fill a source buffer. -/
def putFun : FunDef :=
  { name := "put", params := [("i", .scalar .u32), ("b", .scalar .u8)], ret := none,
    locals := [], body := .assign (.idx (.glob "buf") (.var "i")) (.rd (.var "b")) }

/-- One row `g` with a string field `ch` of capacity `n`, a 300-byte buffer,
and the functions `fs` (the field's, by default). -/
def prog (n : Nat) (fs : Names → List FunDef := fun nm => defsFor nm "row" "ch" n) :
    Program :=
  { structs := [{ name := "row", fields := [("ch", .arr (.scalar .u8) (n + 1)),
                                            ("n_ch", .scalar .u8)] }]
  , globals := [⟨"g", .strct "row"⟩, ⟨"buf", .arr (.scalar .u8) 300⟩]
  , funs := fs (names "row" "ch") ++ [putFun] }

def row : Value := .ptr ⟨.glob "g", []⟩
def ch : Path := ⟨.glob "g", [.fld "ch"]⟩
def buf : Path := ⟨.glob "buf", []⟩

/-- A call: a function and its arguments; `none` for a span argument means
the span `Getary` just returned. -/
abbrev Call := Ident × List (Option Value)

/-- Run the calls, checking the oracle after each: `true` when every call is
defined and meets the requirement. -/
def runChecked (p : Program) (cs : List Call) : Bool := Id.run do
  let some glb := initGlobals p | return false
  let mut m : Mem := { glb, hp := [], next := 0 }
  let mut last : Option Value := none
  for (f, as) in cs do
    let vs := as.map (fun a => a.getD (last.getD .null))
    let some fd := p.funs.find? (fun d => d.name == f) | return false
    match callFun p m f vs with
    | .ok (m', r) =>
      if !Fuzz.strptrOracle fd m m' vs then return false
      m := m'
      last := r
    | .error _ => return false
  return true

def nm : Names := names "row" "ch"

/-- Fill `buf[0 … k - 1]` with `1, 2, …`. -/
def fill (k : Nat) : List Call :=
  (List.range k).map (fun i => ("put", [some (.u32 i.toUInt32), some (.u8 (i + 1).toUInt8)]))

/-- The boundary sequence for capacity `n`. -/
def seqFor (n : Nat) : List Call :=
  fill 300 ++
  [ (nm.setStrptr, [some row, some (.span buf 0 300)]),       -- longer than `N`: clipped
    (nm.addStrptr, [some row, some (.span buf 5 3)]),         -- full: nothing added
    (nm.setStrptr, [some row, some (.span buf 10 0)]),        -- empty
    (nm.addStrptr, [some row, some (.span buf 0 (n - 1))]),   -- one short of full
    (nm.addStrptr, [some row, some (.span buf 7 2)]),         -- one byte fits
    (nm.setStrptr, [some row, some (.span buf 0 3)]),
    (nm.getary, [some row]),
    (nm.addStrptr, [some row, none]),                         -- self-append: 6 bytes
    (nm.getary, [some row]),
    (nm.addStrptr, [some row, none]),                         -- 12
    (nm.getary, [some row]),
    (nm.setStrptr, [some row, none]),                         -- itself
    (nm.setStrptr, [some row, some (.span ch 2 4)]),          -- a part of itself
    (nm.setStrptr, [some row, some (.span ch 0 (n + 1))]) ]   -- its whole array

/-- `AddStrptr` storing the unclipped count. -/
def addBadCount (nm : Names) (n : Nat) : FunDef :=
  let d := addStrptrDef nm "row" "ch" n
  { d with body := Stmt.block [
      .assign (.var tmpK) (.cast .u32 (.rd (rowFld nm.count))),
      .assign (.var tmpN) (.spanLen (rdv parS)),
      .assign (.var tmpN) (.cond
        (.bin .lt (rdv tmpN) (.bin .sub (.lit (.u32 (UInt32.ofNat n))) (rdv tmpK)))
        (rdv tmpN) (.bin .sub (.lit (.u32 (UInt32.ofNat n))) (rdv tmpK))),
      .forN tmpI (.var tmpN) (Stmt.block [
        .assign (.var tmpJ) (.bin .add (rdv tmpK) (rdv tmpI)),
        .assign (.idx (rowFld "ch") (.var tmpJ)) (.spanAt (rdv parS) (rdv tmpI))]),
      .assign (rowFld nm.count) (.cast .u8 (.bin .add (rdv tmpK) (.spanLen (rdv parS))))] }

/-- `SetStrptr` clipping at `N + 1`. -/
def setOffByOne (nm : Names) (n : Nat) : FunDef := setStrptrDef nm "row" "ch" (n + 1)

-- The emitted functions meet the requirement, at 16 and at 255.
#guard runChecked (prog 16) (seqFor 16)
#guard runChecked (prog 255) (seqFor 255)

/-- The field's functions with one replaced. -/
def swap (n : Nat) (pick : Names → Ident) (bad : Names → Nat → FunDef) (nm : Names) :
    List FunDef :=
  (defsFor nm "row" "ch" n).map (fun d => if d.name == pick nm then bad nm n else d)

-- The planted bugs are caught.
#guard !runChecked (prog 16 (swap 16 Names.addStrptr addBadCount)) (seqFor 16)
#guard !runChecked (prog 255 (swap 255 Names.addStrptr addBadCount)) (seqFor 255)
#guard !runChecked (prog 16 (swap 16 Names.setStrptr setOffByOne)) (seqFor 16)
#guard !runChecked (prog 255 (swap 255 Names.setStrptr setOffByOne)) (seqFor 255)

end Amcc.Gen.SmallstrStrptrChecks
