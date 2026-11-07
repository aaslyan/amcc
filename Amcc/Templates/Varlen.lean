import Amcc.Dmmeta
import Amcc.Templates.Layout
import Amcc.CSubset.Calls

/-!
# AMCC — `Varlen`, the variable-length tail of a record

Card `varlen`. In `amc` a `Varlen` field is the bytes that follow a message
struct in memory: `$name_Addr` is `(u8*)&parent + sizeof(parent)`, and the
number of elements comes from the message's length field (`dmmeta.lenfld`),
or from a `$name_end` offset the struct keeps when the field is not the last.

AMCC's memory is a tree of typed values, with no bytes past the end of a
struct, so the tail is stored **inline**: the array `uint8_t f[K]` and the
count `uint32_t n_f`, both added to the owning struct by this template, as
`Smallstr` adds its count byte. `K` is the capacity: the field's
`dmmeta.inlary` `max` when there is one, else `defaultCap`. The count plays
the part of `amc`'s `$name_end` (in elements, not bytes) and of the length
field.

```c
void      C_f_Init(C *row);                          // row->n_f = 0
uint32_t  C_f_N(C *row);                             // return row->n_f
uint8_t  *C_f_Addr(C *row);                          // return &row->f[0]
amcc_span C_f_Getary(C *row);                        // the elements as a span
bool      C_f_ReadStrptrMaybe(C *row, amcc_span s);  // s.n <= K: copy, true
```

Elements are `u8` (`arg:u8` or `arg:char`). `curs` and `Print` are not
emitted (card §1).
-/

namespace Templates
namespace Varlen

open CSubset

/-- The capacity of a `Varlen` field with no `dmmeta.inlary` record. -/
def defaultCap : Nat := 1024

structure Names where
  /-- The count, on the owning struct. -/
  count : Ident
  init  : Ident
  size  : Ident
  addr  : Ident
  getary : Ident
  readStrptr : Ident
  deriving Repr, Inhabited, DecidableEq

def names (owner fld : Ident) : Names where
  count := "n_" ++ fld
  init  := owner ++ "_" ++ fld ++ "_Init"
  size  := owner ++ "_" ++ fld ++ "_N"
  addr  := owner ++ "_" ++ fld ++ "_Addr"
  getary := owner ++ "_" ++ fld ++ "_Getary"
  readStrptr := owner ++ "_" ++ fld ++ "_ReadStrptrMaybe"

def parRow : Ident := "row"
def parS   : Ident := "s"
def tmpN   : Ident := "_n"
def tmpI   : Ident := "_i"

/-- `row-><x>` -/
def rowFld (x : Ident) : LVal := .fld (.deref parRow) x

/-- `_x` -/
def rdv (x : Ident) : Expr := .rd (.var x)

/-- The array and the count the template adds to the owning struct. -/
def ownerFields (nm : Names) (fld : Ident) (cap : Nat) : List (Ident × Ty) :=
  [(fld, .arr (.scalar .u8) cap), (nm.count, .scalar .u32)]

/-- ```c
void C_f_Init(C *row) { row->n_f = 0u; }
``` -/
def initDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.init
  params := [(parRow, .ptr (.strct owner))]
  ret    := none
  locals := []
  body   := .assign (rowFld nm.count) (.lit (.u32 0))

/-- ```c
uint32_t C_f_N(C *row) { return row->n_f; }
``` -/
def sizeDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.size
  params := [(parRow, .ptr (.strct owner))]
  ret    := some (.scalar .u32)
  locals := []
  body   := .ret (some (.rd (rowFld nm.count)))

/-- ```c
uint8_t *C_f_Addr(C *row) { return &row->f[0]; }
```
`amc`'s `(u8*)&parent + sizeof(parent)`: the address of the first element. -/
def addrDef (nm : Names) (owner fld : Ident) : FunDef where
  name   := nm.addr
  params := [(parRow, .ptr (.strct owner))]
  ret    := some (.ptr (.scalar .u8))
  locals := []
  body   := .ret (some (.addr (.idx (rowFld fld) (.lit 0))))

/-- ```c
amcc_span C_f_Getary(C *row) { return amcc_span_of(row->f, 0u, row->n_f); }
``` -/
def getaryDef (nm : Names) (owner fld : Ident) : FunDef where
  name   := nm.getary
  params := [(parRow, .ptr (.strct owner))]
  ret    := some .span
  locals := []
  body   := .ret (some (.spanOf (rowFld fld) (.lit (.u32 0)) (.rd (rowFld nm.count))))

/-- ```c
bool C_f_ReadStrptrMaybe(C *row, amcc_span s) {
  uint32_t _n = 0u; uint32_t _i = 0u;
  _n = (s).n;
  if ((K < _n)) { return false; }
  for (_i = 0; _i < _n; ++_i) { row->f[_i] = (s).p[_i]; }
  row->n_f = _n;
  return true;
}
```
`amc`'s `tfunc_Varlen_ReadStrptrMaybe` for `char`/`u8` appends the string
to the message being built and returns `true`; here the tail has a capacity,
so a string longer than `K` is refused and the row is left as it was. -/
def readStrptrDef (nm : Names) (owner fld : Ident) (cap : Nat) : FunDef where
  name   := nm.readStrptr
  params := [(parRow, .ptr (.strct owner)), (parS, .span)]
  ret    := some (.scalar .bool)
  locals := [LocalDef.zeroed tmpN .u32, LocalDef.zeroed tmpI .u32]
  body   := Stmt.block [
    .assign (.var tmpN) (.spanLen (rdv parS)),
    .cond (.bin .lt (.lit (.u32 (UInt32.ofNat cap))) (rdv tmpN))
      (.ret (some (.lit (.bool false)))) .skip,
    .forN tmpI (.var tmpN) (Stmt.block [
      .assign (.idx (rowFld fld) (.var tmpI)) (.spanAt (rdv parS) (rdv tmpI))]),
    .assign (rowFld nm.count) (rdv tmpN),
    .ret (some (.lit (.bool true)))]

/-- The five operations for one field. -/
def defsFor (nm : Names) (owner fld : Ident) (cap : Nat) : List FunDef :=
  [ initDef nm owner, sizeDef nm owner, addrDef nm owner fld, getaryDef nm owner fld,
    readStrptrDef nm owner fld cap ]

/-! ## The schema side -/

/-- The capacity of the `Varlen` field `f` of `owner`. -/
def capOf (d : Dmmeta.Db) (owner f : Dmmeta.Ident) : Nat :=
  (d.inlaryMax? owner f).getD defaultCap

/-- Why a `Varlen` field cannot be generated, if it cannot: its element is
not a byte, its capacity is not a legal array size, or a field follows it
that is not a `Varlen` (`amc`'s `amc.varlen_last`). -/
def reject? (d : Dmmeta.Db) (owner : Dmmeta.Ident) (f : Dmmeta.Field) : Option String :=
  let loc := s!"{owner}.{f.name}"
  let cap := capOf d owner f.name
  let after : List Dmmeta.Field := match d.find? owner with
    | some c => (c.fields.dropWhile (fun g => g.name != f.name)).drop 1
    | none => []
  if f.arg != "u8" && f.arg != "char" then
    some s!"{loc}: Varlen of {f.arg}: only u8 or char elements are generated"
  else if cap == 0 || CSubset.Wf.u32Bound ≤ cap then
    some s!"{loc}: Varlen capacity {cap} is not a legal array size"
  else if after.any (fun g => g.reftype != .Varlen) then
    some s!"{loc}: Varlen field(s) must be last"
  else none

namespace Examples

/-- checked by: `lake build` -/
example : (defsFor (names "msg" "text") "msg" "text" 64).map FunDef.name =
    ["msg_text_Init", "msg_text_N", "msg_text_Addr", "msg_text_Getary",
     "msg_text_ReadStrptrMaybe"] := rfl

/-- A record whose only data is its tail, and the program the template makes
for it: the checker accepts it.

checked by: `lake build` -/
example : CSubset.Wf.check
    { structs := [{ name := "msg", fields := [("type", .scalar .u32)] ++
                      ownerFields (names "msg" "text") "text" 64 }]
      globals := []
      funs := defsFor (names "msg" "text") "msg" "text" 64 } = [] := rfl

end Examples

end Varlen
end Templates
