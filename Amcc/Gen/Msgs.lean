import Amcc.Templates.Ssim
import Amcc.Gen.Basic

/-!
# Length-framed messages: `dmmeta.lenfld` and the `Opt` tail (card `t6c`)

In `amc` a message is a packed struct with a length field
(`dmmeta.lenfld field:<ctype>.<f> extra:E scale:S`): the message is
`f * S - E` bytes long (`LengthExpr`, `cpp/amc/main.cpp`), and an `Opt`
field is a record of type `arg` that follows the struct in memory and is
there when the length leaves room for it (`cpp/amc/opt.cpp`):

* `GetMsgLength(parent)`: `i32(parent.f * S - E)`;
* `Opt.Get(parent)`: a pointer to the record past `sizeof(parent)`, or
  `NULL` when `sizeof(parent) + sizeof(arg) > length`; when `arg` has a
  length field of its own, also `NULL` when that one is shorter than
  `sizeof(arg)` or reaches past the parent's length;
* `Opt.Print(parent, out)`: the record, when there is one, in its string form;
* `Opt.ReadStrptrMaybe(parent, s)`: the record read from a string, the length
  set to cover it.

AMCC's memory has nothing past the end of a struct, so the record is stored
**inline**, as the field `arg f` the template adds to the owner, and the
length field says whether it is there, as in `amc`. `sizeof` is the packed
size of the declared fields (`wireSize`): `amc`'s messages are packed
(`dmmeta.pack`), and the fields the templates add to a row (links, counts)
are not on the wire. The length tests are made on `uint64_t` with both sides
non-negative, so they are the integer inequalities `amc` writes on `i32`
without its overflow. `GetMsgLength` returns the length as `uint32_t`
(`amc`'s `i32`, two's complement), and `Print` writes into the caller's line
from its start as `C_Print` does.

`GetMsgMemptr` and `Opt.Getary` (the message's or the tail's bytes as a
span) are not emitted: a span is a window onto a `u8` array, and a struct in
AMCC's memory is a value, not bytes.

```c
uint32_t P_GetMsgLength(P *row);
C       *P_f_Get(P *row);
uint32_t P_f_Print(P *row, uint8_t (*out)[1024]);   // arg has a cfmt
bool     P_f_ReadStrptrMaybe(P *row, amcc_span s);   // arg has a cfmt, no lenfld
```
-/

namespace Amcc.Gen.Msgs

open CSubset Amcc.Gen

/-- A length field: its C name, its type (`u8` or `u32`), `scale`, `extra`. -/
structure Lf where
  fld : Ident
  ty : ScalarTy
  scale : Nat
  extra : Int
  deriving Repr, Inhabited, DecidableEq

/-- An `Opt` field: its C name, its record's struct, the record's packed
size, its own length field, and whether it has a `cfmt` (`Print`, and
`ReadStrptrMaybe` when it has no length field). -/
structure Op where
  fld : Ident
  arg : Ident
  size : Nat
  clen : Option Lf
  cfmt : Bool
  deriving Repr, Inhabited, DecidableEq

/-- A ctype with a length field: its struct, its packed size (the `Opt`
excluded), the length field, its `Opt`. -/
structure Mg where
  owner : Ident
  hdr : Nat
  len : Lf
  opt : Option Op
  deriving Repr, Inhabited, DecidableEq

/-- `E⁺`, `E⁻`: the extra's parts, so every test is between sums. -/
def Lf.ep (l : Lf) : Nat := l.extra.toNat
def Lf.en (l : Lf) : Nat := (-l.extra).toNat

/-- The length a field value `n` stands for. -/
def Lf.total (l : Lf) (n : Nat) : Int := (n : Int) * l.scale - l.extra

/-- The width of the length field. -/
def Lf.bits (l : Lf) : Nat := Dmmeta.bitfldBits l.ty

/-- The value of the length field that makes room for `need` bytes: the
least `n` with `n * S - E ≥ need`. -/
def Lf.cover (l : Lf) (need : Nat) : Nat := ((need + l.extra).toNat + l.scale - 1) / l.scale

/-- The bounds under which the tests do not overflow `uint64_t` and the
literals are what they say. Decided per schema. -/
def Lf.ok (l : Lf) : Bool :=
  (l.ty == .u8 || l.ty == .u32) && 1 ≤ l.scale && l.scale < 65536 && l.ep < 65536 && l.en < 65536

/-- Is the record there, for parent length value `n` and record length
value `k`: room for the record, and for a record with a length field, that
length at least the record and within the parent's. -/
def present (g : Mg) (op : Op) (n k : Nat) : Bool :=
  decide ((g.hdr + op.size : Int) ≤ g.len.total n) &&
    match op.clen with
    | none => true
    | some cl => decide ((op.size : Int) ≤ cl.total k) && decide (g.hdr + cl.total k ≤ g.len.total n)

def Op.ok (op : Op) : Bool :=
  op.size < 1048576 && match op.clen with
    | none => true
    | some cl => cl.ok

/-- The schema's message, within the bounds; `ReadStrptrMaybe`'s length
value fits the field. -/
def Mg.ok (g : Mg) : Bool :=
  g.len.ok && g.hdr < 1048576 && match g.opt with
    | none => true
    | some op => op.ok && g.len.cover (g.hdr + op.size) < 2 ^ g.len.bits && op.fld != g.len.fld

def Mg.Valid (g : Mg) : Prop := g.ok = true

instance (g : Mg) : Decidable g.Valid := by unfold Mg.Valid; infer_instance

/-! ## The functions -/

variable (g : Mg)

def Mg.lenFn : Ident := s!"{g.owner}_GetMsgLength"
def Mg.fn (op : Op) (x : String) : Ident := s!"{g.owner}_{op.fld}_{x}"

def rowL : LVal := .deref "row"
def Op.lv (op : Op) : LVal := .fld rowL op.fld

/-- `(uint64_t)b.f * S` -/
def Lf.wide (l : Lf) (b : LVal) : Expr := .bin .mul (.cast .u64 (.rd (.fld b l.fld))) (u64l l.scale)

/-- The test of `present`, on `uint64_t`. -/
def presentE (op : Op) : Expr :=
  let base := le (u64l (g.hdr + op.size + g.len.ep)) (add (g.len.wide rowL) (u64l g.len.en))
  match op.clen with
  | none => base
  | some cl =>
    land base (land (le (u64l (op.size + cl.ep)) (add (cl.wide op.lv) (u64l cl.en)))
      (le (add (cl.wide op.lv) (u64l (g.hdr + cl.en + g.len.ep))) (add (g.len.wide rowL) (u64l (g.len.en + cl.ep)))))

/-- `uint32_t P_GetMsgLength(P *row) { return (uint32_t)row->f * S - E; }`
(`+ (-E)` for a negative `E`). -/
def lenDef : FunDef :=
  let x := Expr.bin .mul (.cast .u32 (.rd (.fld rowL g.len.fld))) (u32l g.len.scale)
  { name := g.lenFn, params := [("row", ptrT g.owner)], ret := some (.scalar .u32), locals := []
  , body := blk [ret (if 0 ≤ g.len.extra then sub x (u32l g.len.ep) else add x (u32l g.len.en))] }

/-- `C *P_f_Get(P *row) { return present ? &row->f : NULL; }` -/
def getDef (op : Op) : FunDef :=
  { name := g.fn op "Get", params := [("row", ptrT g.owner)], ret := some (ptrT op.arg), locals := []
  , body := blk [ret (.cond (presentE g op) (.addr op.lv) (nul op.arg))] }

/-- `uint32_t P_f_Print(P *row, uint8_t (*out)[1024])`: the record's line
(`C_Print`) when it is there, its length returned; else `0`. -/
def printDef (op : Op) : FunDef :=
  { name := g.fn op "Print", params := [("row", ptrT g.owner), ("out", Amcc.Gen.SsimLib.lineTy)]
  , ret := some (.scalar .u32), locals := [u32L "_r"]
  , body := blk [ when (presentE g op) [callTo "_r" (Templates.Ssim.names op.arg).print [.addr op.lv, rv "out"]]
                , ret (rv "_r") ] }

/-- `bool P_f_ReadStrptrMaybe(P *row, amcc_span s)`: the record read
(`C_ReadStrptrMaybe`); on success the length field set to cover it. -/
def readDef (op : Op) : FunDef :=
  { name := g.fn op "ReadStrptrMaybe", params := [("row", ptrT g.owner), ("s", .span)]
  , ret := some (.scalar .bool), locals := [boolL "_ok"]
  , body := blk [ callTo "_ok" (Templates.Ssim.names op.arg).readStrptr [.addr op.lv, rv "s"]
                , when (rv "_ok") [set (.fld rowL g.len.fld) (litOf g.len.ty (g.len.cover (g.hdr + op.size)))]
                , ret (rv "_ok") ] }

/-- Does the `Opt` get `ReadStrptrMaybe`? -/
def Op.readQ (op : Op) : Bool := op.cfmt && op.clen.isNone

/-- The functions, callees first. -/
def defs : List FunDef :=
  [lenDef g] ++ match g.opt with
    | none => []
    | some op => [getDef g op] ++ (if op.cfmt then [printDef g op] else [])
        ++ (if op.readQ then [readDef g op] else [])

/-! ## The schema side -/

open Dmmeta (Db Ctype Reftype)

/-- The packed size of a scalar. -/
def scalarSize : ScalarTy → Nat
  | .u8 => 1 | .u32 => 4 | .u64 => 8 | .bool => 1

/-- The packed size of a ctype's declared fields, an `Opt` excluded; `fuel`
bounds the nesting (the layout is acyclic). -/
def wireSize (d : Db) : Nat → Ctype → Except String Nat
  | 0, c => throw s!"message {c.name}: records nested too deep"
  | k + 1, c => do
    let mut n := 0
    for f in c.fields do
      match f.reftype with
      | .Opt | .Bitfld => pure ()
      | .Smallstr =>
        match d.smallstr? c.name f.name with
        | some (len, .rpascal, _, _) => n := n + len + 1
        | some (len, _, _, _) => n := n + len
        | none => throw s!"message {c.name}: field {f.name}: no dmmeta.smallstr"
      | .Val | .Pkey =>
        match d.find? f.arg with
        | none => throw s!"message {c.name}: field {f.name}: no ctype {f.arg}"
        | some a =>
          match a.scalar with
          | some t => n := n + scalarSize t
          | none =>
            if f.reftype == .Pkey then throw s!"message {c.name}: field {f.name}: a key to a record is not on the wire"
            if a.fields.any (·.reftype == .Opt) then
              throw s!"message {c.name}: field {f.name}: a record with an Opt is not nested"
            n := n + (← wireSize d k a)
      | r => throw s!"message {c.name}: field {f.name} is a {r.name}; a message is Val, Pkey, Smallstr and Bitfld fields and a last Opt"
    return n

/-- A ctype's length field, resolved. -/
def lfOf (d : Db) (c : Dmmeta.Ident) : Except String (Option Lf) := do
  match d.lenflds.find? (·.ctype == c) with
  | none => return none
  | some r =>
    let loc := s!"dmmeta.lenfld {r.ctype}.{r.field}"
    let t ← match Dmmeta.scalarField d r.ctype r.field with
      | some .u8 => pure ScalarTy.u8
      | some .u32 => pure ScalarTy.u32
      | _ => throw s!"{loc}: the length field must be a u8 or u32 Val"
    let l : Lf := { fld := Dmmeta.mangle r.field, ty := t, scale := r.scale, extra := r.extra }
    if !l.ok then throw s!"{loc}: scale must be 1 … 65535 and |extra| below 65536"
    return some l

/-- Every ctype with a length field, resolved; an `Opt` needs one on its
owner, and is the owner's last field. -/
def resolve (d : Db) : Except String (List Mg) := do
  let fuel := d.ctypes.length + 1
  for c in d.ctypes do
    let opts := c.fields.filter (·.reftype == .Opt)
    if !opts.isEmpty then
      if !d.lenflds.any (·.ctype == c.name) then
        throw s!"{c.name}: an Opt field needs a dmmeta.lenfld on {c.name}"
      if opts.length > 1 || (c.fields.getLast?.map (·.reftype)) != some .Opt then
        throw s!"{c.name}: an Opt must be the last field, and only one"
    if c.fields.any (·.reftype == .Varlen) && d.lenflds.any (·.ctype == c.name) then
      throw s!"{c.name}: a Varlen tail with a dmmeta.lenfld is not generated (card varlen-elem)"
  let mut out := []
  for r in d.lenflds do
    let c ← match d.find? r.ctype with
      | some c => pure c
      | none => throw s!"dmmeta.lenfld: ctype {r.ctype} is not declared"
    let some l ← lfOf d r.ctype | throw s!"dmmeta.lenfld {r.ctype}: unresolved"
    let hdr ← wireSize d fuel c
    let op ← match c.fields.find? (·.reftype == .Opt) with
      | none => pure none
      | some f =>
        let a ← match d.find? f.arg with
          | some a => if a.scalar.isSome then throw s!"{c.name}.{f.name}: an Opt of a scalar is not generated" else pure a
          | none => throw s!"{c.name}.{f.name}: no ctype {f.arg}"
        let size ← wireSize d fuel a
        let clen ← lfOf d a.name
        pure (some { fld := Dmmeta.mangle f.name, arg := Dmmeta.mangle a.name, size, clen
                     cfmt := d.cfmts.contains a.name : Op })
    let g : Mg := { owner := Dmmeta.mangle c.name, hdr, len := l, opt := op }
    if !g.ok then
      throw s!"dmmeta.lenfld {r.ctype}: the message is too large, or the length that covers its Opt does not fit the field"
    out := out ++ [g]
  return out

/-- An `Opt` field lowers to its record, inline. -/
def ownerField (d : Db) (f : Dmmeta.Field) : List (Ident × Ty) :=
  match d.find? f.arg with
  | some a => if a.scalar.isNone then [(Dmmeta.mangle f.name, .strct (Dmmeta.mangle a.name))] else []
  | none => []

end Amcc.Gen.Msgs
