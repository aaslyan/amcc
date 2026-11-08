import Amcc.Gen.SsimLib
import Amcc.Gen.Basic

/-!
# The Kafka wire codec: `KafkaEncode`, `KafkaDecode` (card `t6c`)

`dmmeta.ckafka ctype:C valid_versions:V` makes `amc` emit
`C_KafkaEncode(buf, parent, version)` and `C_KafkaDecode(buf, parent,
version)` (`cpp/amc/kafka.cpp`): the fields with a `dmmeta.fkafka` record,
in declaration order, each when the version is in its `versions:`, each in
Kafka's encoding: a `bool` or an `int8` one byte, the wider integers
big-endian. A version outside `valid_versions` encodes nothing and decodes
to `false`.

AMCC generates the codec for fixed-width fields (`u8`, `bool`, `u32`,
`u64`, `i64` — `int64` is its two's complement, the `u64`'s bytes), with no
flexible versions, nullable or tagged fields, and not for a `response`
(whose decoder writes a `request_api_version` field): the strings, byte
arrays, arrays and varints of the flexible encoding are a follow-up.

```c
uint32_t C_KafkaEncode(C *row, uint8_t (*out)[1024], uint32_t pos, uint32_t version);
bool     C_KafkaDecode(C *row, amcc_span s, uint32_t version);
```

`Encode` writes into the caller's line from `pos`, as the ssim printers do,
and returns the position after; a version that is not valid, or bytes that
do not fit, write nothing and return `pos` (`amc` appends to a growing
`ByteAry`). `Decode` reads from the start of the span; it checks that the
span holds the whole encoding before it writes anything (`amc` decodes field
by field and may stop half way), and returns `false` when it does not.
-/

namespace Amcc.Gen.Kafka

open CSubset Amcc.Gen

/-- One field on the wire: its C name, its type, the versions it is in
(`lo`, and `hi` when it has an upper bound). -/
structure Kf where
  c : Ident
  ty : ScalarTy
  lo : Nat
  hi : Option Nat
  deriving Repr, Inhabited, DecidableEq

/-- A ctype with `dmmeta.ckafka`: its struct, its valid versions, its
fields on the wire. -/
structure Kc where
  name : Ident
  lo : Nat
  hi : Option Nat
  fs : List Kf
  deriving Repr, Inhabited, DecidableEq

/-- Bytes on the wire. -/
def wd : ScalarTy → Nat
  | .u8 => 1 | .bool => 1 | .u32 => 4 | .u64 => 8

/-- Is version `v` in `lo … hi`. -/
def inV (lo : Nat) (hi : Option Nat) (v : Nat) : Bool :=
  decide (lo ≤ v) && match hi with
    | none => true
    | some h => decide (v ≤ h)

/-- The functions handle the ctype: versions fit a `u32`, field names are
distinct, every field fits the line. Decided per schema. -/
def Kc.ok (k : Kc) : Bool :=
  k.lo < 4294967296 && (k.hi.all (· < 4294967296)) &&
    k.fs.all (fun f => f.lo < 4294967296 && f.hi.all (· < 4294967296)) &&
    (k.fs.map (·.c)).Nodup && k.fs.length * 8 < 1024

def Kc.Valid (k : Kc) : Prop := k.ok = true

instance (k : Kc) : Decidable k.Valid := by unfold Kc.Valid; infer_instance

/-! ## The functions -/

variable (k : Kc)

def Kc.fn (op : String) : Ident := s!"{k.name}_{op}"

/-- `lo <= version && version <= hi` -/
def verE (lo : Nat) (hi : Option Nat) : Expr :=
  match lo, hi with
  | 0, none => bl true
  | 0, some h => le (rv "version") (u32l h)
  | lo, none => le (u32l lo) (rv "version")
  | lo, some h => land (le (u32l lo) (rv "version")) (le (rv "version") (u32l h))

/-- `_n += wd` when the version has the field. -/
def sizeS (f : Kf) : Stmt := when (verE f.lo f.hi) [set (lv "_n") (add (rv "_n") (u32l (wd f.ty)))]

/-- `_n`: the number of bytes of the version's encoding. -/
def sizeSS : List Stmt := k.fs.map sizeS

/-- Byte `j` (from the least significant) of the field. -/
def byteE (f : Kf) (j : Nat) : Expr :=
  match f.ty with
  | .u8 => rf "row" f.c
  | .bool => .cast .u8 (rf "row" f.c)
  | .u32 => .cast .u8 (.bin .div (rf "row" f.c) (u32l (256 ^ j)))
  | .u64 => .cast .u8 (.bin .div (rf "row" f.c) (u64l (256 ^ j)))

/-- `(*out)[_p] = e; _p = _p + 1;` -/
def putB (e : Expr) : List Stmt :=
  [set (.idx (.deref "out") (.var "_p")) e, set (lv "_p") (add (rv "_p") (u32l 1))]

/-- A field's bytes, most significant first, when the version has it. -/
def encF (f : Kf) : Stmt :=
  when (verE f.lo f.hi) ((List.range (wd f.ty)).reverse.flatMap (fun j => putB (byteE f j)))

/-- `uint32_t C_KafkaEncode(C *row, uint8_t (*out)[1024], uint32_t pos,
uint32_t version)` -/
def encodeDef : FunDef :=
  { name := k.fn "KafkaEncode"
  , params := [("row", ptrT k.name), ("out", Amcc.Gen.SsimLib.lineTy), ("pos", .scalar .u32), ("version", .scalar .u32)]
  , ret := some (.scalar .u32), locals := [u32L "_n", u32L "_p"]
  , body := blk ([when (lnot (verE k.lo k.hi)) [ret (rv "pos")]] ++ sizeSS k ++
      [ when (lor (lt (u32l Amcc.Gen.SsimLib.lineLen) (rv "pos"))
          (lt (sub (u32l Amcc.Gen.SsimLib.lineLen) (rv "pos")) (rv "_n"))) [ret (rv "pos")]
      , set (lv "_p") (rv "pos") ] ++ k.fs.map encF ++ [ret (rv "_p")]) }

/-- `_w = _w * 256 + s.p[_i]; _i = _i + 1;` -/
def getB : List Stmt :=
  [ set (lv "_w") (add (.bin .mul (rv "_w") (u64l 256)) (.cast .u64 (.spanAt (rv "s") (rv "_i"))))
  , set (lv "_i") (add (rv "_i") (u32l 1)) ]

/-- A field read big-endian, when the version has it. -/
def decF (f : Kf) : Stmt :=
  when (verE f.lo f.hi) ([set (lv "_w") (u64l 0)] ++ (List.range (wd f.ty)).flatMap (fun _ => getB) ++
    [set (fx "row" f.c) (.cast f.ty (rv "_w"))])

/-- `bool C_KafkaDecode(C *row, amcc_span s, uint32_t version)` -/
def decodeDef : FunDef :=
  { name := k.fn "KafkaDecode"
  , params := [("row", ptrT k.name), ("s", .span), ("version", .scalar .u32)]
  , ret := some (.scalar .bool), locals := [u32L "_n", u32L "_i", u64L "_w"]
  , body := blk ([when (lnot (verE k.lo k.hi)) [ret (bl false)]] ++ sizeSS k ++
      [when (lt (.spanLen (rv "s")) (rv "_n")) [ret (bl false)]] ++ k.fs.map decF ++ [ret (bl true)]) }

def defs : List FunDef := [encodeDef k, decodeDef k]

/-! ## The schema side -/

open Dmmeta (Db)

/-- A version range as `amc` reads it (`FirstVer`, `LastVer`): `""` is every
version, `"N"` and `"N+"` from `N`, `"N-M"` from `N` to `M`. -/
def readVers (s : String) : Except String (Nat × Option Nat) :=
  if s.isEmpty then .ok (0, none) else
  match s.splitOn "-" with
  | [a] =>
    let a := if a.endsWith "+" then a.dropRight 1 else a
    match a.toNat? with
    | some n => .ok (n, none)
    | none => .error s!"versions {s}: expected N, N+ or N-M"
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some n, some m => .ok (n, some m)
    | _, _ => .error s!"versions {s}: expected N, N+ or N-M"
  | _ => .error s!"versions {s}: expected N, N+ or N-M"

/-- Every `ckafka` ctype, resolved. -/
def resolve (d : Db) : Except String (List Kc) := do
  for r in d.fkafkas do
    if !d.ckafkas.any (·.ctype == r.ctype) then
      throw s!"dmmeta.fkafka {r.ctype}.{r.field}: {r.ctype} has no dmmeta.ckafka"
  d.ckafkas.mapM fun r => do
    let loc := s!"dmmeta.ckafka {r.ctype}"
    let c ← match d.find? r.ctype with
      | some c => pure c
      | none => throw s!"{loc}: ctype is not declared"
    if r.kind == "response" then
      throw s!"{loc}: kind:response (its decoder writes request_api_version) is not generated"
    if !r.flexible.isEmpty then
      throw s!"{loc}: flexible_versions (tagged fields, compact encodings) are not generated"
    let (lo, hi) ← readVers r.valid
    let fs ← (d.fkafkas.filter (·.ctype == r.ctype)).mapM fun kf => do
      let floc := s!"dmmeta.fkafka {kf.ctype}.{kf.field}"
      if !kf.nullable.isEmpty || !kf.tagged.isEmpty then
        throw s!"{floc}: nullable and tagged versions are not generated"
      let t ← match Dmmeta.scalarField d kf.ctype kf.field with
        | some t => pure t
        | none => throw s!"{floc}: only a u8, bool, u32, u64 or i64 Val is on the wire this round"
      let (flo, fhi) ← readVers kf.versions
      pure (kf.field, ({ c := Dmmeta.mangle kf.field, ty := t, lo := flo, hi := fhi } : Kf))
    -- declaration order
    let fs' := c.fields.filterMap (fun f => (fs.find? (·.1 == f.name)).map (·.2))
    let k : Kc := { name := Dmmeta.mangle r.ctype, lo, hi, fs := fs' }
    if !k.ok then throw s!"{loc}: too many fields, or a version past 2^32"
    pure k

end Amcc.Gen.Kafka
