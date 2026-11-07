import Amcc.Dmmeta
import Amcc.Templates.Layout
import Amcc.CSubset.Calls

/-!
# AMCC — `Fbuf`, a byte buffer for streaming input and output

Card `fbuf`. `amc`'s `Fbuf` is a heap array with a window `[start, end)` of
valid bytes, a current message (`msglen`, `msgvalid`) and an end-of-input
flag, read from or written to a file descriptor. AMCC stores the buffer
inline, `max` bytes, and emits the functions that only move the window and
the bytes; the file-descriptor ones are out of the C subset (card §1).

```c
uint8_t  f_elems[max]; uint32_t f_start, f_end, f_msglen; bool f_eof, f_msgvalid;

void      C_f_Init(C *row);                    // empty, no message, not eof
uint32_t  C_f_Max(void);                       // max
uint32_t  C_f_N(C *row);                       // end - start
void      C_f_RemoveAll(C *row);               // empty, no message
void      C_f_Shift(C *row);                   // valid bytes to the front (internal)
void      C_f_SkipBytes(C *row, uint32_t n);   // drop min(n, N) bytes
void      C_f_SkipMsg(C *row);                 // drop the message (and its '\n')
bool      C_f_WriteAll(C *row, amcc_span s);   // append s if it fits
// input buffers:
void      C_f_ScanMsg(C *row);                 // find the message (internal)
bool      C_f_GetMsg(C *row);                  // is there a message
amcc_span C_f_Msg(C *row);                     // the message (empty if none)
```
-/

namespace Templates
namespace Fbuf

open CSubset

/-- `dmmeta.fbuftype`, the two generated: a message is all the bytes
(`Bytebuf`), or a line up to a `'\n'` (`Linebuf`). -/
inductive Kind where
  | bytebuf
  | linebuf
  deriving DecidableEq, Repr, Inhabited

/-- The bytes `SkipMsg` drops past the message: the delimiter of a line. -/
def Kind.delim : Kind → Nat
  | .bytebuf => 0
  | .linebuf => 1

structure Names where
  elems : Ident
  start : Ident
  stop  : Ident
  msglen : Ident
  eof   : Ident
  msgvalid : Ident
  init  : Ident
  max   : Ident
  size  : Ident
  removeAll : Ident
  shift : Ident
  skipBytes : Ident
  skipMsg : Ident
  writeAll : Ident
  scanMsg : Ident
  getMsg : Ident
  msg : Ident
  deriving Repr, Inhabited, DecidableEq

def names (owner fld : Ident) : Names where
  elems := fld ++ "_elems"
  start := fld ++ "_start"
  stop  := fld ++ "_end"
  msglen := fld ++ "_msglen"
  eof   := fld ++ "_eof"
  msgvalid := fld ++ "_msgvalid"
  init  := owner ++ "_" ++ fld ++ "_Init"
  max   := owner ++ "_" ++ fld ++ "_Max"
  size  := owner ++ "_" ++ fld ++ "_N"
  removeAll := owner ++ "_" ++ fld ++ "_RemoveAll"
  shift := owner ++ "_" ++ fld ++ "_Shift"
  skipBytes := owner ++ "_" ++ fld ++ "_SkipBytes"
  skipMsg := owner ++ "_" ++ fld ++ "_SkipMsg"
  writeAll := owner ++ "_" ++ fld ++ "_WriteAll"
  scanMsg := owner ++ "_" ++ fld ++ "_ScanMsg"
  getMsg := owner ++ "_" ++ fld ++ "_GetMsg"
  msg := owner ++ "_" ++ fld ++ "_Msg"

/-- The generated state's field names, for the collision check. -/
def stateNames (nm : Names) : List Ident :=
  [nm.elems, nm.start, nm.stop, nm.msglen, nm.eof, nm.msgvalid]

def parRow : Ident := "row"
def parS   : Ident := "s"
def parN   : Ident := "n"
def tmpN   : Ident := "_n"
def tmpI   : Ident := "_i"
def tmpJ   : Ident := "_j"
def tmpS   : Ident := "_s"
def tmpA   : Ident := "_a"
def tmpK   : Ident := "_k"
def tmpE   : Ident := "_e"
def tmpM   : Ident := "_m"

def rowFld (x : Ident) : LVal := .fld (.deref parRow) x
def rdf (x : Ident) : Expr := .rd (rowFld x)
def rdv (x : Ident) : Expr := .rd (.var x)
def u32l (n : Nat) : Expr := .lit (.u32 (UInt32.ofNat n))
def rowP (owner : Ident) : Ident × ValTy := (parRow, .ptr (.strct owner))

/-- The state the template adds to the owning struct. -/
def ownerFields (nm : Names) (cap : Nat) : List (Ident × Ty) :=
  [ (nm.elems, .arr (.scalar .u8) cap), (nm.start, .scalar .u32), (nm.stop, .scalar .u32)
  , (nm.msglen, .scalar .u32), (nm.eof, .scalar .bool), (nm.msgvalid, .scalar .bool) ]

/-- `Init`: empty, no message, not at end of input. -/
def initDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.init
  params := [rowP owner]
  ret    := none
  locals := []
  body   := Stmt.block [
    .assign (rowFld nm.start) (u32l 0), .assign (rowFld nm.stop) (u32l 0),
    .assign (rowFld nm.msglen) (u32l 0), .assign (rowFld nm.eof) (.lit (.bool false)),
    .assign (rowFld nm.msgvalid) (.lit (.bool false))]

/-- `Max`: the capacity. -/
def maxDef (nm : Names) (cap : Nat) : FunDef where
  name   := nm.max
  params := []
  ret    := some (.scalar .u32)
  locals := []
  body   := .ret (some (u32l cap))

/-- `N`: `end - start`. -/
def sizeDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.size
  params := [rowP owner]
  ret    := some (.scalar .u32)
  locals := []
  body   := .ret (some (.bin .sub (rdf nm.stop) (rdf nm.start)))

/-- `RemoveAll`: empty, no message. -/
def removeAllDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.removeAll
  params := [rowP owner]
  ret    := none
  locals := []
  body   := Stmt.block [
    .assign (rowFld nm.start) (u32l 0), .assign (rowFld nm.stop) (u32l 0),
    .assign (rowFld nm.msgvalid) (.lit (.bool false))]

/-- ```c
void C_f_Shift(C *row) {
  _s = row->f_start; _n = row->f_end - _s;
  for (_i = 0; _i < _n; ++_i) { row->f_elems[_i] = amcc_span_of(row->f_elems, _s, _n).p[_i]; }
  row->f_end = _n; row->f_start = 0u;
}
```
`amc`'s `memmove` to the front, as a forward loop: round `i` reads byte
`start + i ≥ i`, which no earlier round wrote. The read is through a span
over the valid bytes, so it is bounds-checked as a span read. -/
def shiftDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.shift
  params := [rowP owner]
  ret    := none
  locals := [LocalDef.zeroed tmpS .u32, LocalDef.zeroed tmpN .u32, LocalDef.zeroed tmpI .u32]
  body   := Stmt.block [
    .assign (.var tmpS) (rdf nm.start),
    .assign (.var tmpN) (.bin .sub (rdf nm.stop) (rdv tmpS)),
    .forN tmpI (.var tmpN) (Stmt.block [
      .assign (.idx (rowFld nm.elems) (.var tmpI))
        (.spanAt (.spanOf (rowFld nm.elems) (rdv tmpS) (rdv tmpN)) (rdv tmpI))]),
    .assign (rowFld nm.stop) (rdv tmpN),
    .assign (rowFld nm.start) (u32l 0)]

/-- ```c
void C_f_SkipBytes(C *row, uint32_t n) {
  _a = row->f_end - row->f_start; _k = (_a < n) ? _a : n;
  row->f_start = row->f_start + _k; row->f_msgvalid = false;
}
``` -/
def skipBytesDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.skipBytes
  params := [rowP owner, (parN, .scalar .u32)]
  ret    := none
  locals := [LocalDef.zeroed tmpA .u32, LocalDef.zeroed tmpK .u32]
  body   := Stmt.block [
    .assign (.var tmpA) (.bin .sub (rdf nm.stop) (rdf nm.start)),
    .assign (.var tmpK) (.cond (.bin .lt (rdv tmpA) (rdv parN)) (rdv tmpA) (rdv parN)),
    .assign (rowFld nm.start) (.bin .add (rdf nm.start) (rdv tmpK)),
    .assign (rowFld nm.msgvalid) (.lit (.bool false))]

/-- ```c
void C_f_SkipMsg(C *row) {
  if (row->f_msgvalid) {
    row->f_start = row->f_start + row->f_msglen (+ 1u for a Linebuf);
    row->f_msgvalid = false; row->f_msglen = 0u;
  }
}
``` -/
def skipMsgDef (nm : Names) (owner : Ident) (k : Kind) : FunDef where
  name   := nm.skipMsg
  params := [rowP owner]
  ret    := none
  locals := []
  body   := .cond (rdf nm.msgvalid)
    (Stmt.block [
      .assign (rowFld nm.start) (match k with
        | .bytebuf => .bin .add (rdf nm.start) (rdf nm.msglen)
        | .linebuf => .bin .add (.bin .add (rdf nm.start) (rdf nm.msglen)) (u32l 1)),
      .assign (rowFld nm.msgvalid) (.lit (.bool false)),
      .assign (rowFld nm.msglen) (u32l 0)])
    .skip

/-- ```c
bool C_f_WriteAll(C *row, amcc_span s) {
  _n = (s).n;
  if ((max - row->f_end) < _n) { C_f_Shift(row); }
  _e = row->f_end;
  if ((max - _e) < _n) { return false; }
  for (_i = 0; _i < _n; ++_i) { _j = _e + _i; row->f_elems[_j] = (s).p[_i]; }
  row->f_end = _e + _n;
  return true;
}
```
`amc`'s `tfunc_Fbuf_WriteAll` without the zero-copy `write` of an fd
buffer; the fit tests subtract from `max`, so a long span cannot wrap. -/
def writeAllDef (nm : Names) (owner : Ident) (cap : Nat) : FunDef where
  name   := nm.writeAll
  params := [rowP owner, (parS, .span)]
  ret    := some (.scalar .bool)
  locals := [LocalDef.zeroed tmpN .u32, LocalDef.zeroed tmpE .u32,
             LocalDef.zeroed tmpI .u32, LocalDef.zeroed tmpJ .u32]
  body   := Stmt.block [
    .assign (.var tmpN) (.spanLen (rdv parS)),
    .cond (.bin .lt (.bin .sub (u32l cap) (rdf nm.stop)) (rdv tmpN))
      (.call none nm.shift [rdv parRow]) .skip,
    .assign (.var tmpE) (rdf nm.stop),
    .cond (.bin .lt (.bin .sub (u32l cap) (rdv tmpE)) (rdv tmpN))
      (.ret (some (.lit (.bool false)))) .skip,
    .forN tmpI (.var tmpN) (Stmt.block [
      .assign (.var tmpJ) (.bin .add (rdv tmpE) (rdv tmpI)),
      .assign (.idx (rowFld nm.elems) (.var tmpJ)) (.spanAt (rdv parS) (rdv tmpI))]),
    .assign (rowFld nm.stop) (.bin .add (rdv tmpE) (rdv tmpN)),
    .ret (some (.lit (.bool true)))]

/-- The library function a `Linebuf`'s `ScanMsg` calls (`Gen/SpanLib.lean`). -/
def findByteFn : Ident := "span_find_byte"

/-- ```c
// Bytebuf
void C_f_ScanMsg(C *row) {
  _a = row->f_end - row->f_start; row->f_msglen = _a; row->f_msgvalid = (0u < _a);
}
// Linebuf
void C_f_ScanMsg(C *row) {
  _a = row->f_end - row->f_start;
  _m = span_find_byte(amcc_span_of(row->f_elems, row->f_start, _a), 10);
  row->f_msglen = _m; row->f_msgvalid = (_m < _a);
  if (!(_m < _a)) { if (max <= _a) { row->f_eof = true; } }
}
``` -/
def scanMsgDef (nm : Names) (owner : Ident) (k : Kind) (cap : Nat) : FunDef where
  name   := nm.scanMsg
  params := [rowP owner]
  ret    := none
  locals := match k with
    | .bytebuf => [LocalDef.zeroed tmpA .u32]
    | .linebuf => [LocalDef.zeroed tmpA .u32, LocalDef.zeroed tmpM .u32]
  body   := match k with
    | .bytebuf => Stmt.block [
        .assign (.var tmpA) (.bin .sub (rdf nm.stop) (rdf nm.start)),
        .assign (rowFld nm.msglen) (rdv tmpA),
        .assign (rowFld nm.msgvalid) (.bin .lt (u32l 0) (rdv tmpA))]
    | .linebuf => Stmt.block [
        .assign (.var tmpA) (.bin .sub (rdf nm.stop) (rdf nm.start)),
        .call (some tmpM) findByteFn
          [.spanOf (rowFld nm.elems) (rdf nm.start) (rdv tmpA), .lit (.u8 10)],
        .assign (rowFld nm.msglen) (rdv tmpM),
        .assign (rowFld nm.msgvalid) (.bin .lt (rdv tmpM) (rdv tmpA)),
        .cond (.bin .lt (rdv tmpM) (rdv tmpA)) .skip
          (.cond (.bin .le (u32l cap) (rdv tmpA)) (.assign (rowFld nm.eof) (.lit (.bool true))) .skip)]

/-- ```c
bool C_f_GetMsg(C *row) { if (!row->f_msgvalid) { C_f_ScanMsg(row); } return row->f_msgvalid; }
``` -/
def getMsgDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.getMsg
  params := [rowP owner]
  ret    := some (.scalar .bool)
  locals := []
  body   := Stmt.block [
    .cond (.un .lnot (rdf nm.msgvalid)) (.call none nm.scanMsg [rdv parRow]) .skip,
    .ret (some (rdf nm.msgvalid))]

/-- ```c
amcc_span C_f_Msg(C *row) {
  return amcc_span_of(row->f_elems, row->f_start, row->f_msgvalid ? row->f_msglen : 0u);
}
``` -/
def msgDef (nm : Names) (owner : Ident) : FunDef where
  name   := nm.msg
  params := [rowP owner]
  ret    := some .span
  locals := []
  body   := .ret (some (.spanOf (rowFld nm.elems) (rdf nm.start)
    (.cond (rdf nm.msgvalid) (rdf nm.msglen) (u32l 0))))

/-- The functions for one field, callees first. -/
def defsFor (nm : Names) (owner : Ident) (k : Kind) (cap : Nat) (input : Bool) : List FunDef :=
  [ initDef nm owner, maxDef nm cap, sizeDef nm owner, removeAllDef nm owner, shiftDef nm owner,
    skipBytesDef nm owner, skipMsgDef nm owner k, writeAllDef nm owner cap ] ++
  (if input then [scanMsgDef nm owner k cap, getMsgDef nm owner, msgDef nm owner] else [])

/-! ## The schema side -/

/-- `amc`'s `fbufdir`: the field name up to its first `_` (`.RR_LL`). -/
def isInput (fld : String) : Bool := (fld.splitOn "_").head! == "in"

def kindOf? : String → Option Kind
  | "Bytebuf" => some .bytebuf
  | "Linebuf" => some .linebuf
  | _ => none

/-- A field's buffer, resolved: its kind, capacity, and whether it is an
input buffer; or why it is not generated. -/
def resolve (d : Dmmeta.Db) (owner : Dmmeta.Ident) (f : Dmmeta.Field) :
    Except String (Kind × Nat × Bool) := do
  let loc := s!"{owner}.{f.name}"
  if f.arg != "u8" && f.arg != "char" then
    throw s!"{loc}: Fbuf of {f.arg}: only u8 or char buffers are generated"
  let (cap, ty) ← match d.fbuf? owner f.name with
    | some r => pure r
    | none => throw s!"{loc}: Fbuf without dmmeta.fbuf"
  let k ← match kindOf? ty with
    | some k => pure k
    | none => throw s!"{loc}: fbuftype {ty} is not generated (Bytebuf, Linebuf)"
  let nm := names (Dmmeta.mangle owner) (Dmmeta.mangle f.name)
  let declared := match d.find? owner with
    | some c => c.fields.map (fun (g : Dmmeta.Field) => Dmmeta.mangle g.name)
    | none => []
  match (stateNames nm).find? declared.contains with
  | some g => throw s!"{loc}: field {g} collides with the buffer's state"
  | none => pure (k, cap, isInput f.name)

namespace Examples

/-- checked by: `lake build` -/
example : CSubset.Wf.check
    { structs := [{ name := "conn", fields := [("id", .scalar .u64)] ++
                      ownerFields (names "conn" "in") 32 }]
      globals := []
      funs := defsFor (names "conn" "in") "conn" .bytebuf 32 true } = [] := rfl

end Examples

end Fbuf
end Templates
