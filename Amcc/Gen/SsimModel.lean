import Amcc.Templates.Ssim

/-!
# A row as one ssim line: the model (card `ssim-read`)

The abstract row is one value per readable field, in field order (`Val`):
numbers in `Nat`, signed values in `Int`, strings as bytes. `readLine` and
`printLine` are what the generated `C_ReadStrptrMaybe` and `C_Print` compute,
step for step (the same scans, the same order, the same first failure);
the requirement properties below are about them as functions on abstract
rows, stated without the scans: the round trip, the rejections and the
state they leave, field-order independence, defaults.
-/

namespace Amcc.Gen.SsimModel

open Templates.Ssim (Kind Fld)
open Amcc.Gen.SsimLib (isWs isSafe findP decStr i64Str strOut)
open Amcc.Gen.SpanLib (parseU64 parseI64 findByte toInt64)

/-- A field's abstract value. -/
inductive Val where
  | num (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | str (s : List UInt8)
  deriving DecidableEq, Repr, Inhabited

abbrev Row := List Val

/-- A field's default, the value of a newly constructed row. -/
def dflt : Kind → Val
  | .u8 | .u32 | .u64 => .num 0
  | .i64 => .int 0
  | .bool => .bool false
  | .str _ => .str []
  | .tail _ => .str []
  | .fixed n => .str (List.replicate n 0)

def dflts (fs : List Fld) : Row := fs.map (fun f => dflt f.kind)

/-! ## Reading -/

/-- A number below `2^64` that must also be at most `lim`. -/
def readNum (lim : Nat) (w : List UInt8) : Option Val :=
  match parseU64 w with
  | some v => if v.toNat ≤ lim then some (.num v.toNat) else none
  | none => none

/-- What a field reader accepts, and the value it stores. -/
def readVal : Kind → List UInt8 → Option Val
  | .u8, w => readNum 255 w
  | .u32, w => readNum 4294967295 w
  | .u64, w => readNum 18446744073709551615 w
  | .i64, w => (parseI64 w).map (fun v => .int (toInt64 v))
  | .bool, w =>
    if w = [89] ∨ w = [49] then some (.bool true)
    else if w = [78] ∨ w = [48] then some (.bool false) else none
  | .str n, w =>
    if w.length ≤ n ∧ findP (fun c => !isSafe c) w = w.length then some (.str w) else none
  -- card `ssim-arrays`: a tail reads as a string of its capacity
  | .tail n, w =>
    if w.length ≤ n ∧ findP (fun c => !isSafe c) w = w.length then some (.str w) else none
  -- card `ssim-arrays`: a fixed byte array reads zero-padded to its size
  | .fixed n, w =>
    if w.length ≤ n ∧ findP (fun c => !isSafe c) w = w.length
    then some (.str (w ++ List.replicate (n - w.length) 0)) else none

/-- The value after the first `:`, with `""` and `''` read as empty. -/
def unquote (v : List UInt8) : List UInt8 :=
  if v = [34, 34] ∨ v = [39, 39] then [] else v

/-- One attribute token `name:value`: `none` without a `:`, for an unknown
name, or for a value the field rejects. -/
def readAttr (fs : List Fld) (r : Row) (tok : List UInt8) : Option Row :=
  let c := findByte 58 tok
  if c = tok.length then none else
  match fs.findIdx? (fun f => f.name == tok.take c) with
  | none => none
  | some i => match fs[i]? with
    | none => none
    | some f => (readVal f.kind (unquote (tok.drop (c + 1)))).map (r.set i)

/-- The attributes in order, stopping at the first that fails: whether all
were read, and the row reached. -/
def readAttrs (fs : List Fld) : Row → List (List UInt8) → Bool × Row
  | r, [] => (true, r)
  | r, a :: as => match readAttr fs r a with
    | none => (false, r)
    | some r' => readAttrs fs r' as

/-- Drop leading whitespace. -/
def dropWs (w : List UInt8) : List UInt8 := w.drop (findP (fun c => !isWs c) w)

/-- The token loop, `k` rounds: whitespace-separated tokens. -/
def tokF : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | k + 1, w =>
    let t := dropWs w
    if t = [] then [] else t.take (findP isWs t) :: tokF k (t.drop (findP isWs t))

/-- **What `C_ReadStrptrMaybe` computes**: the tag, then the attributes from
the defaults. A wrong tag leaves the row as it was. -/
def readLine (tag : List UInt8) (fs : List Fld) (line : List UInt8) (r : Row) : Bool × Row :=
  let t := dropWs line
  let j := findP isWs t
  if t.take j = tag then
    let rest := t.drop j
    readAttrs fs (dflts fs) (tokF rest.length rest)
  else (false, r)

/-! ## Printing -/

/-- A signed value as its two's complement word. -/
def wordOfInt (i : Int) : UInt64 :=
  if 0 ≤ i then UInt64.ofNat i.toNat else 0 - UInt64.ofNat (-i).toNat

/-- A value as `amc` prints it, unquoted. -/
def printVal : Val → List UInt8
  | .num n => decStr n
  | .int i => i64Str (wordOfInt i)
  | .bool b => if b then [89] else [78]
  | .str w => strOut w

/-- A string the printer refuses: a byte `amc` would quote. -/
def unsafeVal : Val → Bool
  | .str w => w.any (fun c => !isSafe c)
  | _ => false

/-- **What `C_Print` computes**: `none` (it returns `0`) when a string has a
byte `amc` would quote; else the tag and `  name:value` per field. -/
def printLine (tag : List UInt8) (fs : List Fld) (r : Row) : Option (List UInt8) :=
  if r.any unsafeVal then none
  else some (tag ++ (fs.zip r).flatMap (fun (f, v) => [32, 32] ++ f.name ++ [58] ++ printVal v))

/-! ## Valid rows -/

/-- A value of the field's kind, within its width: what the row's memory
can hold and the printer can print. -/
def ValidV : Kind → Val → Prop
  | .u8, .num n => n < 2 ^ 8
  | .u32, .num n => n < 2 ^ 32
  | .u64, .num n => n < 2 ^ 64
  | .i64, .int i => -2 ^ 63 ≤ i ∧ i < 2 ^ 63
  | .bool, .bool _ => True
  | .str n, .str w => w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true
  | .tail n, .str w => w.length ≤ n ∧ ∀ c ∈ w, isSafe c = true
  | .fixed n, .str w => w.length = n ∧ ∀ c ∈ w, isSafe c = true
  | _, _ => False

/-- A valid row of format `fs`. -/
def Valid (fs : List Fld) (r : Row) : Prop :=
  r.length = fs.length ∧ ∀ p ∈ fs.zip r, ValidV p.1.kind p.2

/-- A format a line can carry: the tag and the names are nonempty, hold no
whitespace and no `:`, and the names are distinct. -/
structure FmtOk (tag : List UInt8) (fs : List Fld) : Prop where
  tag_ne : tag ≠ []
  tag_ws : ∀ c ∈ tag, isWs c = false
  name_ne : ∀ f ∈ fs, f.name ≠ []
  name_ws : ∀ f ∈ fs, ∀ c ∈ f.name, isWs c = false ∧ c ≠ 58
  nodup : (fs.map Fld.name).Nodup

/-! ## Examples -/

private def b (s : String) : List UInt8 := s.toUTF8.toList

private def exFs : List Fld :=
  [⟨b "id", "id", .u32⟩, ⟨b "sym", "sym", .str 4⟩, ⟨b "off", "off", .i64⟩, ⟨b "on", "on", .bool⟩]

#guard readLine (b "S") exFs (b "  S  id:7 sym:AB  off:-3 on:Y ") [] =
  (true, [.num 7, .str (b "AB"), .int (-3), .bool true])
#guard readLine (b "S") exFs (b "S on:Y id:7") [] = (true, [.num 7, .str [], .int 0, .bool true])
#guard readLine (b "S") exFs (b "S id:4294967296 on:Y") [] = (false, dflts exFs)
#guard readLine (b "S") exFs (b "S on:Y id:x7") [] = (false, [.num 0, .str [], .int 0, .bool true])
#guard readLine (b "S") exFs (b "S on:Y nope:1") [] = (false, [.num 0, .str [], .int 0, .bool true])
#guard readLine (b "S") exFs (b "S sym:ABCDE") [] = (false, dflts exFs)
#guard readLine (b "S") exFs (b "S sym:\"\"") [] = (true, dflts exFs)
#guard readLine (b "S") exFs (b "T id:1") [.num 9] = (false, [.num 9])
#guard printLine (b "S") exFs [.num 7, .str [], .int (-3), .bool false] =
  some (b "S  id:7  sym:\"\"  off:-3  on:N")
#guard printLine (b "S") exFs [.num 7, .str (b "a b"), .int (-3), .bool false] = none

-- card `ssim-arrays`: a `Varlen` tail is a string field of its capacity
private def exTail : List Fld := [⟨b "id", "id", .u32⟩, ⟨b "text", "text", .tail 5⟩]

#guard readLine (b "M") exTail (b "M id:1 text:hello") [] = (true, [.num 1, .str (b "hello")])
#guard readLine (b "M") exTail (b "M text:toolong id:1") [] = (false, dflts exTail)
#guard readLine (b "M") exTail (b "M text:\"\"") [] = (true, dflts exTail)
#guard printLine (b "M") exTail [.num 1, .str []] = some (b "M  id:1  text:\"\"")
#guard printLine (b "M") exTail [.num 1, .str (b "a\"b")] = none

-- a fixed byte array of 3: zero-padded on reading, printed whole
private def exFixed : List Fld := [⟨b "code", "code", .fixed 3⟩]

#guard readLine (b "C") exFixed (b "C code:ab") [] = (true, [.str [97, 98, 0]])
#guard readLine (b "C") exFixed (b "C code:abcd") [] = (false, dflts exFixed)
#guard printLine (b "C") exFixed [.str (b "xyz")] = some (b "C  code:xyz")
#guard printLine (b "C") exFixed [.str [97, 98, 0]] = none

end Amcc.Gen.SsimModel
