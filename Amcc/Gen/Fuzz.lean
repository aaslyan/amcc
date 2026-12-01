import Amcc.Gen.Schema
import Amcc.CSubset.Eval

/-!
# The differential test: random operations, the semantics against the C

`amcc --fuzz <spec> <seed> <n> <dir>` draws `n` random operations on the
generated API, runs each in the CSubset semantics (`callFun`), and keeps the
ones that are defined: an operation the semantics rejects — a subscript out
of range, a null dereference, a use after free, a bad free — is undefined in
C, so it is dropped and the state is left as it was. It writes the kept
operations (`ops.txt`), what the semantics answered for each
(`expected.txt`), and a C driver (`<stem>_driver.c`) that replays the same
operations against the compiled code and prints its answers in the same
form. `scripts/fuzz.sh` compiles and diffs.

An operation is a call of a public generated function, a write of a schema
field of a live row (`set`), or a read (`get`). Pointers are handles,
numbered in the order they are first returned; when the semantics frees a
handle's block the operations file says so (`kill`), so that the driver does
not match a new allocation that C placed at a reused address with the dead
handle.

Two restrictions keep the operations inside the API's contract, so that an
index stays a well-formed structure and every walk ends: the internal
helpers of a tree or a heap are not called directly, and an index reached
through a `via` up-pointer is changed only through `XrefMaybe`/`Unxref`,
whose `via` is written only while the row is not in that index.
-/

namespace Amcc.Gen.Fuzz

open CSubset

inductive Arg where
  | num (n : Nat)
  | h (k : Nat)
  | null
  /-- A span of `off … off + len - 1` of the byte array field `f` of handle
  `h` (card `smallstr-strptr`). -/
  | span (k : Nat) (f : Ident) (off len : Nat)
  /-- card `t5a`: the address of the byte array field `f` of handle `h`, as a
  line `uint8_t (*out)[N]` (`Fconst.ToCstr`, `Print`). -/
  | bytes (k : Nat) (f : Ident)
  deriving Repr, Inhabited

inductive Op where
  | call (f : Ident) (args : List Arg)
  | set (s : Ident) (h : Nat) (f : Ident) (a : Arg)
  | get (s : Ident) (h : Nat) (f : Ident)
  | kill (h : Nat)
  /-- card `cursors`: a whole walk of the cursor `<pre>` (`Reset`, then
  `ValidQ`, `Access`, `Next` until `ValidQ` is false) on a fresh zero cursor,
  answered by the rows visited. -/
  | walk (pre : Ident) (args : List Arg)
  deriving Repr, Inhabited

def Arg.render : Arg → String
  | .num n => toString n
  | .h k => s!"h{k}"
  | .null => "null"
  | .span k f o n => s!"@{k}.{f}.{o}.{n}"
  | .bytes k f => s!"&{k}.{f}"   -- card `t5a`

def Op.render : Op → String
  | .call f as => " ".intercalate (["call", f] ++ as.map Arg.render)
  | .set s h f a => s!"set {s} h{h} {f} {a.render}"
  | .get s h f => s!"get {s} h{h} {f}"
  | .kill h => s!"kill h{h}"
  | .walk pre as => " ".intercalate (["walk", pre] ++ as.map Arg.render)

structure Handle where
  v : Value
  s : Ident
  deriving Inhabited

structure St where
  m : Mem
  hs : Array Handle := #[]
  live : Array Bool := #[]
  /-- Rows a pool's `Delete` took back and no call has handed out since
  (card `thash-strkey`: not to be put in a string hash). -/
  freed : List Value := []

/-- The handle a pointer value is, registering it when new. `none` for a
pointer into a freed block: its value is indeterminate in C (the address may
already hold a new allocation), so an operation that hands one back is not
comparable and is dropped like any other undefined one. -/
def St.handle (st : St) (v : Value) (s : Ident) : Option (St × String) :=
  match v with
  | .null => some (st, "null")
  | .ptr ⟨.blk b, _⟩ =>
    if (st.m.hp.get? b).isNone then none else register st v s
  | _ => register st v s
where
  register (st : St) (v : Value) (s : Ident) : Option (St × String) :=
    match (List.range st.hs.size).reverse.find? (fun i => st.live[i]! && st.hs[i]!.v == v) with
    | some i => some (st, s!"h{i}")
    | none => some ({ st with hs := st.hs.push ⟨v, s⟩, live := st.live.push true }, s!"h{st.hs.size}")

def renderScalar : Value → String
  | .u8 n => toString n.toNat
  | .u32 n => toString n.toNat
  | .u64 n => toString n.toNat
  | .bool b => if b then "1" else "0"
  | _ => "?"

/-- The bytes of the `u8` array at `P`. -/
def bytesAt (m : Mem) (P : Path) : Option (List UInt8) :=
  match readMem m P with
  | some (.arr vs) => vs.mapM (fun v => match v with | .u8 b => some b | _ => none)
  | _ => none

/-- A span, as its length and bytes, read when printed (as the C reads it). -/
def spanText (m : Mem) : Value → Option String
  | .span P o n => (bytesAt m P).map (fun bs =>
      s!"span {n}:" ++ ",".intercalate (((bs.drop o).take n).map (fun b => toString b.toNat)))
  | _ => none

/-- A result, by the type the function declares. -/
def St.result (st : St) : Option ValTy → Option Value → Option (St × String)
  | none, _ => some (st, "ok")
  | some .span, some v => (spanText st.m v).map (fun t => (st, t))
  | some (.ptr (.strct s)), some v => st.handle v s
  -- card `tier3-last`: `Getary`'s element array is a handle of its own kind
  | some (.ptr (.arr (.strct s) _)), some v => st.handle v ("[]" ++ s)
  -- card `varlen`: `Addr`'s element pointer is a handle, as the C's `put_ptr`
  | some (.ptr _), some v => st.handle v ""
  | some _, some v => some (st, renderScalar v)
  | some _, none => none

def litVal : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

def St.argVal (st : St) : ValTy → Arg → Option Value
  | .scalar t, .num n => some (litVal t n)
  | .ptr _, .null => some .null
  | .ptr _, .h k => if st.live[k]! then some st.hs[k]!.v else none
  | .span, .span k f o n =>
    if k < st.hs.size && st.live[k]! then
      match st.hs[k]!.v with
      | .ptr P =>
        let Q : Path := { P with steps := P.steps ++ [.fld f] }
        match bytesAt st.m Q with
        | some bs => if o + n ≤ bs.length then some (.span Q o n) else none
        | none => none
      | _ => none
    else none
  -- card `t5a`: a row's byte array as a line
  | .ptr (.arr (.scalar .u8) n), .bytes k f =>
    if k < st.hs.size && st.live[k]! then
      match st.hs[k]!.v with
      | .ptr P =>
        let Q : Path := { P with steps := P.steps ++ [.fld f] }
        match bytesAt st.m Q with
        | some bs => if bs.length == n then some (.ptr Q) else none
        | none => none
      | _ => none
    else none
  | _, _ => none

/-- Mark the handles whose block the memory no longer holds. -/
def St.kills (st : St) : St × List Op :=
  (List.range st.hs.size).foldl (fun (st, ks) i =>
    if st.live[i]! then
      match st.hs[i]!.v with
      | .ptr ⟨.blk b, _⟩ =>
        if (st.m.hp.get? b).isNone then ({ st with live := st.live.set! i false }, ks ++ [.kill i])
        else (st, ks)
      | _ => (st, ks)
    else (st, ks)) (st, [])

def fieldTy? (p : Program) (s f : Ident) : Option Ty := do
  let sd ← p.structs.find? (fun d => d.name == s)
  (sd.fields.find? (fun x => x.1 == f)).map Prod.snd

/-- The allocator that answers request `k` (from 0, counting grants and
refusals in the history) with `ds[k]`, and with `dflt` past the end: the
C driver's own decisions, replayed. -/
def logAlloc (ds : Array Bool) (dflt : Bool) : Alloc :=
  ⟨fun h _ =>
    let k := h.countP (fun e => match e with | .free _ => false | _ => true)
    ds.getD k dflt⟩

/-- How many requests a history holds. -/
def requests (h : List AllocEv) : Nat :=
  h.countP (fun e => match e with | .free _ => false | _ => true)

/-! ## The requirement oracle for the string copies (card `smallstr-strptr`)

After `SetStrptr(row, s)` the row's string is `s.take N`; after
`AddStrptr(row, s)` it is `(v ++ s).take N`. Computed on Lean lists from the
memory before and after the call, not from the emitted code: a mismatch is
answered `requirement`, which the C (answering `ok`) never matches. The span
is read before the call, so a source in the row's own array is checked
against its bytes as they were. -/

/-- The field a `<owner>_<f>_<op>` function is about. -/
def fieldOf (owner fname op : String) : String :=
  let cs := fname.toList.drop (owner.length + 1)
  String.ofList (cs.take (cs.length - (op.length + 1)))

/-- The `rpascal` string of field `f` of the row at `P`, and its capacity. -/
def strAt (m : Mem) (P : Path) (f : Ident) : Option (List UInt8 × Nat) := do
  let a ← bytesAt m { P with steps := P.steps ++ [.fld f] }
  match readMem m { P with steps := P.steps ++ [.fld ("n_" ++ f)] } with
  | some (.u8 k) => some (a.take k.toNat, a.length - 1)
  | _ => none

/-- Does a call of `fd` from `m` to `m'` meet the requirement? `true` for
every function but the two copies. -/
def strptrOracle (fd : FunDef) (m m' : Mem) (vs : List Value) : Bool :=
  let isSet := endsWith fd.name "_SetStrptr"
  let isAdd := endsWith fd.name "_AddStrptr"
  -- card `t5a`: `Fconst`'s `SetStrptr(row, s, dflt)` is not a string copy
  if !(isSet || isAdd) || fd.params.length == 3 then true
  else
    match fd.params, vs with
    | [(_, .ptr (.strct owner)), _], [.ptr P, .span Q o n] =>
      let f := fieldOf owner fd.name (if isSet then "SetStrptr" else "AddStrptr")
      match strAt m P f, strAt m' P f, bytesAt m Q with
      | some (v, cap), some (v', _), some src =>
        let sb := (src.drop o).take n
        -- `AddStrptr` from its own array straddling the count is left
        -- unspecified (`amc`'s `memcpy` with overlap; card §9)
        let own := Q == { P with steps := P.steps ++ [.fld f] }
        if isAdd && own && !(o + n ≤ v.length || v.length ≤ o) then true
        else v' == (if isSet then sb.take cap else (v ++ sb).take cap)
      | _, _, _ => false
    | _, _ => false
where
  endsWith (a b : String) : Bool := a.endsWith b

/-! ## The requirement oracle for a `Varlen` tail (card `varlen`)

After `ReadStrptrMaybe(row, s)` on a tail of capacity `K` (its array's
length): the result is `|s| ≤ K`, and the tail is `s` when it is, the old
tail when it is not. On Lean lists, from the memory before and after. -/

/-- The tail of field `f` of the row at `P`, and its capacity. -/
def tailAt (m : Mem) (P : Path) (f : Ident) : Option (List UInt8 × Nat) := do
  let a ← bytesAt m { P with steps := P.steps ++ [.fld f] }
  match readMem m { P with steps := P.steps ++ [.fld ("n_" ++ f)] } with
  | some (.u32 k) => some (a.take k.toNat, a.length)
  | _ => none

def varlenOracle (fd : FunDef) (m m' : Mem) (vs : List Value) (r : Option Value) : Bool :=
  if !(fd.name.endsWith "_ReadStrptrMaybe") then true
  else
    match fd.params, vs with
    | [(_, .ptr (.strct owner)), (_, .span)], [.ptr P, .span Q o n] =>
      let f := fieldOf owner fd.name "ReadStrptrMaybe"
      match tailAt m P f, tailAt m' P f, bytesAt m Q with
      | some (v, cap), some (v', _), some src =>
        let sb := (src.drop o).take n
        let ok := decide (sb.length ≤ cap)
        r == some (.bool ok) && v' == (if ok then sb else v)
      -- not a tail (a `cfmt` field reader): not this oracle's
      | none, _, _ => true
      | _, _, _ => false
    | _, _ => true

/-! ## The requirement oracle for a byte buffer (card `fbuf`)

`WriteAll(row, s)` returns whether the valid bytes and `s` fit in the
capacity, and then the valid bytes are the old ones and `s`; else they are
unchanged (a source in the buffer's own array is not specified, and not
checked). `GetMsg(row)` returns whether there was a message, or the bytes
hold one now: any byte for a `Bytebuf`, a `'\n'` for a `Linebuf`. -/

/-- A buffer `f` of the row at `P`: its valid bytes, capacity, `msgvalid`. -/
def fbufAt (m : Mem) (P : Path) (f : Ident) : Option (List UInt8 × Nat × Bool) := do
  let at_ (x : String) : Path := { P with steps := P.steps ++ [.fld (f ++ x)] }
  let a ← bytesAt m (at_ "_elems")
  match readMem m (at_ "_start"), readMem m (at_ "_end"), readMem m (at_ "_msgvalid") with
  | some (.u32 s), some (.u32 e), some (.bool mv) =>
    some (((a.drop s.toNat).take (e.toNat - s.toNat)), a.length, mv)
  | _, _, _ => none

def fbufOracle (p : Program) (fd : FunDef) (m m' : Mem) (vs : List Value) (r : Option Value) : Bool :=
  if fd.name.endsWith "_WriteAll" then
    match fd.params, vs with
    | [(_, .ptr (.strct owner)), (_, .span)], [.ptr P, .span Q o n] =>
      let f := fieldOf owner fd.name "WriteAll"
      match fbufAt m P f, fbufAt m' P f, bytesAt m Q with
      | some (w, cap, _), some (w', _, _), some src =>
        if Q == { P with steps := P.steps ++ [.fld (f ++ "_elems")] } then true
        else
          let sb := (src.drop o).take n
          let ok := decide (w.length + sb.length ≤ cap)
          r == some (.bool ok) && w' == (if ok then w ++ sb else w)
      | _, _, _ => false
    | _, _ => true
  else if fd.name.endsWith "_GetMsg" then
    match fd.params, vs with
    | [(_, .ptr (.strct owner))], [.ptr P] =>
      let f := fieldOf owner fd.name "GetMsg"
      let line := (p.funs.find? (fun g => g.name == s!"{owner}_{f}_ScanMsg")).any
        (fun g => g.locals.length == 2)
      match fbufAt m P f with
      | some (w, _, mv) => r == some (.bool (mv || (if line then w.contains 10 else !w.isEmpty)))
      | none => false
    | _, _ => true
  else true

/-! ## The requirement oracle for a string-keyed `Thash` (card `thash-strkey`)

For a hash under the root keyed by an `rpascal` field: `Find(s)` returns
`NULL` exactly when no row in the hash (its flag set) has the key bytes `s`,
and otherwise a row in the hash whose key bytes are `s`; `InsertMaybe(q)` of
a row not in returns `false` exactly when another row in has `q`'s key bytes.
The rows are the live handles of the element, keys compared as Lean lists;
the hash is not consulted. A mismatch is answered `requirement`. -/

/-- One string-keyed hash under the root: its `Find` and `InsertMaybe`, the
element, the key field, the membership flag. -/
structure StrHash where
  find : Ident
  ins : Ident
  elem : Ident
  key : Ident
  flag : Ident
  deriving Inhabited

def strHashes (d0 : Dmmeta.Db) : List StrHash :=
  let d := d0.layoutSorted.withBuiltins
  (indexedFields d).filterMap (fun ix =>
    if ix.field.reftype != .Thash || ix.ctx.glob.isNone then none
    else (Dmmeta.thashStrKey? d ix.ownerName ix.field.name).map (fun (x, _) =>
      { find := ix.ctx.fn "Find", ins := ix.ctx.fn "InsertMaybe", elem := ix.ctx.elem,
        key := Dmmeta.mangle x, flag := memberFlag ix }))

/-- Does a call meet the string hash's requirement? `true` for every other function. -/
def strHashOracle (sh : List StrHash) (st : St) (fd : FunDef) (m' : Mem) (vs : List Value)
    (r : Option Value) : Bool :=
  let flagOf (m : Mem) (P : Path) (h : StrHash) : Bool :=
    readMem m { P with steps := P.steps ++ [.fld h.flag] } == some (.bool true)
  let keyOf (m : Mem) (P : Path) (h : StrHash) : Option (List UInt8) := (strAt m P h.key).map (·.1)
  let rowsIn (h : StrHash) : List Path := (List.range st.hs.size).filterMap (fun i =>
    if st.live[i]! && st.hs[i]!.s == h.elem then
      match st.hs[i]!.v with
      | .ptr P => if flagOf st.m P h then some P else none
      | _ => none
    else none)
  match sh.find? (fun h => h.find == fd.name), sh.find? (fun h => h.ins == fd.name) with
  | some h, _ =>
    match vs, r with
    | [.span Q o n], some w =>
      match bytesAt st.m Q with
      | none => true
      | some src =>
        let s := (src.drop o).take n
        match w with
        | .null => (rowsIn h).all (fun P => keyOf st.m P h != some s)
        | .ptr P => flagOf st.m P h && keyOf st.m P h == some s
        | _ => false
    | _, _ => true
  | none, some h =>
    match vs, r with
    | [.ptr q], some (.bool w) =>
      if flagOf st.m q h then true
      else
        let dup := (rowsIn h).any (fun P => P != q && keyOf st.m P h == keyOf st.m q h)
        w == !dup && (!w || flagOf m' q h)
    | _, _ => true
  | none, none => true

/-- A call that would change the key of a row in a string hash, free it, or
put a freed row in: outside the hash's contract (`amc`'s too), so not drawn. -/
def keyWrite (sh : List StrHash) (st : St) (fd : FunDef) (vs : List Value) : Bool :=
  sh.any (fun h => (["Init", "Add", "SetStrptr", "AddStrptr"].any (fun op => fd.name == s!"{h.elem}_{h.key}_{op}") ||
      -- a pool's `Delete` of a row still in the hash (no `xref` takes it out)
      (fd.name.endsWith "_Delete" && fd.params.any (·.2 == .ptr (.strct h.elem)))) &&
    match vs with
    | .ptr P :: _ => readMem st.m { P with steps := P.steps ++ [.fld h.flag] } == some (.bool true)
    | _ => false) ||
  -- a freed row put in a string hash, directly or by its `XrefMaybe`: the
  -- next `Alloc` would clear its flag
  sh.any (fun h => (fd.name == h.ins || fd.name == s!"{h.elem}_XrefMaybe") && vs.any (fun v => st.freed.contains v))

/-- card `cascdel`: the rows a `Cascdel` may have given back, over-approximated
by every live row of its element (the struct its index's `Remove` takes). -/
def cascFreed (p : Program) (st : St) (fd : FunDef) : List Value :=
  match p.funs.find? (fun g => g.name == fd.name.dropRight 7 ++ "Remove") with
  | some g =>
    match g.params.getLast? with
    | some (_, .ptr (.strct e)) => (List.range st.hs.size).filterMap (fun i =>
        if st.live[i]! && st.hs[i]!.s == e then some st.hs[i]!.v else none)
    | _ => []
  | none => []

/-- card `cursors`: the walk of cursor `pre` at `cp`, at most `k` steps (a
walk that does not end is undefined here, and dropped): the rows `Access`
hands back, as handles. -/
def walkLoop (p : Program) (pre : Ident) (cp : Value) (ety : Option ValTy) :
    Nat → Mem → St → List String → Option (St × List String)
  | 0, _, _, _ => none
  | k + 1, m, st, acc =>
    match callFun p m (pre ++ "_ValidQ") [cp] with
    | .ok (_, some (.bool false)) => some ({ st with m := m }, acc)
    | .ok (_, some (.bool true)) =>
      match callFun p m (pre ++ "_Access") [cp] with
      | .ok (_, r) =>
        match ({ st with m := m } : St).result ety r with
        | some (st', h) =>
          match callFun p m (pre ++ "_Next") [cp] with
          | .ok (m', _) => walkLoop p pre cp ety k m' st' (acc ++ [h])
          | .error _ => none
        | none => none
      | .error _ => none
    | _ => none

/-- card `tier3-last`: the count of the `Tary` whose block is `v` (a live
row's or the root's `<f>_elems`, its `<f>_n`). -/
def spanCount (p : Program) (st : St) (v : Value) : Option Nat :=
  (List.range st.hs.size).findSome? fun i =>
    if !st.live[i]! then none else
    match st.hs[i]!.v, p.structs.find? (fun d => d.name == st.hs[i]!.s) with
    | .ptr P, some sd => sd.fields.findSome? fun (x, _) =>
        if x.endsWith "_elems" && readMem st.m { P with steps := P.steps ++ [.fld x] } == some v then
          match readMem st.m { P with steps := P.steps ++ [.fld (x.dropRight 6 ++ "_n")] } with
          | some (.u32 n) => some n.toNat
          | _ => none
        else none
    | _, _ => none

/-- card `tier3-last`: an element-span call copies at most the source's
count (past it the C reads uninitialised memory); a `NULL` source only with
none. -/
def spanOk (p : Program) (st : St) (fd : FunDef) (vs : List Value) : Bool :=
  if !(fd.name.endsWith "_Addary" || fd.name.endsWith "_Insary" || fd.name.endsWith "_Setary2") then true
  else
    let arg : Ident → Option Value := fun x => (fd.params.zip vs).find? (fun ((y, _), _) => y == x) |>.map (·.2)
    match arg "rhs", arg "n_elems" with
    | some .null, some (.u32 n) => n == 0
    | some v, some (.u32 n) => match spanCount p st v with
      | some k => n.toNat ≤ k
      | none => false
    | _, _ => false

/-- card `t5c`: `Swap`/`Rotleft` of a sorted `Ptrary` take indices below its
`N` (their precondition); one past it is inside the block but past the rows,
where C and the semantics may hold different stale pointers, so it is not
drawn. -/
def idxOk (p : Program) (st : St) (fd : FunDef) (vs : List Value) : Bool :=
  let k := if fd.name.endsWith "_Swap" then 2 else if fd.name.endsWith "_Rotleft" then 3 else 0
  if k == 0 then true else
  let base := fd.name.dropRight (if k == 2 then 5 else 8)
  let pars := vs.take (vs.length - k)
  match p.funs.find? (fun d => d.name == base ++ "_N") with
  | none => true
  | some _ =>
    match callFun p st.m (base ++ "_N") pars with
    | .ok (_, some (.u32 n)) => (vs.drop (vs.length - k)).all (fun v => match v with
        | .u32 i => i.toNat < n.toNat
        | _ => false)
    | _ => false

/-- Run one operation. `none` when the semantics rejects it. A trap is not a
rejection — it is the program stopping, which C does too — so it comes back
as the answer `trap k`, and the caller ends the sequence there. -/
def run (p : Program) (st : St) (sh : List StrHash := []) : Op → Option (St × String)
  | .call f as => do
    let fd ← p.funs.find? (fun d => d.name == f)
    if fd.params.length != as.length then none
    let vs ← (fd.params.zip as).mapM (fun (pt, a) => st.argVal pt.2 a)
    if keyWrite sh st fd vs then none
    if !spanOk p st fd vs then none   -- card `tier3-last`
    if !idxOk p st fd vs then none   -- card `t5c`
    match callFun p st.m f vs with
    | .ok (m', r) =>
      let freed := match r with
        | some v => st.freed.filter (· != v)
        | none => if fd.name.endsWith "_Delete" then vs.take 1 ++ st.freed
            else if fd.name.endsWith "_Cascdel" then cascFreed p st fd ++ st.freed   -- card `cascdel`
            else st.freed
      if !strptrOracle fd st.m m' vs || !strHashOracle sh st fd m' vs r
          || !varlenOracle fd st.m m' vs r || !fbufOracle p fd st.m m' vs r then
        some ({ st with m := m', freed }, "requirement")
      else ({ st with m := m', freed } : St).result fd.ret r
    -- card `thash-rest`: `FindX` of a key no row has is `amc`'s exception
    -- path; drawn, it would end every sequence early, so it is not drawn
    -- card `tary-rest`: a position past the end is a precondition (`amc`
    -- exits), not drawn
    -- (card `cascdel`: and so is `GetOrCreate`'s refusal, another unique key taken)
    | .error (.trap k) =>
      if fd.name.endsWith "_FindX" && k == Thash.trapKey then none
      else if fd.name.endsWith "_GetOrCreate" && k == Cascdel.trapCreate then none
      else if k == Tary.trapBadIndex && (fd.name.endsWith "_AllocNAt" || fd.name.endsWith "_AllocAt") then none
      -- card `tier3-last`: a position past the end, or a copy from the array itself
      else if (k == Tary.trapBadIndex || k == Tary.trapAlias) && fd.name.endsWith "_Insary" then none
      else if k == Tary.trapAlias && (fd.name.endsWith "_Addary" || fd.name.endsWith "_Setary2") then none
      else some (st, s!"trap {k}")
    | .error _ => none
  | .set s h f a => do
    let ty ← fieldTy? p s f
    let vt : ValTy ← match ty with
      | .scalar t => some (.scalar t)
      | .ptr t => some (.ptr t)
      | _ => none
    let v ← st.argVal vt a
    let .ptr path := st.hs[h]!.v | none
    if !st.live[h]! then none
    let σ ← (st.m.toStore []).writePath { path with steps := path.steps ++ [.fld f] } v
    some ({ st with m := σ.toMem }, "ok")
  | .get s h f => do
    let ty ← fieldTy? p s f
    let .ptr path := st.hs[h]!.v | none
    if !st.live[h]! then none
    let v ← (st.m.toStore []).readPath { path with steps := path.steps ++ [.fld f] }
    match ty with
    | .ptr (.strct t) => st.handle v t
    | _ => some (st, renderScalar v)
  | .kill _ => some (st, "")
  -- card `cursors`
  | .walk pre as => do
    let rs ← p.funs.find? (fun d => d.name == pre ++ "_Reset")
    if rs.params.length != as.length + 1 then none
    let vs ← (rs.params.drop 1 |>.zip as).mapM (fun (pt, a) => st.argVal pt.2 a)
    let z ← Env.get? (zeroTable p.structs) pre
    let b := st.m.next
    let cp : Value := .ptr ⟨.blk b, []⟩
    let m0 : Mem := { st.m with hp := (b, z) :: st.m.hp, next := b + 1 }
    let (m1, _) ← (callFun p m0 (pre ++ "_Reset") (cp :: vs)).toOption
    let ety : Option ValTy := ((p.funs.find? (fun d => d.name == pre ++ "_Access")).bind (·.ret))
    let (st', hs) ← walkLoop p pre cp ety 100000 m1 st []
    some (st', " ".intercalate ("walk" :: hs))

/-! ## Drawing operations -/

/-- A 64-bit linear congruential generator (Knuth's MMIX constants). -/
def lcg (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

structure Rng where
  x : UInt64

def Rng.next (r : Rng) (n : Nat) : Rng × Nat :=
  let x := lcg r.x
  ({ x }, if n == 0 then 0 else (x >>> 33).toNat % n)

/-- Helpers callers do not call directly. -/
def helperOps : List String :=
  ["Connect", "Disconnect", "UpdateDepth", "TallerChild", "Turn", "Rebalance", "Propagate",
   "FirstImpl", "LastImpl", "InsertImpl", "Upheap", "Downheap",
   "RotateLeft", "RotateRight", "InsertFixup", "Place", "Transplant", "RemoveFixup", "TreeRemove",
   "LowerBound", "RemoveImpl"]

def endsWithOp (f op : String) : Bool := f.endsWith ("_" ++ op)

/-- What the fuzzer knows of the schema. -/
structure Info where
  funs : List FunDef
  /-- Schema fields per struct, settable. -/
  fields : List (Ident × List (Ident × Ty))
  /-- `(element, via field, membership flags of the indexes using it)`. -/
  vias : List (Ident × Ident × List Ident)
  /-- Byte array fields `(struct, field, length)`: what a span argument is
  drawn over. -/
  bytes : List (Ident × Ident × Nat) := []
  /-- A string hash's `InsertMaybe` and `Remove`, drawn more often (card
  `thash-strkey`). -/
  often : List Ident := []
  /-- A string hash's `Find`, its element and key field: half its spans are
  a row's key. -/
  skeys : List (Ident × Ident × Ident) := []
  /-- The root struct, when some drawn function takes a pointer to it (a
  per-row function of a root-owned `Varlen` or `Fbuf`): handle 0 is then the
  root global, on both sides (cards `varlen`, `fbuf`). -/
  root : Option Ident := none
  /-- card `cursors`: each cursor's prefix `<Owner>_<f>_<k>` and the types of
  `Reset`'s arguments after the cursor (the owner, or none under the root). -/
  curs : List (Ident × List ValTy × Ident) := []
  /-- card `t5a`: a constant field's name readers and the lengths worth
  drawing (its names', a few digits): their spans are drawn near the start
  of a line, where `ToCstr` and `Print` write. -/
  fspans : List (Ident × List Nat) := []

/-- card `cursors`: the cursors of a program: a `<pre>_Reset` whose first
parameter points at the struct `<pre>`. -/
def cursorsOf (p : Program) : List (Ident × List ValTy × Ident) :=
  p.funs.filterMap (fun fd =>
    if !fd.name.endsWith "_Reset" then none else
    let pre := fd.name.dropRight 6
    let et := match (p.funs.find? (fun g => g.name == pre ++ "_Access")).bind (·.ret) with
      | some (.ptr (.strct u)) => u
      | _ => ""
    match fd.params with
    | (_, .ptr (.strct s)) :: ps => if s == pre then some (pre, ps.map (·.2), et) else none
    | _ => none)

/-- card `cursors`: a function of a cursor (it takes the cursor first). -/
def cursFun (cs : List (Ident × List ValTy × Ident)) (fd : FunDef) : Bool :=
  -- a `Thash` cursor's internal `Scan` too
  cs.any (fun c => fd.name == c.1 ++ "_Scan") ||
  match fd.params with
  | (_, .ptr (.strct s)) :: _ => cs.any (·.1 == s)
  | _ => false

def info (d0 : Dmmeta.Db) (p : Program) : Info :=
  let d := d0.layoutSorted.withBuiltins
  let ixs := indexedFields d
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let viaIx : List XrefIx := xrefs.flatMap (·.2) |>.filter (fun x => x.via.isSome)
  let guarded : List String := viaIx.flatMap (fun x =>
    (["Insert", "Remove", "RemoveFirst", "InsertMaybe"]
      -- card `bheap-rest`: what inserts into a heap
      ++ ["Reheap", "Set", "SetIfBetter"]).map x.ix.ctx.fn)
  -- card `ptrary-rest`: a heap-like `Ptrary`'s `RemoveLast` too
  let guarded := guarded ++ viaIx.map (fun x => x.ix.ctx.fn "RemoveLast")
  -- card `inlary-rest`: a counted `Inlary` (the one with a `rowid_Get`) fills
  -- in a few operations, and its trapping `Alloc` would then end the run;
  -- `AllocMaybe`'s `NULL` is the path drawn
  let fullTraps : List String := p.funs.filterMap (fun fd =>
    if endsWithOp fd.name "rowid_Get" then some (fd.name.dropRight 9 ++ "Alloc") else none)
  { funs := p.funs.filter (fun fd => !helperOps.any (endsWithOp fd.name) && !guarded.contains fd.name &&
      !fullTraps.contains fd.name && !cursFun (cursorsOf p) fd)
  , fields := d.ctypes.filterMap (fun c =>
      if c.scalar.isSome then none
      else
        let fs := c.fields.filterMap (fun f =>
          if f.reftype == .Val || f.reftype == .Pkey || f.reftype == .Upptr then
            -- a struct-valued field (a `Val` of a ctype) is not set as a whole
            match fieldTy? p (Dmmeta.mangle c.name) (Dmmeta.mangle f.name) with
            | some (.scalar t) => some (Dmmeta.mangle f.name, .scalar t)
            | some (.ptr t) => some (Dmmeta.mangle f.name, .ptr t)
            | _ => none
          else none)
        if fs.isEmpty then none else some (Dmmeta.mangle c.name, fs))
  , vias := viaIx.filterMap (fun x => x.via.map (fun v => (x.ix.ctx.elem, v, [memberFlag x.ix])))
  , often := (strHashes d0).flatMap (fun h => [h.ins, h.find, h.find.dropRight 4 ++ "Remove"])
  , skeys := (strHashes d0).map (fun h => (h.find, h.elem, h.key))
  , root := d.root.bind (fun r =>
      let R := Dmmeta.mangle r
      if p.funs.any (fun fd => fd.params.any (·.2 == .ptr (.strct R))) then some R else none)
  , bytes := p.structs.flatMap (fun sd => sd.fields.filterMap (fun (f, t) =>
      match t with
      | .arr (.scalar .u8) k => some (sd.name, f, k)
      | _ => none))
  , curs := cursorsOf p
  , fspans := (fconstFields d).flatMap (fun fc =>
      let ls := (fc.cs.map (·.1.length) ++ [1, 2, 3]).eraseDups
      [fc.fn "SetStrptrMaybe", fc.fn "SetStrptr", Templates.Ssim.fieldReadName fc.owner fc.asFld].map (·, ls)) }

def weight (faults : Bool) (f : String) : Nat :=
  -- with faults injected, a pool's trapping `Alloc` ends the run at its first
  -- refusal; `AllocMaybe`'s `NULL` is the path worth exercising
  if endsWithOp f "Alloc" then (if faults then 0 else 8)
  else if endsWithOp f "AllocMaybe" then 8
  else if f.endsWith "_XrefMaybe" then 12
  else if endsWithOp f "Find" || endsWithOp f "qFind" then 3
  -- the string copies and `Getary`: a few rows' strings, often changed
  else if endsWithOp f "SetStrptr" || endsWithOp f "AddStrptr" || endsWithOp f "Getary" then 8
  -- card `varlen`: the tail's setter
  else if endsWithOp f "ReadStrptrMaybe" then 8
  -- card `tier3-last`: the element-span copies (often refused: a count past the source's)
  else if endsWithOp f "Addary" || endsWithOp f "Insary" || endsWithOp f "Setary2" then 8
  -- card `fbuf`: writes and messages, often
  else if endsWithOp f "WriteAll" || endsWithOp f "GetMsg" || endsWithOp f "SkipMsg" then 8
  else 1

/-- Live handles of struct `s`. -/
def St.ofStruct (st : St) (s : Ident) : List Nat :=
  (List.range st.hs.size).filter (fun i => st.live[i]! && st.hs[i]!.s == s)

def drawNum (r : Rng) : Rng × Nat :=
  let (r, k) := r.next 10
  if k == 0 then r.next 200 else if k < 4 then r.next 2 else r.next 24

def drawArg (st : St) (r : Rng) : ValTy → Rng × Arg
  | .scalar .bool => let (r, n) := r.next 2; (r, .num n)
  | .scalar _ => let (r, n) := drawNum r; (r, .num n)
  | .ptr (.strct s) =>
    let hs := st.ofStruct s
    let (r, z) := r.next 12
    if z == 0 || hs.isEmpty then (r, .null)
    else let (r, k) := r.next hs.length; (r, .h hs[k]!)
  -- card `tier3-last`: an element array `Getary` handed out
  | .ptr (.arr (.strct s) _) =>
    let hs := st.ofStruct ("[]" ++ s)
    let (r, z) := r.next 12
    if z == 0 || hs.isEmpty then (r, .null)
    else let (r, k) := r.next hs.length; (r, .h hs[k]!)
  | _ => (r, .null)

/-- A span argument: over a byte array of a live row, in bounds; one in five
the row's string as `Getary` gives it, one in five the whole array (longer
than the capacity: the clip), one in five from 0. -/
def drawSpan (inf : Info) (st : St) (r : Rng) : Rng × Arg :=
  let cands := inf.bytes.flatMap (fun (s, f, k) => (st.ofStruct s).map (fun h => (h, f, k)))
  if cands.isEmpty then (r, .null)
  else
    let (r, i) := r.next cands.length
    let (h, f, k) := cands[i]!
    let cnt : Nat := match st.hs[h]!.v with
      | .ptr P => match readMem st.m { P with steps := P.steps ++ [.fld ("n_" ++ f)] } with
        | some (.u8 c) => min c.toNat k
        -- card `varlen`: a tail's count is a `u32`
        | some (.u32 c) => min c.toNat k
        | _ => 0
      | _ => 0
    let (r, z) := r.next 5
    if z == 0 then (r, .span h f 0 cnt)
    else if z == 1 then (r, .span h f 0 k)
    else if z == 2 then let (r, n) := r.next (k + 1); (r, .span h f 0 n)
    else
      let (r, o) := r.next (k + 1)
      let (r, n) := r.next (k - o + 1)
      (r, .span h f o n)

/-- card `t5a`: a line argument: a live row's byte array of the line's length. -/
def drawBytes (inf : Info) (st : St) (r : Rng) (n : Nat) : Rng × Arg :=
  let cands := inf.bytes.flatMap (fun (s, f, k) => if k == n then (st.ofStruct s).map (fun h => (h, f)) else [])
  if cands.isEmpty then (r, .null)
  else
    let (r, i) := r.next cands.length
    let (h, f) := cands[i]!
    (r, .bytes h f)

/-- A line parameter, `uint8_t (*)[n]`. -/
def lineLen? : ValTy → Option Nat
  | .ptr (.arr (.scalar .u8) n) => some n
  | _ => none

def pickWeighted (faults : Bool) (r : Rng) (fs : List FunDef) (often : List Ident := []) : Rng × Option FunDef :=
  let w := fun f => if often.contains f then 6 else weight faults f
  let total := fs.foldl (fun a f => a + w f.name) 0
  let (r, k) := r.next total
  let rec go : List FunDef → Nat → Option FunDef
    | [], _ => none
    | f :: fs, k => if k < w f.name then some f else go fs (k - w f.name)
  (r, go fs k)

/-- Is writing field `f` of handle `h` allowed: not a `via` of an index the
row is in. -/
def viaFree (inf : Info) (st : St) (s : Ident) (h : Nat) (f : Ident) : Bool :=
  match inf.vias.filter (fun v => v.1 == s && v.2.1 == f) with
  | [] => true
  | vs => match st.hs[h]!.v with
    | .ptr path => vs.all (fun v => v.2.2.all (fun flag =>
        (st.m.toStore []).readPath { path with steps := path.steps ++ [.fld flag] } == some (.bool false)))
    | _ => false

def drawOp (faults : Bool) (inf : Info) (st : St) (r : Rng) : Rng × Option Op :=
  let (r, kind) := r.next 100
  -- card `cursors`: one draw in twenty walks a cursor
  if kind < 5 && !inf.curs.isEmpty then
    let (r, k) := r.next inf.curs.length
    let (pre, ts, _) := inf.curs[k]!
    let (r, as) := ts.foldl (fun (r, as) t => let (r, a) := drawArg st r t; (r, as ++ [a])) (r, [])
    (r, some (.walk pre as))
  else if kind < 75 then
    let (r, fd?) := pickWeighted faults r inf.funs inf.often
    match fd? with
    | none => (r, none)
    | some fd =>
      let (r, as) := fd.params.foldl (fun (r, as) (_, t) =>
        let (r, a) := if t == .span then drawSpan inf st r else
          match lineLen? t with   -- card `t5a`
          | some n => drawBytes inf st r n
          | none => drawArg st r t
        (r, as ++ [a])) (r, [])
      -- a string hash's `Find`: half the time, a row's key
      let (r, as) : Rng × List Arg := match inf.skeys.find? (fun x => x.1 == fd.name), as with
        | some (_, e, k), [Arg.span ..] =>
          let hs := st.ofStruct e
          let (r, z) := r.next 2
          if z == 0 || hs.isEmpty then (r, as)
          else
            let (r, i) := r.next hs.length
            let cnt : Nat := match st.hs[hs[i]!]!.v with
              | .ptr P => match readMem st.m { P with steps := P.steps ++ [PathStep.fld ("n_" ++ k)] } with
                | some (.u8 c) => c.toNat
                | _ => 0
              | _ => 0
            (r, [Arg.span hs[i]! k 0 cnt])
        | _, _ => (r, as)
      -- card `t5a`: a name reader's span, two in three near a line's start
      let (r, as) : Rng × List Arg := match inf.fspans.find? (fun x => x.1 == fd.name) with
        | some (_, ls) =>
          let (r, z) := r.next 3
          if z == 0 || ls.isEmpty then (r, as) else
          let (r, o) := r.next 4
          let (r, i) := r.next ls.length
          let own : Option Nat := match as with
            | .h k :: _ => if k < st.hs.size then some k else none
            | _ => none
          (r, as.map (fun a => match a with
            | .span j f _ _ =>
              match own with
              | some k => if j < st.hs.size && st.hs[k]!.s == st.hs[j]!.s then .span k f o ls[i]! else .span j f o ls[i]!
              | none => .span j f o ls[i]!
            | a => a))
        | none => (r, as)
      -- card `t5a`: `ToCstr` and `Print` write two in three into the row's
      -- own line, near its start
      let (r, as) : Rng × List Arg := match as with
        | [.h k, .bytes j f, .num pos] =>
          let (r, z) := r.next 3
          if z == 0 || k ≥ st.hs.size || j ≥ st.hs.size || st.hs[k]!.s != st.hs[j]!.s then (r, as)
          else let (r, o) := r.next 4; (r, [.h k, .bytes k f, .num (if pos < 4 then pos else o)])
        | _ => (r, as)
      -- one copy in three reads the row's own array (aliasing)
      let (r, z) := r.next 3
      let as := match as with
        | [.h k, .span j f o n] =>
          if z == 0 && k < st.hs.size && j < st.hs.size && st.hs[k]!.s == st.hs[j]!.s
          then [.h k, .span k f o n] else as
        | _ => as
      (r, some (.call fd.name as))
  else
    -- up-pointers five times as often: they are what an `XrefMaybe` needs
    let cands := inf.fields.flatMap (fun (s, fs) => (st.ofStruct s).flatMap (fun h => fs.flatMap (fun f =>
      match f.2 with
      | .ptr _ => List.replicate 5 (s, h, f)
      | _ => [(s, h, f)])))
    if cands.isEmpty then (r, none)
    else
      let (r, k) := r.next cands.length
      let (s, h, f, t) := cands[k]!
      if kind < 95 then
        if !viaFree inf st s h f then (r, none)
        else
          let vt : ValTy := match t with | .ptr t => .ptr t | .scalar t => .scalar t | _ => .scalar .u64
          let (r, a) := drawArg st r vt
          (r, some (.set s h f a))
      else (r, some (.get s h f))

/-- The schema's own fields of a struct: `(name, type, is the key)`. -/
def keyFields (d : Dmmeta.Db) (s : Ident) : List Ident :=
  match d.ctypes.find? (fun c => Dmmeta.mangle c.name == s) with
  | some c => c.fields.filterMap (fun f => if f.reftype == .Pkey then some (Dmmeta.mangle f.name) else none)
  | none => []

/-- How an operation is executed: by the semantics alone (`none` when it is
undefined), or also by the compiled code, with an error when the two
disagree. -/
abbrev Exec := St → Op → IO (Except String (Option (St × String)))

/-- The semantics alone, every request granted. -/
def offline (p : Program) (sh : List StrHash := []) : Exec := fun st op =>
  pure (.ok (run p { st with m := { st.m with al := Alloc.always } } sh op))

/-- The fuzzing loop, over an executor. Three steps in four draw one
operation; the fourth runs a scenario, what a client does with a new row:
allocate it from a pool, give its key a fresh value, point its up-pointers at
live parents, set its other fields, and `XrefMaybe` it. Every step is kept
only if the executor accepts it. -/
def fuzzWith (d : Dmmeta.Db) (p : Program) (seed n : Nat) (faults : Bool) (exec : Exec) :
    IO (Except String (List Op × List String)) := do
  let some glb := initGlobals p | return .error "the program has no initial globals"
  let inf := info d p
  let pools := inf.funs.filter (fun fd => endsWithOp fd.name "AllocMaybe")
  let mut st : St := { m := { glb, hp := [], next := 0 } }
  if let some R := inf.root then
    st := { st with hs := #[⟨.ptr ⟨.glob ("g_" ++ R), []⟩, R⟩], live := #[true] }
  let mut r : Rng := { x := seed.toUInt64 * 2654435761 + 1 }
  let mut ops : Array Op := #[]
  let mut outs : Array String := #[]
  let mut fresh : Nat := 1000
  for _ in [0:n] do
    if outs.back?.any (·.startsWith "trap") then break
    let (r1, sc) := r.next 4
    r := r1
    let mut batch : List Op := []
    if sc == 0 && !pools.isEmpty then
      -- a scenario: the allocation first, the rest once its handle is known
      let (r2, k) := r.next pools.length
      r := r2
      batch := [.call pools[k]!.name []]
    else
      let (r2, op?) := drawOp faults inf st r
      r := r2
      batch := op?.toList
    let mut queue := batch
    let mut first := true
    while !queue.isEmpty do
      let op := queue.head!
      queue := queue.tail!
      if outs.back?.any (·.startsWith "trap") then break
      match ← exec st op with
      | .error e => return .error s!"after {outs.size} operations, on `{op.render}`: {e}"
      | .ok none => pure ()
      | .ok (some (st', out)) =>
        let (st'', ks) := st'.kills
        st := st''
        ops := ops.push op
        outs := outs.push out
        for kk in ks do
          ops := ops.push kk
          match ← exec st kk with
          | .error e => return .error e
          | _ => pure ()
        -- the rest of a scenario
        if first && sc == 0 && out.startsWith "h" then
          let h := (out.drop 1).toNat!
          let s := st.hs[h]!.s
          let fs := ((inf.fields.find? (fun x => x.1 == s)).map Prod.snd).getD []
          let mut more : List Op := []
          for (f, t) in fs do
            if (keyFields d s).contains f then
              fresh := fresh + 1
              more := more ++ [.set s h f (.num fresh)]
            else
              let vt : ValTy := match t with | .ptr t => .ptr t | .scalar t => .scalar t | _ => .scalar .u64
              let (r3, a) := drawArg st r vt
              r := r3
              more := more ++ [.set s h f a]
          -- a string key: one to three bytes from `a`–`d`, so keys collide often
          for x in strHashes d do
            if x.elem == s then
              let (r3, k) := r.next 3
              r := r3
              for _ in [0:k + 1] do
                let (r4, b) := r.next 4
                r := r4
                more := more ++ [.call s!"{s}_{x.key}_Add" [.h h, .num (97 + b)]]
          if inf.funs.any (fun fd => fd.name == s!"{s}_XrefMaybe") then
            more := more ++ [.call s!"{s}_XrefMaybe" [.h h]]
          queue := more ++ queue
      first := false
  return .ok (ops.toList, outs.toList)

/-- **The offline fuzzer**: the kept operations and the semantics' answers,
every request granted. -/
def fuzz (d : Dmmeta.Db) (p : Program) (seed n : Nat) : IO (Except String (List Op × List String)) :=
  fuzzWith d p seed n false (offline p (strHashes d))

/-- The live executor: the C driver as a child process. An operation the
semantics finds undefined with every request granted is never sent. A sent
one comes back as the driver's allocator decisions (`#a 1`, `#a 0`) and its
answer; the semantics then runs it again with exactly those decisions, and
the two answers, and the two request counts, must agree. -/
def live (p : Program) (child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit })
    (log : IO.Ref (Array Bool)) (sh : List StrHash := []) : Exec := fun st op => do
  match op with
  | .kill _ =>
    child.stdin.putStrLn op.render
    child.stdin.flush
    return .ok (some (st, ""))
  | _ =>
  let ds ← log.get
  match run p { st with m := { st.m with al := logAlloc ds true } } sh op with
  | none => return .ok none
  | some _ =>
    child.stdin.putStrLn op.render
    child.stdin.flush
    let mut ds := ds
    let mut answer : Option String := none
    while answer.isNone do
      let line := (← child.stdout.getLine).trimRight
      if line.isEmpty then return .error "the C driver stopped answering"
      if line == "#a 1" then ds := ds.push true
      else if line == "#a 0" then ds := ds.push false
      else answer := some line
    log.set ds
    let some c := answer | return .error "no answer"
    match run p { st with m := { st.m with al := logAlloc ds false } } sh op with
    | none => return .error s!"undefined in the semantics under the C allocator's decisions (C answered {c})"
    | some (st', l) =>
      -- a trap carries no memory (`run` hands back the state before the
      -- operation), so its requests are not counted; the answers still are
      if !l.startsWith "trap" && requests st'.m.ah != ds.size then
        return .error s!"the semantics made {requests st'.m.ah} allocation requests, the C {ds.size}"
      if l != c then return .error s!"the semantics answered {l}, the C {c}"
      return .ok (some (st', l))

/-- **The live fuzzer**: drive the compiled driver `drv` (with region-source
faults every `every`-th call, salt `salt`) and compare at every step. -/
def fuzzLive (d : Dmmeta.Db) (p : Program) (seed n every salt : Nat) (drv : String) :
    IO (Except String (List Op × List String)) := do
  let child ← IO.Process.spawn
    { cmd := drv, args := #[toString every, toString salt], stdin := .piped, stdout := .piped, stderr := .inherit }
  let log ← IO.mkRef (#[] : Array Bool)
  let res ← fuzzWith d p seed n (every != 0) (live p child log (strHashes d))
  let (stdin, child) ← child.takeStdin
  let _ := stdin
  let _ ← child.wait
  return res

/-- **Coverage**: how many kept calls each public function got, and which
got none. -/
def coverage (inf : Info) (ops : List Op) : List (Ident × Nat) :=
  inf.funs.map (fun fd => (fd.name, ops.countP (fun o => match o with
    | .call f _ => f == fd.name
    | _ => false)))

/-! ## The C driver -/

def cTy : ValTy → String
  | .scalar .u8 => "uint8_t" | .scalar .u32 => "uint32_t" | .scalar .u64 => "uint64_t"
  | .scalar .bool => "bool"
  | .ptr (.strct s) => s!"struct {s} *"
  | _ => "void *"

def parseArg (i : Nat) : ValTy → String
  | .ptr (.strct s) => s!"(struct {s} *)arg_ptr(tok[{i}])"
  | .span => s!"arg_span(tok[{i}])"
  | .ptr (.arr (.scalar .u8) _) => s!"arg_bytes(tok[{i}])"   -- card `t5a`
  | .ptr (.arr _ _) => s!"arg_ptr(tok[{i}])"   -- card `tier3-last`
  | .scalar .bool => s!"(bool)(strtoull(tok[{i}], NULL, 10) != 0)"
  | t => s!"({cTy t})strtoull(tok[{i}], NULL, 10)"

def printRes (call : String) : Option ValTy → String
  | none => s!"{call}; puts(\"ok\");"
  | some .span => s!"put_span({call});"
  | some (.ptr (.strct u)) => s!"put_ptr({call}, \"{u}\");"
  | some (.ptr (.arr (.strct u) _)) => s!"put_ptr({call}, \"[]{u}\");"   -- card `tier3-last`
  | some (.ptr _) => s!"put_ptr({call}, \"\");"
  | some (.scalar .bool) => s!"printf(\"%d\\n\", (int)({call}));"
  | some _ => s!"printf(\"%llu\\n\", (unsigned long long)({call}));"

def fieldCase (s f : Ident) (t : Ty) : String :=
  let lhs := s!"((struct {s} *)H[k])->{f}"
  let (setv, getp) := match t with
    | .ptr (.strct u) => (s!"(struct {u} *)arg_ptr(tok[4])", s!"put_ptr({lhs}, \"{u}\");")
    | .scalar .bool => ("(bool)(strtoull(tok[4], NULL, 10) != 0)", s!"printf(\"%d\\n\", (int){lhs});")
    | .scalar t => (s!"({cTy (.scalar t)})strtoull(tok[4], NULL, 10)",
                    s!"printf(\"%llu\\n\", (unsigned long long){lhs});")
    | _ => ("0", "puts(\"?\");")
  s!"    if (!strcmp(tok[1], \"{s}\") && !strcmp(tok[3], \"{f}\")) \{ if (set) \{ {lhs} = {setv}; puts(\"ok\"); } else \{ {getp} } continue; }\n"

/-- Span arguments and results, when the program has spans: `@h.f.off.len`
is `amcc_span_of(H[h]->f, off, len)`, and a span prints as its bytes. -/
def spanHelpers (inf : Info) : String :=
  if !inf.funs.any (fun fd => fd.ret == some .span || fd.params.any (·.2 == .span)) then ""
  else
    let cases := String.join (inf.bytes.map (fun (s, f, _) =>
      s!"  if (!strcmp(T[h], \"{s}\") && !strcmp(f, \"{f}\")) " ++
        s!"return amcc_span_of(((struct {s} *)H[h])->{f}, o, n);\n"))
    s!"static amcc_span arg_span(const char *t) \{
  int h = 0; char f[64] = \"\"; unsigned o = 0, n = 0;
  sscanf(t, \"@%d.%63[^.].%u.%u\", &h, f, &o, &n);
{cases}  amcc_span z = \{ NULL, 0 }; return z;
}
static __attribute__((unused)) void put_span(amcc_span s) \{
  printf(\"span %u:\", (unsigned)s.n);
  for (uint32_t i = 0; i < s.n; i++) printf(i ? \",%u\" : \"%u\", (unsigned)s.p[i]);
  printf(\"\\n\");
}
"

/-- card `t5a`: line arguments, when a function takes one: `&h.f` is the
address of `H[h]->f`. -/
def bytesHelper (inf : Info) : String :=
  if !inf.funs.any (fun fd => fd.params.any (fun (_, t) => (lineLen? t).isSome)) then ""
  else
    let cases := String.join (inf.bytes.map (fun (s, f, _) =>
      s!"  if (!strcmp(T[h], \"{s}\") && !strcmp(f, \"{f}\")) return &((struct {s} *)H[h])->{f};\n"))
    s!"static void *arg_bytes(const char *t) \{
  int h = 0; char f[64] = \"\";
  sscanf(t, \"&%d.%63s\", &h, f);
{cases}  return NULL;
}
"

/-- The driver: reads operations on stdin, prints one answer per operation. -/
def driver (stem : String) (inf : Info) : String :=
  let calls := String.join (inf.funs.map (fun fd =>
    let args := ", ".intercalate (fd.params.zipIdx.map (fun ((_, t), i) => parseArg (i + 2) t))
    s!"    if (!strcmp(tok[1], \"{fd.name}\")) \{ {printRes s!"{fd.name}({args})" fd.ret} continue; }\n"))
  let fields := String.join (inf.fields.flatMap (fun (s, fs) => fs.map (fun (f, t) => fieldCase s f t)))
  -- card `cursors`: a walk on a zero cursor, the rows on one line
  let walks := String.join (inf.curs.map (fun (pre, ts, et) =>
    let args := String.join (ts.zipIdx.map (fun (t, i) => ", " ++ parseArg (i + 2) t))
    -- card `t6a`: a `bitcurs` hands back a bit's index, not a row
    let acc := if et.isEmpty then s!"printf(\" %llu\", (unsigned long long){pre}_Access(&c));"
      else s!"printf(\" h%d\", ptr_h({pre}_Access(&c), \"{et}\"));"
    s!"    if (!strcmp(tok[1], \"{pre}\")) \{ struct {pre} c; memset(&c, 0, sizeof c); {pre}_Reset(&c{args}); " ++
      s!"printf(\"walk\"); while ({pre}_ValidQ(&c)) \{ {acc} {pre}_Next(&c); } " ++
      "printf(\"\\n\"); continue; }\n"))
  s!"// Replays amcc --fuzz operations against {stem}_gen.c. Generated by AMCC.
#define AMCC_STATE_IMPL
#include \"amcc_alloc.h\"
#include \"{stem}_gen.h\"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void me_trap(int code) \{ printf(\"trap %d\\n\", code); fflush(stdout); exit(0); }

/* The region source amcc_alloc.h grows from: malloc, refusing the k-th call
   (from 0) when (k + salt) % every == every - 1 -- fault injection at the one
   place the verified allocator can fail. */
static unsigned long FAULT_EVERY, FAULT_SALT, REGION_CALLS;
void *amcc_region(void *ctx, size_t bytes) \{
  (void)ctx;
  unsigned long k = REGION_CALLS++;
  if (FAULT_EVERY && (k + FAULT_SALT) % FAULT_EVERY == FAULT_EVERY - 1) return NULL;
  return malloc(bytes);
}
/* With AMCC_TRACE_ALLOC, every allocation request reports its answer. */
void amcc_trace_alloc(int granted) \{ printf(\"#a %d\\n\", granted); }

#define MAXH (1 << 22)
static void *H[MAXH];
static const char *T[MAXH];
static char L[MAXH];
static int HN;

static void *arg_ptr(const char *t) \{ return t[0] == 'h' ? H[atoi(t + 1)] : NULL; }
/* A handle is an address and the struct it points at: a row and its first
   field (an inline array's element, say) share an address. */
static int ptr_h(const void *p, const char *t) \{
  for (int i = HN - 1; i >= 0; i--) if (L[i] && H[i] == p && !strcmp(T[i], t)) return i;
  H[HN] = (void *)p; T[HN] = t; L[HN] = 1; return HN++;
}
static void put_ptr(const void *p, const char *t) \{
  if (!p) \{ puts(\"null\"); return; }
  printf(\"h%d\\n\", ptr_h(p, t));
}
{spanHelpers inf}{bytesHelper inf}
int main(int argc, char **argv) \{
  (void)arg_ptr; (void)put_ptr;  /* a schema may hand no pointer in or out */
  (void)ptr_h;
{match inf.root with
  | some R => s!"  H[0] = (void *)&g_{R}; T[0] = \"{R}\"; L[0] = 1; HN = 1;  /* the root is handle 0 */\n"
  | none => ""}  if (argc > 1) FAULT_EVERY = strtoul(argv[1], NULL, 10);
  if (argc > 2) FAULT_SALT = strtoul(argv[2], NULL, 10);
  static char line[4096];
  char *tok[64];
  setvbuf(stdout, NULL, _IOLBF, 0);
  while (fgets(line, sizeof line, stdin)) \{
    int n = 0;
    for (char *t = strtok(line, \" \\n\"); t && n < 64; t = strtok(NULL, \" \\n\")) tok[n++] = t;
    if (n == 0) continue;
    if (!strcmp(tok[0], \"kill\")) \{ L[atoi(tok[1] + 1)] = 0; continue; }
    if (!strcmp(tok[0], \"walk\")) \{
{walks}      printf(\"unknown %s\\n\", tok[1]); continue;
    }
    if (!strcmp(tok[0], \"call\")) \{
{calls}      printf(\"unknown %s\\n\", tok[1]); continue;
    }
    int set = !strcmp(tok[0], \"set\");
    int k = atoi(tok[2] + 1);
{fields}    printf(\"unknown field %s.%s\\n\", tok[1], tok[3]);
  }
  return 0;
}
"

end Amcc.Gen.Fuzz
