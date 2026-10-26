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
  deriving Repr, Inhabited

inductive Op where
  | call (f : Ident) (args : List Arg)
  | set (s : Ident) (h : Nat) (f : Ident) (a : Arg)
  | get (s : Ident) (h : Nat) (f : Ident)
  | kill (h : Nat)
  deriving Repr, Inhabited

def Arg.render : Arg → String
  | .num n => toString n
  | .h k => s!"h{k}"
  | .null => "null"

def Op.render : Op → String
  | .call f as => " ".intercalate (["call", f] ++ as.map Arg.render)
  | .set s h f a => s!"set {s} h{h} {f} {a.render}"
  | .get s h f => s!"get {s} h{h} {f}"
  | .kill h => s!"kill h{h}"

structure Handle where
  v : Value
  s : Ident
  deriving Inhabited

structure St where
  m : Mem
  hs : Array Handle := #[]
  live : Array Bool := #[]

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

/-- A result, by the type the function declares. -/
def St.result (st : St) : Option ValTy → Option Value → Option (St × String)
  | none, _ => some (st, "ok")
  | some (.ptr (.strct s)), some v => st.handle v s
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

/-- Run one operation. `none` when the semantics rejects it. A trap is not a
rejection — it is the program stopping, which C does too — so it comes back
as the answer `trap k`, and the caller ends the sequence there. -/
def run (p : Program) (st : St) : Op → Option (St × String)
  | .call f as => do
    let fd ← p.funs.find? (fun d => d.name == f)
    if fd.params.length != as.length then none
    let vs ← (fd.params.zip as).mapM (fun (pt, a) => st.argVal pt.2 a)
    match callFun p st.m f vs with
    | .ok (m', r) => ({ st with m := m' } : St).result fd.ret r
    | .error (.trap k) => some (st, s!"trap {k}")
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

def info (d0 : Dmmeta.Db) (p : Program) : Info :=
  let d := d0.layoutSorted.withBuiltins
  let ixs := indexedFields d
  let xrefs := (xrefsByElem d ixs).toOption.getD []
  let viaIx : List XrefIx := xrefs.flatMap (·.2) |>.filter (fun x => x.via.isSome)
  let guarded : List String := viaIx.flatMap (fun x =>
    ["Insert", "Remove", "RemoveFirst", "InsertMaybe"].map x.ix.ctx.fn)
  { funs := p.funs.filter (fun fd => !helperOps.any (endsWithOp fd.name) && !guarded.contains fd.name)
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
  , vias := viaIx.filterMap (fun x => x.via.map (fun v => (x.ix.ctx.elem, v, [memberFlag x.ix]))) }

def weight (faults : Bool) (f : String) : Nat :=
  -- with faults injected, a pool's trapping `Alloc` ends the run at its first
  -- refusal; `AllocMaybe`'s `NULL` is the path worth exercising
  if endsWithOp f "Alloc" then (if faults then 0 else 8)
  else if endsWithOp f "AllocMaybe" then 8
  else if f.endsWith "_XrefMaybe" then 12
  else if endsWithOp f "Find" || endsWithOp f "qFind" then 3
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
  | _ => (r, .null)

def pickWeighted (faults : Bool) (r : Rng) (fs : List FunDef) : Rng × Option FunDef :=
  let w := weight faults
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
  if kind < 75 then
    let (r, fd?) := pickWeighted faults r inf.funs
    match fd? with
    | none => (r, none)
    | some fd =>
      let (r, as) := fd.params.foldl (fun (r, as) (_, t) => let (r, a) := drawArg st r t; (r, as ++ [a])) (r, [])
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
def offline (p : Program) : Exec := fun st op =>
  pure (.ok (run p { st with m := { st.m with al := Alloc.always } } op))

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
          if inf.funs.any (fun fd => fd.name == s!"{s}_XrefMaybe") then
            more := more ++ [.call s!"{s}_XrefMaybe" [.h h]]
          queue := more ++ queue
      first := false
  return .ok (ops.toList, outs.toList)

/-- **The offline fuzzer**: the kept operations and the semantics' answers,
every request granted. -/
def fuzz (d : Dmmeta.Db) (p : Program) (seed n : Nat) : IO (Except String (List Op × List String)) :=
  fuzzWith d p seed n false (offline p)

/-- The live executor: the C driver as a child process. An operation the
semantics finds undefined with every request granted is never sent. A sent
one comes back as the driver's allocator decisions (`#a 1`, `#a 0`) and its
answer; the semantics then runs it again with exactly those decisions, and
the two answers, and the two request counts, must agree. -/
def live (p : Program) (child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit })
    (log : IO.Ref (Array Bool)) : Exec := fun st op => do
  match op with
  | .kill _ =>
    child.stdin.putStrLn op.render
    child.stdin.flush
    return .ok (some (st, ""))
  | _ =>
  let ds ← log.get
  match run p { st with m := { st.m with al := logAlloc ds true } } op with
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
    match run p { st with m := { st.m with al := logAlloc ds false } } op with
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
  let res ← fuzzWith d p seed n (every != 0) (live p child log)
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
  | .scalar .bool => s!"(bool)(strtoull(tok[{i}], NULL, 10) != 0)"
  | t => s!"({cTy t})strtoull(tok[{i}], NULL, 10)"

def printRes (call : String) : Option ValTy → String
  | none => s!"{call}; puts(\"ok\");"
  | some (.ptr (.strct u)) => s!"put_ptr({call}, \"{u}\");"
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

/-- The driver: reads operations on stdin, prints one answer per operation. -/
def driver (stem : String) (inf : Info) : String :=
  let calls := String.join (inf.funs.map (fun fd =>
    let args := ", ".intercalate (fd.params.zipIdx.map (fun ((_, t), i) => parseArg (i + 2) t))
    s!"    if (!strcmp(tok[1], \"{fd.name}\")) \{ {printRes s!"{fd.name}({args})" fd.ret} continue; }\n"))
  let fields := String.join (inf.fields.flatMap (fun (s, fs) => fs.map (fun (f, t) => fieldCase s f t)))
  s!"// Replays amcc --fuzz operations against {stem}_gen.c. Generated by AMCC.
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
static void put_ptr(const void *p, const char *t) \{
  if (!p) \{ puts(\"null\"); return; }
  for (int i = HN - 1; i >= 0; i--) if (L[i] && H[i] == p && !strcmp(T[i], t)) \{ printf(\"h%d\\n\", i); return; }
  H[HN] = (void *)p; T[HN] = t; L[HN] = 1; printf(\"h%d\\n\", HN); HN++;
}

int main(int argc, char **argv) \{
  (void)arg_ptr; (void)put_ptr;  /* a schema may hand no pointer in or out */
  if (argc > 1) FAULT_EVERY = strtoul(argv[1], NULL, 10);
  if (argc > 2) FAULT_SALT = strtoul(argv[2], NULL, 10);
  static char line[4096];
  char *tok[64];
  setvbuf(stdout, NULL, _IOLBF, 0);
  while (fgets(line, sizeof line, stdin)) \{
    int n = 0;
    for (char *t = strtok(line, \" \\n\"); t && n < 64; t = strtok(NULL, \" \\n\")) tok[n++] = t;
    if (n == 0) continue;
    if (!strcmp(tok[0], \"kill\")) \{ L[atoi(tok[1] + 1)] = 0; continue; }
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
