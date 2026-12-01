import Valloc.C.Alloc
import Valloc.C.Sem

/-!
# alloc.h's Lean text, run by the Lean semantics

Same stream format and output as `tools/DiffModel.lean` (without `fail`):
the interpreter executes the functions of `Valloc.C.Alloc`. Comparing its
output with the model's checks the semantics against the compiled C on
the same streams. The memory is a function, so this is for short streams.
-/

open Valloc.C

def fuel : Nat := 64

def base (k : Nat) : Nat := (k + 1) * 2 ^ 32

/-- The region source: a new region of the size asked. -/
def ext : Ext := fun k st args =>
  match k, args with
  | 0, [_, .int .w64 bytes] =>
    some (.ptr st.nreg 0, { st with
      regions := fun r => if r = st.nreg then some ⟨base st.nreg, bytes⟩ else st.regions r,
      nreg := st.nreg + 1 })
  | _, _ => none

structure Drv where
  st    : St
  gLive : Array Val := #[]
  pLive : Array Val := #[]
  npool : Nat := 0
  rows  : Array (Array Val) := #[]

def showV (v : Val) : String :=
  match v with
  | .ptr r o => s!"{r} {o}"
  | .null => "null"
  | .int _ n => s!"{n}"
  | _ => "bad"

def call (w : Drv) (f : String) (args : List Val) : Option (Val × Drv) :=
  match callStmt allocProg ext fuel f args w.st with
  | .ok (v, st) => some (v, { w with st := st })
  | _ => none

def takeAt (xs : Array Val) (i : Nat) : Val × Array Val :=
  let j := i % xs.size
  (xs[j]!, (xs.set! j xs.back!).pop)

def u64 (s : String) : Val := .int .w64 s.toNat!

def step (w : Drv) (ws : List String) : Option (Drv × Option String) :=
  match ws with
  | ["init", gs] => do
    let (_, w) ← call w "tlsf_init" [.obj 0, .ext 0, .null, u64 gs]
    return (w, none)
  | ["a", n, al] => do
    let (v, w) ← call w "tlsf_alloc" [.obj 0, u64 n, u64 al]
    let w := if v == .null then w else { w with gLive := w.gLive.push v }
    return (w, some (showV v))
  | ["f", i] =>
    if w.gLive.isEmpty then some (w, none) else do
    let (a, l) := takeAt w.gLive i.toNat!
    let (_, w) ← call { w with gLive := l } "tlsf_free" [.obj 0, a]
    return (w, none)
  | ["r", ss, os] => do
    let k := w.st.nreg
    let st := { w.st with
      regions := fun r => if r = k then some ⟨base k, ss.toNat! + os.toNat!⟩ else w.st.regions r,
      nreg := k + 1 }
    let (_, w) ← call { w with st := st } "tlsf_add_region" [.obj 1, .ptr k os.toNat!, u64 ss]
    return (w, none)
  | ["pa", n, al] => do
    let (v, w) ← call w "tlsf_alloc" [.obj 1, u64 n, u64 al]
    let w := if v == .null then w else { w with pLive := w.pLive.push v }
    return (w, some (showV v))
  | ["pf", i] =>
    if w.pLive.isEmpty then some (w, none) else do
    let (a, l) := takeAt w.pLive i.toNat!
    let (_, w) ← call { w with pLive := l } "tlsf_free" [.obj 1, a]
    return (w, none)
  | ["new", s, a, r] => do
    let id := 2 + w.npool
    let st := (w.st.setObj id .src_alloc 0 (.fn "tlsf_chunk_alloc_")).setObj id .src_free 0
      (.fn "tlsf_chunk_free_") |>.setObj id .ctx 0 (.obj 1)
    let (v, w) ← call { w with st := st } "pool_setup" [.obj id, u64 s, u64 a, u64 r]
    if v == .int .w32 1 then
      return ({ w with npool := w.npool + 1, rows := w.rows.push #[] }, none)
    else return (w, some "badpool")
  | ["qa", j] => do
    let j := j.toNat!
    if j ≥ w.npool then return (w, some "nopool")
    let (v, w) ← call w "pool_alloc" [.obj (2 + j)]
    let w := if v == .null then w else { w with rows := w.rows.modify j (·.push v) }
    return (w, some (showV v))
  | ["qf", j, i] => do
    let j := j.toNat!
    if j ≥ w.npool then return (w, some "nopool")
    if w.rows[j]!.isEmpty then return (w, none)
    let (a, l) := takeAt w.rows[j]! i.toNat!
    let (_, w) ← call { w with rows := w.rows.set! j l } "pool_free" [.obj (2 + j), a]
    return (w, none)
  | ["qr", j, k] => do
    let j := j.toNat!
    if j ≥ w.npool then return (w, some "nopool")
    let (v, w) ← call w "pool_reserve" [.obj (2 + j), u64 k]
    return (w, some (showV v))
  | ["qd", j] => do
    let j := j.toNat!
    if j ≥ w.npool then return (w, some "nopool")
    let (_, w) ← call w "pool_destroy" [.obj (2 + j)]
    return ({ w with rows := w.rows.set! j #[] }, none)
  | [] => some (w, none)
  | _ => some (w, some "badop")

def st0 : St :=
  { regions := fun _ => none, nreg := 0, word := fun _ => .undef, obj := fun _ _ _ => .undef }

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- heap p never grows
  let w0 : Drv := { st := st0 }
  let some (_, w1) := call w0 "tlsf_init" [.obj 1, .null, .null, .int .w64 0]
    | do stdout.putStrLn "init failed"; return 1
  let mut w := w1
  let mut n := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    n := n + 1
    match step w ((line.trim.splitOn " ").filter (· ≠ "")) with
    | some (w', out) =>
      w := w'
      if let some o := out then stdout.putStrLn o
    | none =>
      stdout.putStrLn s!"UB or out of fuel at line {n}: {line.trim}"
      return 1
  return 0
