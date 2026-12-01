import Valloc.Model.Tlsf
import Valloc.Model.PoolLaws

/-!
# The model as a program, for the differential test

Reads an operation stream on stdin and prints one line per result, in the
same format as `tests/diff_c.c`. Addresses print as `region offset`; region
`k` (counting regions of both heaps, in order of creation) has abstract
base `(k + 1) * 2^32`, which is 0 modulo every alignment the test uses, as
the C's regions are.

Heap `g` grows from the region source (grow size and failures in the
stream); heap `p` has regions added explicitly and feeds the pools.

Ops (one per line):
  `init GROW`                 heap g grows by GROW bytes at a time
  `fail K`                    the next K calls to the region source fail
  `a N AL` / `f I`            heap g: allocate / free the I-th live block (I mod count)
  `r SIZE OFF`                heap p: add a region of SIZE bytes at offset OFF
  `pa N AL` / `pf I`          heap p: allocate / free
  `new SIZE ALIGN ROWS`       a pool on heap p
  `qa J` / `qf J I`           pool J: allocate / free the I-th live row
  `qr J K` / `qd J`           pool J: reserve K / destroy
-/

open Valloc Valloc.Model

def base (k : Nat) : Nat := (k + 1) * 2 ^ 32

structure Pl where
  cfg  : PoolCfg
  st   : PState
  rows : Array Nat

structure W where
  g      : State := State.empty
  grow   : Nat := 2 ^ 30
  fails  : Nat := 0
  nreg   : Nat := 0
  gLive  : Array Nat := #[]
  p      : Tlsf := Tlsf.empty
  pLive  : Array Nat := #[]
  pools  : Array Pl := #[]

def showAddr (a : Nat) : String :=
  if a < 2 ^ 32 then "bad" else s!"{a / 2 ^ 32 - 1} {a % 2 ^ 32}"

/-- Remove entry `i` by moving the last one into its place (as the C does). -/
def takeAt (xs : Array Nat) (i : Nat) : Nat × Array Nat :=
  let j := i % xs.size
  let x := xs[j]!
  (x, (xs.set! j xs.back!).pop)

def mkCfg (size align rows : Nat) : Option PoolCfg :=
  let a := if align < 8 then 8 else align
  let r0 := (size + (a - 1)) / a * a
  let r := if r0 = 0 then a else r0
  if h : 0 < r ∧ 0 < rows ∧ pow2 a = true ∧ r % a = 0 then
    some ⟨r, a, rows, h.1, h.2.1, isPow2_of_pow2 h.2.2.1, h.2.2.2⟩
  else none

def step (w : W) (ws : List String) : W × Option String :=
  match ws with
  | ["init", gs] => ({ w with grow := if gs.toNat! = 0 then 2 ^ 30 else gs.toNat! }, none)
  | ["fail", k] => ({ w with fails := k.toNat! }, none)
  | ["a", ns, als] =>
    let n := ns.toNat!; let al := als.toNat!
    let src : Nat → Option Nat := fun _ =>
      if w.fails > 0 then none else some (base w.nreg)
    -- whether the source was called: only if the first attempt failed and
    -- the request was not rejected
    let called := (allocate w.g n al).isNone && !(n = 0 || !pow2 al || 2 ^ 30 < n + al)
    let w := if called then
        (if w.fails > 0 then { w with fails := w.fails - 1 } else { w with nreg := w.nreg + 1 })
      else w
    match allocGrow w.g n al w.grow src with
    | (some a, g') => ({ w with g := g', gLive := w.gLive.push a }, some (showAddr a))
    | (none, g') => ({ w with g := g' }, some "null")
  | ["f", is] =>
    if w.gLive.isEmpty then (w, none) else
    let (a, l) := takeAt w.gLive is.toNat!
    ({ w with g := release w.g a, gLive := l }, none)
  | ["r", ss, os] =>
    let r : Blk := ⟨base w.nreg + os.toNat!, ss.toNat!⟩
    ({ w with p := Tlsf.addRegion w.p r, nreg := w.nreg + 1 }, none)
  | ["pa", ns, als] =>
    match Tlsf.alloc w.p ns.toNat! als.toNat! with
    | some (a, p') => ({ w with p := p', pLive := w.pLive.push a }, some (showAddr a))
    | none => (w, some "null")
  | ["pf", is] =>
    if w.pLive.isEmpty then (w, none) else
    let (a, l) := takeAt w.pLive is.toNat!
    ({ w with p := Tlsf.free w.p a, pLive := l }, none)
  | ["new", ss, as, rs] =>
    match mkCfg ss.toNat! as.toNat! rs.toNat! with
    | some cfg => ({ w with pools := w.pools.push ⟨cfg, PState.empty, #[]⟩ }, none)
    | none => (w, some "badpool")
  | ["qa", js] =>
    let j := js.toNat!
    match w.pools[j]? with
    | none => (w, some "nopool")
    | some pl =>
      match palloc pl.cfg pl.st w.p with
      | (some a, st', p') =>
        ({ w with p := p', pools := w.pools.set! j { pl with st := st', rows := pl.rows.push a } },
          some (showAddr a))
      | (none, st', p') => ({ w with p := p', pools := w.pools.set! j { pl with st := st' } }, some "null")
  | ["qf", js, is] =>
    let j := js.toNat!
    match w.pools[j]? with
    | none => (w, some "nopool")
    | some pl =>
      if pl.rows.isEmpty then (w, none) else
      let (a, l) := takeAt pl.rows is.toNat!
      ({ w with pools := w.pools.set! j { pl with st := pfree pl.st a, rows := l } }, none)
  | ["qr", js, ks] =>
    let j := js.toNat!
    match w.pools[j]? with
    | none => (w, some "nopool")
    | some pl =>
      let (ok, st', p') := preserve pl.cfg pl.st w.p ks.toNat!
      ({ w with p := p', pools := w.pools.set! j { pl with st := st' } },
        some (if ok then "1" else "0"))
  | ["qd", js] =>
    let j := js.toNat!
    match w.pools[j]? with
    | none => (w, some "nopool")
    | some pl =>
      let (st', p') := pdestroy pl.st w.p
      ({ w with p := p', pools := w.pools.set! j { pl with st := st', rows := #[] } }, none)
  | [] => (w, none)
  | _ => (w, some "badop")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut w : W := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let ws := (line.trim.splitOn " ").filter (· ≠ "")
    let (w', out) := step w ws
    w := w'
    if let some o := out then stdout.putStrLn o
