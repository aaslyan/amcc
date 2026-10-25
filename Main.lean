import Amcc

/-!
The `amcc` executable: emit the generated C for an example schema.

Schemas are Lean terms by design (the generator's input language is a deep
embedding, not a text format), so this executable selects among the checked-in
examples rather than parsing input. To generate C for a new table, define the
`Schema` next to the examples and add an arm here.

Two output modes:

```
lake exe amcc                       # the orders table, one file, to stdout
lake exe amcc tag                   # the degenerate key-only table
lake exe amcc pool                  # the free-list pool
lake exe amcc upptr                 # the up-pointer accessors
lake exe amcc llist                 # the intrusive doubly-linked list
lake exe amcc thash                 # the hash index
lake exe amcc > order_table.c

lake exe amcc llist --out gen/      # gen/llist_gen.h and gen/llist_gen.c

lake exe amcc --ssim <file>         # read an ssimfile, print the schema back
lake exe amcc --ssim-of llist       # print a built-in schema as ssim text
```

`--ssim` is the front end's round trip: it reads the ssim text into
`Dmmeta.Db`, runs `Dmmeta.check` on the result, and prints the schema back as
ssim. A caller diffs the output against the input; `scripts/smoke.sh` does.
Nothing about the reader is proved, so the round trip is what stands in for a
proof — see `Amcc/Ssim/Tuple.lean`.

The single-file mode is the original one and is what `PrintChecks`'s goldens
pin. The `--out` mode writes the two files `amc` writes, the split being
`Codegen.split`'s and proved there; see `Amcc/Codegen/Split.lean`.
-/

/-- Where to send the C: one translation unit on stdout, or the two-file
layout under a directory. -/
inductive Sink where
  | stdout
  | dir (path : String)

/-- Render and deliver one program. `name` is the stem `<name>_gen.h` /
`<name>_gen.c` are built from; it is ignored in single-file mode. -/
def deliver (sink : Sink) (name : String) (p : CSubset.Program) : IO Unit := do
  match sink with
  | .stdout => IO.print (Codegen.Print.program p)
  | .dir d =>
    let (h, c) := Codegen.Print.splitFiles name p
    IO.FS.createDirAll d
    IO.FS.writeFile (System.FilePath.mk d / s!"{name}_gen.h") h
    IO.FS.writeFile (System.FilePath.mk d / s!"{name}_gen.c") c
    IO.eprintln s!"amcc: wrote {d}/{name}_gen.h and {d}/{name}_gen.c"

def emit (sink : Sink) (name : String) (s : Schema) : IO UInt32 := do
  match Schema.check s with
  | [] =>
    deliver sink name (Templates.ArrayTable.genC s)
    return 0
  | errs => do
    IO.eprintln s!"schema {s.name} rejected:"
    for e in errs do
      IO.eprintln s!"  {e}"
    return 1

/-- Emit a program built by a ctype-model template that needs no root. -/
def emitProgram (sink : Sink) (name : String) (d : Dmmeta.Db)
    (gen : Dmmeta.Db → CSubset.Program) : IO UInt32 := do
  match Dmmeta.check d with
  | [] => deliver sink name (gen d); return 0
  | errs => do
    for e in errs do IO.eprintln s!"  {e}"
    return 1

/-- Emit a program from a generator that may decline. -/
def emitOpt (sink : Sink) (name : String) (d : Dmmeta.Db)
    (gen : Dmmeta.Db → Option CSubset.Program) (why : String) : IO UInt32 := do
  match Dmmeta.check d with
  | [] =>
    match gen d with
    | some p => deliver sink name p; return 0
    | none   => IO.eprintln why; return 1
  | errs => do
    for e in errs do IO.eprintln s!"  {e}"
    return 1

/-- Run one named example into one sink. The names are also the file stems, so
`--out` produces `orders_gen.h`, `pool_gen.h`, and so on. -/
def run (sink : Sink) : String → IO UInt32
  | "orders" => emit sink "orders" Schema.Examples.orders
  | "tag"    => emit sink "tag" Schema.Examples.keysOnly
  | "pool"   =>
    emitOpt sink "pool" Dmmeta.Examples.boundedDb Templates.Pool.genPool
      "schema declares no Inlary pool field"
  | "upptr"  =>
    emitProgram sink "upptr" Templates.Upptr.Examples.upDb
      Templates.Upptr.genUpptr
  | "llist"  =>
    emitOpt sink "llist" Templates.Llist.Examples.listDb
      Templates.Llist.genLlist "schema declares no Llist field"
  | "thash"  =>
    emitOpt sink "thash" Templates.Thash.Examples.hashDb
      Templates.Thash.genThash "schema declares no usable Thash field"
  -- The two schemas that used to break the generator: an element ctype with a
  -- record-typed field, and a ctype indexing itself. Emitted so the smoke test
  -- compiles them, not merely so `Wf.check` accepts them.
  | "llist-nested" =>
    emitOpt sink "llist-nested" Templates.Llist.Examples.nestedDb
      Templates.Llist.genLlist "schema declares no Llist field"
  | "thash-nested" =>
    emitOpt sink "thash-nested" Templates.Thash.Examples.nestedDb
      Templates.Thash.genThash "schema declares no usable Thash field"
  | "thash-self" =>
    emitOpt sink "thash-self" Templates.Thash.Examples.selfDb
      Templates.Thash.genThash "schema declares no usable Thash field"
  | "smallstr" =>
    emitProgram sink "smallstr" Templates.Smallstr.Examples.strDb
      Templates.Smallstr.genSmallstr
  | "tpool" =>
    emitOpt sink "tpool" Dmmeta.Examples.tpoolDb Templates.Tpool.genTpool
      "schema declares no Tpool field"
  | "atree" =>
    emitOpt sink "atree" Templates.Atree.Examples.treeDb Templates.Atree.genAtree
      "schema declares no Atree field"
  | "bheap" =>
    emitOpt sink "bheap" Templates.Bheap.Examples.heapDb Templates.Bheap.genBheap
      "schema declares no Bheap field"
  | "lary" =>
    emitOpt sink "lary" Templates.Lary.Examples.laryDb Templates.Lary.genLary
      "schema declares no Lary field"
  | other => do
    IO.eprintln s!"amcc: unknown schema {other}"
    return 2

/-- The schemas `--out all` writes, which is what the smoke test and the
checked-in goldens under `scripts/gen/` cover. -/
def allSchemas : List String :=
  ["orders", "pool", "tpool", "upptr", "llist", "thash", "atree", "bheap", "lary", "smallstr",
   "llist-nested", "thash-nested", "thash-self"]

/-- Read an ssimfile, check the schema it denotes, and print it back. Exit 0
only if all three succeed, so a diff of stdout against the input file is a
complete round-trip test. -/
def runSsim (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Ssim.readDb text with
  | .error e => do IO.eprintln s!"{path}: {e}"; return 1
  | .ok d =>
    match Dmmeta.check d.layoutSorted with
    | [] => do IO.print (Ssim.printDb d); return 0
    | errs => do
      IO.eprintln s!"{path}: schema rejected:"
      for e in errs do IO.eprintln s!"  {e}"
      return 1

/-- The ctype-model schemas the templates are proved about, by the name their
`scripts/ssim/<name>.ssim` file carries. The array table is absent because it
takes the legacy `Schema`, not a `Dmmeta.Db`, so there is no ssim rendering of
it to check. -/
def exampleDb? : String → Option Dmmeta.Db
  | "pool"  => some Dmmeta.Examples.boundedDb
  | "upptr" => some Templates.Upptr.Examples.upDb
  | "llist" => some Templates.Llist.Examples.listDb
  | "thash" => some Templates.Thash.Examples.hashDb
  | "atree" => some Templates.Atree.Examples.treeDb
  | "bheap" => some Templates.Bheap.Examples.heapDb
  | "lary"  => some Templates.Lary.Examples.laryDb
  | "smallstr" => some Templates.Smallstr.Examples.strDb
  | _       => none

/-- Print a built-in schema as ssim. Diffing this against
`scripts/ssim/<name>.ssim` is what ties the checked-in text to the schema the
templates are proved about: without it, the round trip only says the reader
and the printer agree with each other. -/
def runSsimOf (name : String) : IO UInt32 := do
  match exampleDb? name with
  | some d => do IO.print (Ssim.printDb d); return 0
  | none   => do IO.eprintln s!"amcc: no built-in schema {name}"; return 2

/-- Classify a `dmmeta` corpus and print one TSV row per declaration.
`scripts/conformance/` drives this; nothing about the verdicts is decided
there. -/
def runConformance (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  for line in Ssim.Conformance.report text do
    IO.println line
  return 0

/-- The stem of a spec's file name: `scripts/ssim/round1.ssim` is `round1`. -/
def specStem (path : String) : String :=
  let base := (System.FilePath.mk path).fileStem.getD "schema"
  String.map (fun c => if c.isAlphanum || c == '_' then c else '_') base

/-- `amcc --ssim <spec> --out <dir>`: the whole schema, generated. -/
def runGen (path dir : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Ssim.readDb text with
  | .error e => do IO.eprintln s!"{path}: {e}"; return 1
  | .ok d =>
    match Amcc.Gen.genSchema d with
    | .error e => do IO.eprintln s!"{path}: {e}"; return 1
    | .ok p =>
      match CSubset.Wf.check p with
      | [] =>
        let name := specStem path
        deliver (.dir dir) name p
        IO.FS.writeFile (System.FilePath.mk dir / s!"{name}_gen.lean") (Amcc.Gen.Statements.emit name text d p)
        IO.eprintln s!"amcc: wrote {dir}/{name}_gen.lean"
        return 0
      | errs => do
        IO.eprintln s!"{path}: the generated program is not well-formed:"
        for e in errs do IO.eprintln s!"  {e}"
        return 1

/-- Read and generate a spec, or say why not. -/
def loadSpec (path : String) : IO (Option (String × Dmmeta.Db × CSubset.Program)) := do
  let text ← IO.FS.readFile path
  match Ssim.readDb text with
  | .error e => do IO.eprintln s!"{path}: {e}"; return none
  | .ok d =>
    match Amcc.Gen.genSchema d with
    | .error e => do IO.eprintln s!"{path}: {e}"; return none
    | .ok p => return some (text, d, p)

def writeOps (dir : String) (ops : List Amcc.Gen.Fuzz.Op) (outs : List String) : IO Unit := do
  let dp := System.FilePath.mk dir
  IO.FS.writeFile (dp / "ops.txt") (String.join (ops.map (fun o => o.render ++ "\n")))
  IO.FS.writeFile (dp / "expected.txt") (String.join (outs.map (· ++ "\n")))

/-- `amcc --fuzz <spec> <seed> <n> <dir>`: the generated code, its C driver,
and random operations kept by the semantics with their answers (every
allocation granted). -/
def runFuzz (path : String) (seed n : Nat) (dir : String) : IO UInt32 := do
  let some (_, d, p) ← loadSpec path | return 1
  let stem := specStem path
  deliver (.dir dir) stem p
  IO.FS.writeFile (System.FilePath.mk dir / s!"{stem}_driver.c") (Amcc.Gen.Fuzz.driver stem (Amcc.Gen.Fuzz.info d p))
  match ← Amcc.Gen.Fuzz.fuzz d p seed n with
  | .error e => do IO.eprintln s!"amcc: {e}"; return 1
  | .ok (ops, outs) =>
    writeOps dir ops outs
    IO.eprintln s!"amcc: {outs.length} operations kept"
    return 0

/-- `amcc --fuzz-live <spec> <seed> <n> <every> <salt> <driver> <dir>`: the
same operations, each also run by the compiled driver on the verified
allocator with region-source faults, compared at every step. -/
def runFuzzLive (path : String) (seed n every salt : Nat) (drv dir : String) : IO UInt32 := do
  let some (_, d, p) ← loadSpec path | return 1
  match ← Amcc.Gen.Fuzz.fuzzLive d p seed n every salt drv with
  | .error e => do IO.eprintln s!"amcc: the C and the semantics differ {e}"; return 1
  | .ok (ops, outs) =>
    writeOps dir ops outs
    IO.eprintln s!"amcc: {outs.length} operations agree{if outs.getLast?.any (·.startsWith "trap") then " (ends in a trap)" else ""}"
    return 0

/-- `amcc --parse-back <spec> <dir>`: the files on disk, parsed back, are the
generated program (`docs/METHODOLOGY.md` §1: the printer is trusted, and this
is what shrinks that trust to one check per shipped file). -/
def runParseBack (path dir : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Ssim.readDb text with
  | .error e => do IO.eprintln s!"{path}: {e}"; return 1
  | .ok d =>
    match Amcc.Gen.genSchema d with
    | .error e => do IO.eprintln s!"{path}: {e}"; return 1
    | .ok p =>
      let stem := specStem path
      let dp := System.FilePath.mk dir
      let h ← IO.FS.readFile (dp / s!"{stem}_gen.h")
      let c ← IO.FS.readFile (dp / s!"{stem}_gen.c")
      let hh := Codegen.Parse.headerHead stem
      let ch := Codegen.Parse.implHead stem
      if !(hh.isPrefixOf h && ch.isPrefixOf c) then
        IO.eprintln s!"{dir}: the files do not start with the generated heads"; return 1
      match Codegen.Parse.program2 p.hosts (h.drop hh.length) (c.drop ch.length) with
      | none => do IO.eprintln s!"{dir}: {stem}_gen.h/.c do not parse"; return 1
      | some q =>
        if q == p then do IO.eprintln s!"amcc: {stem}_gen.h and {stem}_gen.c parse back to the generated program"; return 0
        else do
          IO.eprintln s!"{dir}: {stem}_gen.h/.c parse to a different program"
          for (a, b) in q.funs.zip p.funs do
            if a != b then IO.eprintln s!"  first differing function: {b.name}"; break
          return 1

def usage : String :=
  "usage: amcc [orders|tag|pool|upptr|llist|thash|all] [--out <dir>]\n"
    ++ "       amcc [llist-nested|thash-nested|thash-self] [--out <dir>]\n"
    ++ "       amcc --ssim <file>\n"
    ++ "       amcc --ssim-of [pool|upptr|llist|thash]\n"
    ++ "       amcc --conformance <ssim-corpus>"

def main (args : List String) : IO UInt32 :=
  match args with
  | []                     => run .stdout "orders"
  | ["--ssim", f]          => runSsim f
  | ["--ssim", f, "--out", d] => runGen f d
  | ["--parse-back", f, d] => runParseBack f d
  | ["--fuzz", f, seed, n, d] => runFuzz f seed.toNat! n.toNat! d
  | ["--fuzz-live", f, seed, n, every, salt, drv, d] =>
    runFuzzLive f seed.toNat! n.toNat! every.toNat! salt.toNat! drv d
  | ["--ssim-of", n]       => runSsimOf n
  | ["--conformance", f]   => runConformance f
  | [s]                    => run .stdout s
  | [s, "--out", d]        =>
    if s == "all" then do
      let mut rc : UInt32 := 0
      for n in allSchemas do
        let r ← run (.dir d) n
        if r != 0 then rc := r
      return rc
    else run (.dir d) s
  | _ => do
    IO.eprintln usage
    return 2
