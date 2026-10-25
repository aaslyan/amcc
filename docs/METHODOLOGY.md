# How we go from Lean to C, and how we prove it

This is the working method for every reftype in this round. It is the method
an earlier, larger verified-C project used on the same C subset and the same
evaluator. Follow it unless a proof shows a reason not to, and record any
departure here.

## 1. The C is a Lean term, printed

- Every generated function is a `CSubset.FunDef`, a deep embedding: syntax
  as a Lean value. The C file is the printer's output of that term
  (`Codegen/Print.lean`). Nobody writes C by hand.
- The printer is the trusted step between the proved term and the shipped
  text. Shrink that trust with the parse-back check (`Codegen/Parse.lean`):
  the printed C, parsed back, must equal the term. Run it in the smoke test
  for every generated file.
- A template is a **function of the schema**: `FieldCtx`, its layout and
  names, produces `FunDef`s. One template serves every schema the checker
  accepts.

## 2. What a proof is about

Proofs are about the term under AMCC's own semantics: `execStmt`,
`callFun` and `Mem` with globals, heap blocks and the allocator oracle. The
compiler and the CPU are outside the proof. Tests cover them: gcc and
clang at `-Wall -Wextra -Werror`, sanitizers, and the differential fuzzer.

Each reftype has three layers:

```
abstract view + laws      e.g. Llist: the list of rows; Thash: a finite map
      ▲  proved by
model functions           pure Lean, executable (the "what")
      ▲  refined by
template FunDefs          CSubset terms over a FieldCtx (the "how")
```

## 3. The shape of every C-level theorem

For a generated function `f` of field `F`, prove one **call specification**:

> For every schema the checker accepts and every memory `m` where `F`'s
> representation invariant holds (`Inv F m`) and `f`'s precondition holds,
> `callFun f args m` returns `r` and `m'` such that:
> 1. `view F m' = op (view F m) args` and `r` is what the model returns;
> 2. `Inv F m'` holds;
> 3. `m'` agrees with `m` outside `F`'s footprint, the frame.

- **`view F m`** reads the field's abstract value out of memory through a
  lens: only `F`'s own fields, parent pointers and links. `Inv F m` says the
  memory encodes a well-formed instance: links consistent, tree balanced and
  ordered, hash table probe-correct, counts right.
- **The footprint** is the set of fields `f` may write, stated per field, not
  per struct. That is what makes item 3 cheap to use: an operation on
  `Bucket.zd_item` leaves `Root.ind_item` alone because their footprints are
  disjoint. This is the composition rule (`frame_disjoint`), proved once.
  It lets one row sit in five indexes without any proof about the five
  together.
- **Xref** is then a theorem about a sequence of calls. Each step uses its
  field's call specification, and the frame rule carries the others through.
  "All or nothing" is proved by showing the failing step happens before any
  write, or is undone.

## 4. How to prove a call specification

- **Step the term with the program logic** (`Amcc/Logic`): the `callAt` and
  statement rules move through a body statement by statement, and the frame
  lemmas carry everything the statement doesn't touch.
- **Loops.** The subset's loops are `forN` and `forW` with a bound read once.
  For each loop shape (walk a list to its end; walk until a guard fails;
  descend a tree; probe a table), write **one** induction principle, once,
  and make every loop an instance of it. Never write a fresh induction per
  loop: that is where proof size explodes.
- **Write each fact once, for any memory**, then instantiate. When two
  functions look alike (insert at tail and insert at head; First and Last;
  left and right rotation), state one lemma with a parameter and instantiate
  it twice.
- **Finite side conditions** (well-formedness, that a template's names are
  distinct, that a schema's footprints are disjoint) are decidable. Check
  them with `decide` or `Wf.check`, not by hand. If a `decide` gets big,
  split it into pieces.
- **The allocator** comes from `Alloc.lean`. A granted block is fresh, and a
  refusal is a value. Container laws hold for any allocator. Never reason
  about the verified allocator's internals; cite its laws.

## 5. Generic over schemas, instantiated per schema

- Prove each call specification once, quantified over every accepted
  `FieldCtx`.
- For a given schema, `amcc --ssim` also writes a Lean file of
  **instantiations only**: for each generated function, its call
  specification applied to that schema's `FieldCtx`. `lake build` checks
  that file. If it needs a proof per schema beyond `rfl`, `decide` or
  instantiation, the generic theorem is missing something; fix the generic
  theorem.
- What a client cites is that file plus `docs/API.md`: the facts in plain
  terms, with theorem names.

## 6. Tests complement the proofs; they don't replace them

- **The differential fuzzer** (`scripts/fuzz.sh`): random operations run in
  the Lean semantics and in the compiled C, answers diffed. It catches
  template and printer bugs long before a proof is finished, and it covers
  the compiler. Run it on every schema in `scripts/ssim/`, under ASan and
  UBSan as well, and with fault injection on the region source.
- **The smoke test:** compile with gcc and clang and parse back.
- Proofs come after the fuzzer passes, never instead of it.

## 7. Discipline

- No `sorry`, `admit` or `native_decide` in committed proofs. Standard
  axioms only, checked by a script.
- **Statements are stable.** Keep a fingerprint file of the call
  specifications' statement text. A change to a stated fact is a decision:
  record it with the reason.
- **Keep modules small.** Split anything over about 10 s or 2 GB.
- **Check only what a change can affect** (proofs, generated C, fuzz), and
  run everything before a phase ends.
- One container kind exists once. When an earlier copy (`IList`,
  `OrdList`, `HashIdx`) is folded into a reftype, delete the copy.
