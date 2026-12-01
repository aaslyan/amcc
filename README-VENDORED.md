# AMCC, vendored

Upstream: https://github.com/aaslyan/amcc
Base rev: 5e0dbf82f48bd52582a139486c04338d76b85068

Copied from the Lake checkout of that rev (HEAD verified, working tree clean),
without its `.git` and `.lake`. `spec/lakefile.toml` requires it with
`path = "../vendor/amcc"`.

This repository is now AMCC's working copy, not a vendored snapshot inside the
exchange: the exchange will take amc's generated code from it (`docs/PLAN.md`,
round 1). The build is self-contained: `valloc` (`verified-alloc` tag `v0.1.0`,
commit `e7b29d6`) is vendored in `deps/verified-alloc/` (recorded in
`deps/verified-alloc.txt` and checked by `./scripts/check-vendored.sh` and
`./scripts/schema-proofs.sh`), so no sibling checkout is needed. See
`README.md` for build commands and `Amcc/Generated/` notes.
The list below records what differs from upstream.

## Local changes

Added for the matcher compiler (`gen/Compile.lean`, PLAN-6c item 1). Every
upstream construct keeps its semantics: the existing `evalBin` cases, `execAt`
cases, `Wf.check` rules and printer cases are unchanged, so the data-layer
proofs (`spec/Store/C/*`) and the printed `store_gen.c` are unchanged.

1. **`Stmt.trap k`** (`Amcc/CSubset/Syntax.lean`): a deliberate stop with trap
   code `k : Nat`.
   - Evaluator (`Eval.lean`): `execAt p callee (.trap k) σ = .error (.trap k)`
     on every store and at every depth. New error constructor `Err.trap : Nat →
     Err`, distinct from the evaluator's faults and from every other code.
   - Well-formedness (`Wf.lean`): accepted when `k < 2^31` (it is a C `int`).
     It assigns nothing, and it counts as a path end for obligation 11
     (`Stmt.alwaysReturns`), since `me_trap` does not return.
   - Printer (`Codegen/Print.lean`): `me_trap(k);`. A program containing a trap
     also gets the prototype `_Noreturn void me_trap(int code);` after the
     includes (`trapProto`, empty otherwise, so trap-free programs print as
     before). The runtime defines `me_trap` (`engine/me_rt.h`: codes
     `ME_TRAP_OVERFLOW = 1`, `ME_TRAP_BOUND = 2`, ...).
   - Small-step soundness (`SmallStep.lean`): the trap case of `execAt_sound`
     is vacuous (no `.ok` result); the relation has no step for it.
   - Lemmas (`Calls.lean`): `execAt_trap'`, `execStmt_trap`, `trap_inj`.
2. **`BinOp.div`, `BinOp.mod`**: C's unsigned `/` and `%` on matching widths
   (`uint8_t`, `uint32_t`, `uint64_t`).
   - Evaluator: `evalBin .div`/`.mod` go to `evalDivMod`, a separate function
     (so `evalBin`'s own match, and every proof unfolding it, is unchanged):
     `b = 0` gives the new `Err.divZero`; otherwise the truncating quotient
     `a / b` or remainder `a % b` of the words, which is C's result on
     unsigned operands (no overflow is possible). Like `oob`, `divZero` is a
     proof obligation on generated code.
   - Well-formedness: the operand rule of `add`/`band` (matching word types).
   - Printer: `(a / b)`, `(a % b)`.
   - Lemmas (`Calls.lean`): `evalBin_div_u64`, `evalBin_mod_u64`,
     `toNat_div_u64`, `toNat_mod_u64`, `evalDivMod_err`.
3. **Checked signed multiply: no new primitive.** The subset has no signed
   types (an `int64_t` is held as its two's complement `uint64_t`), so the
   overflow test of `me_mul` is written in the subset with the new `/`, without
   128-bit arithmetic: with `|a|`, `|b|` the magnitudes as words and
   `L = 2^63 - 1 + [signs differ]`, the product overflows iff
   `|b| != 0 && L / |b| < |a|` (`mulOvf` in `gen/Compile.lean`, proved
   in `spec/Refine/CompileC.lean`, `cev_mulOvf`). `__builtin_mul_overflow`
   needs an output pointer, which the subset cannot express inside an
   expression.

4. **Host calls: `Stmt.host`, the trace and the host** (6c item 1, the matcher's
   calls of its runtime: the trade handler, the reads of the trade-price runs,
   the partition's rows).
   - Syntax (`Syntax.lean`): `Stmt.host dst f args`, a call of a function `f`
     of the runtime the program is linked with; `HostDecl` (name, parameter
     types, return type) and `Program.hosts : List HostDecl := []`.
   - State (`Value.lean`): `Store` and `Mem` gain `tr : List Event := []`, the
     host calls made so far (`Event := Ident × List Value`, oldest first), and
     `host : Host := Host.none`, the runtime's reply to a call given the trace
     before it (`HostReply`: returns, with or without a value; traps with a
     code; or is stuck). `Mem.toStore`/`Store.toMem` carry both.
   - Evaluator (`Eval.lean`): the arguments are evaluated, the call is
     appended to the trace, and the reply decides: a value is written to the
     destination local, a trap is `Err.trap k`, stuck is `Err.unbound`. The
     memory (globals, heap, counter) is not touched: a host call is an output
     with no heap effect. Every other case of `execAt` is unchanged.
   - Lemmas (`Eval.lean`): `Stmt.hostFree`, `Program.hostFree`; `execStmt_io`,
     `callFun_io`: a run keeps the host, and in a program without host calls
     the trace (`KeepsIO`). `ArrayTableInsert.lean`'s one proof that rebuilds a
     memory from its parts uses them.
   - Small-step (`SmallStep.lean`): rules `hostNone`, `hostSome`; `execAt_sound`
     gains the case; `step_det` is unchanged (the reply is a function).
   - Well-formedness (`Wf.lean`): `Ctx.hosts` (default `[]`; the templates'
     `Ctx` constructors pass `[]`), `checkFun`'s optional `hosts`, which `check`
     passes `p.hosts`; a host call is checked against its declaration like a
     call (arity, argument types, destination type); its destination counts as
     assigned (obligation 8).
   - Printer (`Codegen/Print.lean`): `f(args);` / `d = f(args);`, as a call;
     `program` prints a prototype per declared host function after the structs
     (`hostProtos`, empty when there are none, so other programs print as
     before).

5. **The guarded loop: `Stmt.forW`** (6c item 1: the matcher's `while` loops
   stop when their condition fails instead of running out their bound).
   - Syntax (`Syntax.lean`): `Stmt.forW x n g body`, printed
     `for (x = 0u; (x < n) && g; ++x) { body }`.
   - Evaluator (`Eval.lean`): `forLoopW`, `forLoop` with the guard `g`
     evaluated after the loop variable is set at each iteration; a false guard
     ends the loop there, the variable holding that iteration (as C leaves
     it). The bound is read once, as for `forN`. `forLoopW_io` and the
     `execAt_io` case.
   - Small-step (`SmallStep.lean`): the continuation `kloopW`, rules `forW`,
     `kloopWDone`, `kloopWStop`, `kloopWNext`, `rtnLoopW`; `forLoopW_sound`
     and the `execAt_sound` case; `step_det` is unchanged.
   - Well-formedness (`Wf.lean`): `forN`'s obligations, a `bool` guard, and a
     body that does not assign a variable bound (the printed C re-reads it on
     every iteration).
   - Printer (`Codegen/Print.lean`): as above; `Stmt.hasTrap` looks inside.

6. **Reading the printed C back: `Codegen/Parse.lean`** (6c item 3, text
   validation; an addition, no upstream module changes). A parser from the
   dialect `Codegen/Print.lean` emits to `CSubset` syntax, so a consumer can
   check `parse (print P) = P` for the program it ships (translation
   validation per instance, not a theorem over all programs).
   - Lexer: whitespace and comments ignored as in C; decimal constants with
     no suffix, `u` or `ull` (octal, hexadecimal and other suffixes refused);
     the printer's punctuators by maximal munch; anything else, including a
     preprocessor line, refused.
   - Parser: struct definitions, globals (`static`, `extern`, plain),
     prototypes and function definitions by C's declarator grammar; every
     `Stmt` (`skip`, assignment, `if`/`else`, `forN`, `forW`, `call`, `host`,
     `return`, `me_trap`) and `Expr` (literals, `NULL`, lvalues with `->`,
     `.`, `[i]`, `(*p)`, unary and binary operators including `/` and `%`,
     casts, `&`), sequences right-nested as `Stmt.block` builds them.
   - Resolution as C does it: a name is the innermost declaration (local,
     then global); a call is a host call when the program declares the
     callee as a host function; `NULL`'s pointee type and an unsuffixed
     constant's width (`uint8_t` or `uint32_t`) come from the context C's
     type checker uses.
   - `program2` reads a program back from `Print.header`'s and
     `Print.impl`'s bodies (after their fixed heads `headerHead`,
     `implHead`; `header_eq`, `impl_eq`); `staticFuns` reads functions
     printed `static` (a prototype each, then the definitions) against a base
     program's declarations.
   - Checks (`Codegen/ParseChecks.lean`, compiled `#guard`s): the golden
     programs of `PrintChecks` read back; a left-nested sequence does not;
     the refused and context-typed texts. The kernel is not used: it
     evaluates the printer's string building far too slowly (`gen/TextCheck.lean`
     records the measurements).

7. **Allocation: `Stmt.alloc`, `Stmt.free` and the allocator oracle**
   (`Amcc/CSubset/*`, `Amcc/Alloc.lean`): a granted block is fresh by the
   store's counter, a refusal is `NULL`; the oracle on `verified-alloc`'s
   laws (vendored in `deps/verified-alloc/`, tag `v0.1.0`) is
   `Amcc.Alloc.ofValloc`, its routing `routeBySize`. The runtime
   (`runtime/amcc_alloc.h`) runs on the verified allocator's `alloc.h`
   (`runtime/valloc.h`, matching `deps/verified-alloc/alloc.h`); the client
   supplies the region source.
8. **The program logic, field-level footprints and the frame rule**
   (`Amcc/Logic/`, `Amcc/Lens.lean`), and the container proofs of the earlier
   exchange round (`Amcc/Containers/`), starting material for round 1's
   `Llist`, `Atree` and `Thash`.
9. **Round 1's front end and generator**: the records `sortfld`, `thash`,
   `llist`, `tary`, `xref`, `inlary min` and comments (`Amcc/Dmmeta.lean`,
   `Amcc/Ssim/Schema.lean`); the whole-schema generator (`Amcc/Gen/`,
   `amcc --ssim <spec> --out <dir>`); `amcc --parse-back`; the differential
   fuzzer (`Amcc/Gen/Fuzz.lean`, `scripts/fuzz.sh`).

Outside this directory, `spec/Store/C/Frame.lean`'s `execAt_frame` gained the
trap case (both runs stop with the same error; nothing to relate), and, for
host calls, a hypothesis that the program and statement call no host
(`callAt_frame`, `callAt_split` take `p.hostFree = true`; the data layer's is
`Footprint.dataLayer_hostFree`): the frame relation says nothing about the
trace and the host, on which a host call depends. For the guarded loop, `Frame.lean`
(`forLoopW_frame`) and `Logic.lean` (`forLoopW_mono`) gained the case.
