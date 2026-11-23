# CSubset: what you can write today

One page, kept current: every construct the verified C subset accepts, what it
rejects and why, and what is planned. Source of truth:
`Amcc/CSubset/Syntax.lean` (the forms) and `Amcc/CSubset/Eval.lean` (their
meaning). `scripts/c2cs.py` (in the exchange) rejects anything outside this
list with a `file:line:col` message.

## Supported

| area | what you can write |
|---|---|
| **integer types** | `uint8_t`, `uint32_t`, `uint64_t`, `bool` (unsigned; arithmetic wraps at the operand's width). C computes `uint8_t` arithmetic in `int`, so a `u8` operator is written with its result cast back, `((uint8_t)(a + b))`, `((uint8_t)(~a))`: the printer always does, and the parse-back refuses `uint8_t` arithmetic without the cast. Target assumption: 32-bit `int` (so `uint32_t` is not promoted); `Codegen.IntC` proves the printed operators agree with the semantics under it |
| **signed values** | as 64-bit words with explicit helpers: `cs_is_neg`, `cs_slt`, `cs_sle`, overflow-checked `+ - *` (`addOvf`, `subOvf`, `mulOvf`) |
| **structs** | named structs with scalar, array, struct and pointer fields |
| **arrays** | fixed size (`T a[N]`, `N` a constant), indexed by a `uint32_t` local; out-of-range is a proof obligation, not a run-time check |
| **pointers** | to structs and arrays (`T *` and `const T *`); `NULL`; `&` of a global or heap object; `p->f`, `(*p)[i]` |
| **read-only data** | `Program.ro` (read-only globals, `Root.ro`, `Store.ro` / `Mem.ro`, printed without `const` under a `// ro` marker so the host kernel can populate them at start) and `const T *` (`ValTy.cptr`) parameters, locals and return values; `T *` converts to `const T *` in initialisers, assignments, calls and returns, and the reverse is refused; `&` of a read-only global or through a `const` pointer has type `const T *`; writing to a read-only root is refused both statically (`Wf`) and dynamically (`Err.roWrite`), and every statement and call preserves `ro` (`execStmt_ro`, `callAt_ro`) |
| **byte spans** | `amcc_span`, a read-only window onto a `uint8_t` array (global, field or heap): `amcc_span_of(a, off, len)`, `amcc_span_sub(s, off, len)`, `(s).p[i]`, `(s).n`; as parameters, locals and return values, never stored; out of bounds is a proof obligation (checked under `-DAMCC_SPAN_CHECK`); bytes are written through the array, never through a span (card `csubset-bytespan`; the exchange's `c2cs` does not read them yet) |
| **heap** | allocation and free (`malloc`/`free` shape) through the verified allocator; refusal handled (`NULL`) |
| **operators** | `+ - * / %`, `& | ^ ~`, `>> <<`, `== != < <=` (and `> >=` via `c2cs`), `&& || !`, casts between the integer types, `c ? a : b` |
| **statements** | assignment, `if`/`else`, blocks, `return`, function calls (as statements: `x = f(…);` or `f(…);`) |
| **loops** | `for (i = 0; i < n; ++i)` with `n` fixed at entry; the same with an extra guard (`&& cond`), which covers "walk until NULL"; a cursor walk bounded by the index's count field, provable on the database (`Amcc/View/Count.lean`: `veval_cnt`, `vexr_walk`) |
| **functions** | parameters and locals of scalar or pointer type; one return value; no recursion (callees are defined first) |
| **outside world** | host calls (`me_emit`-style callbacks: recorded on a trace, no heap effect); `trap(code)` to stop |
| **data structures** | everything AMCC generates from a schema: pools, lists, red-black trees, hash tables (unique), heaps, arrays, inline arrays, up-pointers, `rpascal` strings (Init, N, Max, Add), with proofs |

## Not supported, and why

| construct | why not |
|---|---|
| **pointer arithmetic** (`p + 1`, `p[i]` on a pointer) | would make memory aliasing undecidable by a prefix test; every proof would need separation logic (the VST cost) |
| **`&` of a local** | same: locals would become aliasable |
| **function pointers** | calls would no longer have a known callee; the call-graph and frame arguments break |
| **recursion, `while (1)`, `goto`** | every program terminates by construction; loops are bounded |
| **side effects inside expressions** (`a[i++]`, `f(x) + g(y)`) | expressions are pure; `c2cs` splits them into statements |
| **floats** | not needed for integer prices; their C semantics is a large separate model |
| **unions, bit-fields** | not yet needed; tagged unions are planned only when a real design needs them |
| **structs passed or returned by value** | planned (small, when needed) |
| **`switch`** | planned; until then nested `if`s |
| **native signed integers** (`int64_t` arithmetic) | planned (prices that can be negative, O-5); until then the helpers above |
| **writable spans, spans of other element types, a span stored in memory** | writes stay on the array, so aliasing stays a prefix test; a stored span would need a lifetime rule (`docs/port/cards/csubset-bytespan.md` §5). String copy and parsing are library code over read-only spans (cards `smallstr-strptr`, `span-lib`) |
| **threads, atomics, I/O** | stay outside, in host C/C++ (the kernel), modeled in TLA+ |

## How it grows

A missing construct is added as a CSubset card (semantics, printer and
parse-back, well-formedness, agreement with C, proof rules, the ripple through
existing proofs), when real code needs it. Additions that keep the
no-aliasing rule (everything planned above) leave every existing proof's
meaning intact and make only the programs that use them pay for them;
additions that break it (the "why not" rows) are not planned.

## Library functions over spans

Fixed functions, printed into a program that calls them
(`SpanLib.withLib`), each with a call specification proved once
(`Amcc/View/SpanLib.lean`, card `span-lib`; `docs/API.md`):

| function | returns |
|---|---|
| `bool span_eq(amcc_span a, amcc_span b)` | same length and same bytes |
| `uint32_t span_find_byte(amcc_span s, uint8_t c)` | index of the first `c`, or `s.n` |
| `bool span_parse_u64_ok(amcc_span s)`, `uint64_t span_parse_u64(amcc_span s)` | one or more decimal digits, value below 2^64; the value (`0` if not) |
| `bool span_parse_i64_ok(amcc_span s)`, `uint64_t span_parse_i64(amcc_span s)` | optional `-`, one or more digits, value in [-2^63, 2^63); the value in two's complement (`0` if not) |

A parser is a predicate and a value, called one after the other: a function
returns one scalar, and every `u64` is a valid parse, so there is no
sentinel. No `+`, whitespace or hexadecimal; narrow the span with
`amcc_span_sub` first.

The ssim library (card `ssim-read`, `Gen/SsimLib.lean`, printed in by
`SsimLib.withLib`): `ssim_skip_ws`, `ssim_find_ws`, `ssim_find_unsafe`
(spans), and `ssim_put_u64`, `ssim_put_i64`, `ssim_put_str`, which write
into a caller's line `uint8_t (*out)[1024]` through the pointer (the bytes
are written through the array, as everywhere). Their call specifications,
and `span-lib`'s, are proved on memory as well (`Gen/SpanLibMem.lean`,
`Gen/SsimLibProof.lean`, `Gen/SsimPrint.lean`).

## Bit-scan and mask library

Fixed functions over 64-bit unsigned words, printed into a program that calls
them (`BitLib.withLib`, `Amcc/Gen/BitLib.lean`), with call specifications
proved once (`Amcc/Gen/BitLibProof.lean`, card `csubset-shl`; `docs/API.md`):

| function | returns |
|---|---|
| `uint32_t amcc_ctz64(uint64_t x)` | index of the lowest set bit (`64` when `x = 0`) |
| `uint32_t amcc_fls64(uint64_t x)` | one past the highest set bit (`0` when `x = 0`) |
| `uint64_t amcc_pow2_64(uint32_t k)` | `2^k` (precondition `k < 64`) |
| `uint64_t amcc_mask_hi64(uint32_t n)` | top `n` bits set, `2^64 - 2^(64 - n)` (precondition `n ≤ 64`) |

