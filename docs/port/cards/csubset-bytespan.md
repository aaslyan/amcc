# Card: csubset-bytespan — read-only byte spans in CSubset (design note)

Status: implemented, 2026-10-31, on branch `port/csubset-bytespan` (phases
1–5; report `docs/port/reports/csubset-bytespan.md`). A CSubset card: it
changes the language, not a template. §7 took its defaults.

## 0. Why

Four pieces of work wait on one missing thing, a way to look at a run of bytes
whose length is known only at run time:

| waiting | needs |
|---|---|
| `Smallstr` copy functions (`SetStrptr`, `AddStrptr`, `AssignStrptr`, `CtorStrptr`, `Getary`; card `smallstr-strptr`) | a string's bytes in and out |
| generated ssim parsing and printing (`ReadStrptrMaybe`, `Print`) — reference data loaded as ssim records | scan a record's text |
| the FIX parser | scan `tag=value<SOH>` in a message buffer |
| the kernel's wire codecs (`mae::encode`, `parse_input`) | read a framed message |

CSubset today has fixed-size arrays (`Ty.arr t N`, `N` a literal) and
non-offsettable pointers. It cannot name "bytes `off` to `off + len` of this
array" when `off` and `len` are values.

## 1. The principle that decides the design

AMCC's proofs are cheap because CSubset has no pointer arithmetic, no address
of a local, and no aliasing beyond the prefix test on paths
(`Path.overlaps`); memory can then be read as tables and lists (the database
view) instead of reasoned about with separation logic. A span must keep that:

- **A span is a read-only window onto an existing array**, named by the
  array's access path, an offset and a length. It owns nothing and allocates
  nothing.
- **Nothing is written through a span.** Bytes are written through the array's
  own path (`a[i] = …`), as today. So a span adds no new way for two names to
  denote the same writable storage, and the frame rules stay prefix tests.
- **A span reads memory when it is read**, not when it is made (as a C pointer
  does): a write to the array between making a span and reading it is seen.
  Its footprint is the array's path; that is what frame lemmas need.

## 2. The language change

### 2.1 Type and value

- `ValTy.span` — a value type (locals, parameters, returns). No storage type:
  a span is never a struct field or an array element, so it never lives in
  the heap and needs no layout, no zero value and no `Abs` case.
- `Value.span (p : Path) (off len : Nat)` — `p` denotes an `arr (scalar u8) N`
  object; the value means bytes `off … off + len - 1` of it.

### 2.2 Expressions (all pure, all partial like `idx`)

| form | C | type | defined when (else `Err.span`) |
|---|---|---|---|
| `.spanOf l off len` | `amcc_span_of(&l, off, len)` | `span` | `l : arr u8 N` (an lvalue whose root is not a local, as for `addr`), `off + len ≤ N` |
| `.spanLen s` | `s.n` | `u32` | always |
| `.spanAt s i` | `s.p[i]` | `u8` | `i < len` |
| `.spanSub s off len` | `amcc_span_sub(s, off, len)` | `span` | `off + len ≤ s.len` |

`off`, `len`, `i` are `u32` expressions. There is no span literal and no
comparison of spans; equality, search and number parsing are library
functions written as ordinary bounded loops over `spanAt` (§4).

**Partiality is a proof obligation, not a run-time check**, exactly as for
`l[i]` today (`LVal.idx`, "the only partial operation"): the semantics returns
an error out of bounds, the printed C does no check, and every generated or
client function must be proved never to reach the error. A debug build may
compile the accessors with assertions (`-DAMCC_SPAN_CHECK`).

### 2.3 Where spans come from

- **A fixed array field:** `spanOf (row->name) 0 n` — a `Smallstr`'s bytes, an
  `Inlary` of `u8`.
- **A heap byte array:** a `Tary` of `u8` (its block is an `arr u8 cap`):
  `spanOf (*buf) 0 len`.
- **A buffer filled by the host:** the host (kernel glue, a FIX socket reader)
  copies a message into a program-owned byte array (a global or a `Tary`) and
  then calls the parser with a span of it. The copy is outside CSubset, in the
  trusted glue, as the trade and report handlers are today. No new host power
  is added: host calls still do not write the heap.

### 2.4 Printing

One shared header, emitted once per program that uses spans:

```c
typedef struct { const uint8_t *p; uint32_t n; } amcc_span;
static inline amcc_span amcc_span_of(const uint8_t *a, uint32_t off, uint32_t len)
  { amcc_span s = { a + off, len }; return s; }
static inline amcc_span amcc_span_sub(amcc_span s, uint32_t off, uint32_t len)
  { amcc_span r = { s.p + off, len }; return r; }
```

`spanOf l` prints its lvalue as an array (decays to `const uint8_t *`);
`spanAt s i` prints `s.p[i]`; `spanLen s` prints `s.n`. Pointer arithmetic
exists only inside these two helpers, which are fixed text, not generated per
program, and which the C-reading argument covers once.

## 3. What must be proved (the CSubset card's checklist)

1. **Syntax and semantics:** the type, value and four expressions;
   `evalExpr` cases; `Err.span` for the out-of-bounds cases.
2. **Well-formedness (`Wf`):** typing rules of §2.2; `spanOf`'s root is not a
   local (obligation 7, reused); `spanOf`'s lvalue has type `arr u8 N`.
3. **Printer and parser:** the forms and the header; `parse (print P) = P`.
4. **Agreement with C (`CReading`):** a well-formed program whose spans are in
   bounds means in C what it means in CSubset: `amcc_span_of` and
   `amcc_span_sub` make in-bounds pointers into the same array object (C17
   6.5.6), `s.p[i]` reads the byte `off + i`, and the struct is passed by
   value. Proved once for the two fixed helpers.
5. **Frame:** evaluating a span expression reads only the array's path; it
   writes nothing (`PWrites` of a span-only statement is empty). Every
   existing frame lemma survives because no statement writes through a span.
6. **The ripple:** every proof that matches `Value`, `ValTy` or `Expr`
   exhaustively gains a case (as `u8` did). This is the bulk; none of it is a
   decision. Do it module by module, building each.
7. **View rules:** `veval_spanAt` etc. on the database view: a span of a
   `Smallstr` field reads the string's bytes (`absRpascal`); a span of a
   `Tary` of `u8` reads its elements. Tactic: `veval_tac` learns the four forms.
8. **Differential test:** the fuzzer draws span operations over byte arrays
   (in and out of bounds), and the semantics and the compiled C agree on every
   defined one.

## 4. First users, in order (each its own card)

1. **`smallstr-strptr`**: `Getary` returns `spanOf row->f 0 n_f`; `SetStrptr`,
   `AddStrptr`, `AssignStrptr`, `CtorStrptr` copy from a span with a bounded
   loop (clipping at `N`, as `amc` does, recorded). Requirement properties:
   "after `SetStrptr(s)`, the value is `s` clipped to `N`"; "`Getary` returns
   exactly the value".
2. **`span-lib`**: generated library functions over spans, proved once:
   `span_eq`, `span_find_byte`, `span_parse_u64` (decimal, overflow-checked:
   the requirement property is stated in `Nat`), `span_parse_i64`.
3. **`ssim-read`**: `ReadStrptrMaybe` per field and per record, built from
   `span-lib`; the requirement property is the round trip with `Print`.
4. **FIX parser**: a generated tokenizer over a message span; then the
   field-by-field decoder generated from the dictionary.

## 5. Out of scope (and why)

- **Writable spans** (`span_mut`): would let two names write the same bytes;
  the frame rules would need ownership reasoning. Writes stay on the array.
- **Spans of other element types:** `u8` only, until a real user needs more.
- **A span stored in memory:** a span is a value; storing one would need a
  lifetime rule (the array could be freed). Callers keep offsets instead.
- **Strings as a separate type:** a string is a `Smallstr` (storage) plus
  spans (views); no third notion.

## 6. Estimate

The language change (§3, items 1–6) is the size of the `u8` addition: mostly
the ripple through exhaustive matches, two to four days of agent time with
the gates. View rules and the differential test add one to two days. Each
first user (§4) is then an ordinary template card.

## 7. Open questions (each with a default)

- Out-of-bounds: proof obligation only (default), or a checked trap in
  release builds too? Default: obligation only, matching `idx`; checks under
  `-DAMCC_SPAN_CHECK`.
- `u32` length cap (4 GiB) for spans: default yes, matching `Tary`'s 2^31
  bound and every buffer we expect.
- Should `spanOf` accept a `Smallstr` field directly and use its count
  (`spanOfStr row f`)? Default: no; `Getary` (a template function) does that,
  keeping the language unaware of templates.
