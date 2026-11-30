# AMCC vs `amc` — where they differ, and why

*Grounded in `~/openacr-mine` (dmmeta @ 2026-06-09). Every claim below cites
the file it was read from.*

`docs/GOALS.md` says AMCC should differ from `amc` **only where a proof
demanded it, and the difference should be written down.** This is that
document.

It is in three parts, and the third matters as much as the first: places where
`amc`'s approach could not be justified formally, places where AMCC is
*weaker* because of a restriction we chose, and places where `amc` simply does
more than we have attempted. A divergence list that only contained the first
would be advocacy, not analysis.

---

## 1. Where a proof obligation forced a different design

### 1.1 `XrefMaybe` is not atomic (round 1's generator: all or nothing, §4.8)

**The strongest finding, and it is visible in the generated code**
(`cpp/gen/abt_gen.cpp`):

```c
bool abt::targsrc_XrefMaybe(abt::FTargsrc &row) {
    abt::FTarget* p_target = abt::ind_target_Find(target_Get(row));
    if (UNLIKELY(!p_target)) return false;          // ① parent not found
    c_targsrc_Insert(*p_target, row);               // ② linked into parent
    if (!ind_targsrc_InsertMaybe(row)) return false; // ③ duplicate key
    row.p_target = p_target;                        // ④ up-pointer set
    return true;
}
```

When ③ fails, the row is **already** in the parent's `Ptrary` from ②, and its
up-pointer is **not** set, because ④ never runs. So a failed cross-reference
leaves a row that is half-linked and whose back-pointer is null.

`amc` is explicit that recovery belongs to the caller — `txt/exe/amc/xref.md`
says "In this case, the child record should be deleted." So the invariant *a
record is either in every index or in none* is not maintained by `XrefMaybe`;
it is a contract between the generated function and whoever calls it, carried
in prose.

**AMCC's design instead:** prepare/commit (`Amcc/Spec/Algebra.lean`). Every
structural failure mode is a pure query — parent not found, duplicate key,
parent index full — and out-of-memory becomes one via per-index `reserve`. So
*prepare* decides everything that can fail and *commit* cannot fail. The
failure path never reaches commit, so **there is nothing to undo and no
unwind path to get right**.

This is not a bug in `amc`: it is a deliberate trade, and it costs nothing in
the common case. But it is a correctness obligation that cannot be discharged
from the generated code alone, and that is the difference.

### 1.2 Double-delete is detected at runtime, not prevented

`cpp/amc/tpool.cpp` generates:

```c
void $name_FreeMem($Parent, $Cpptype &row) {
    if (UNLIKELY(row.$name_next != ($Cpptype*)-1)) {
        FatalErrorExit("$ns.tpool_double_delete  pool:$field  comment:'double deletion caught'");
    }
    row.$name_next = $parname.$name_free;   // insert into free list
    $parname.$name_free = &row;
}
```

Two observations.

**Double-free is possible and is handled by aborting.** The guard is real
engineering — it turns silent corruption into a diagnosable crash — but it is
detection, in production, not prevention.

**The sentinel is `($Cpptype*)-1`.** An integer-to-pointer conversion producing
a value that points at no object. In C this is implementation-defined at best;
the standard gives no meaning to such a pointer beyond that it need not be
valid. `amc` only ever compares it, which works on every real target, but it
is not a value a conforming program can construct.

**AMCC's position:** the subset has no integer-to-pointer conversion, so that
sentinel is *inexpressible*. Freeing is total, and double-free is ruled out by
the pool's representation invariant (`Amcc/Spec/Pool.lean`): `free_nodup` says
no slot appears twice on the free list, and it is carried in the heap *type*,
so a pool that violates it is not merely incorrect — it is unrepresentable.

### 1.3 Reftype compatibility is enforced by a hand-written pass

`cpp/amc/checkxref.cpp` is a C++ pass that rejects, for instance, an xref on a
deletable ctype that has no `cascdel`:

```cpp
static void CheckXref_Nocascdel(amc::FXref &xref) {
    if (xref.p_field->reftype != dmmeta_Reftype_reftype_Upptr
        && xref.p_field->reftype != dmmeta_Reftype_reftype_Count
        && CanDeleteQ(*xref.p_field->p_ctype)
        && !xref.c_nocascdel) {
        prerr("amc.need_cascdel" ...);
```

These are genuine obligations — without a `cascdel`, deleting a parent leaves
dangling references. But they are encoded as an ad-hoc pass with a hand-written
reftype exclusion list. Adding a reftype means remembering to update it, and
nothing checks that you did.

**In AMCC these are typing obligations.** The sharpest case is stable
addresses: `Amcc/Spec/Pool.lean`'s `alloc_frame` says allocation does not
disturb live records, and `moving_not_stable` proves a *moving* pool cannot
satisfy it. So a structure requiring stability **cannot be instantiated over
`Tary`** — the proof does not typecheck. `Lary` has 390 uses and `Ptrary` 136,
so this is the most common structural dependency in the schema, and it is the
one `amc` leaves to convention.

### 1.4 Nothing is stated about what the generated code does

`amc` emits the code. It does not emit, and does not have, a statement of what
the code guarantees. This is the premise of AMCC rather than a criticism of
`amc`'s engineering — but it is the largest difference, and everything above
is downstream of it.

---

## 2. Where AMCC is weaker, because of a restriction we chose

### 2.1 ~~Index-linked free list~~ — resolved

This entry recorded a divergence that turned out to be unnecessary, and the
correction is worth keeping because the mistake is instructive.

The emitted pool used `uint32_t` slot indices plus a `_slot` field so that
`Free(E *p)` could recover an element's index. The stated reason was that
`CSubset.Index` has no arithmetic, so `&g.f[_i + 1]` — needed to link element
`i` to element `i+1` — cannot be written.

That reasoning assumed the free list had to be built **forwards**. It does
not. Building it backwards with a running pointer needs no arithmetic:

```c
for (_i = 0; _i < N; ++_i) { g.f[_i]._freenext = _prev; _prev = &g.f[_i]; }
g.f_free = _prev;
```

The order of a free list is not observable, so the reversal costs nothing. The
emitted pool now uses **pointer links with a `NULL` empty-list sentinel,
exactly as `amc` does**, and the `_slot` field is gone.

The lesson: a claimed limitation of the subset should be checked against what
the subset can actually express before it is designed around.

### 2.2 Fixed capacity, still, in the emitted pool

The emitted pool is over an `Inlary` — a bounded inline array. `amc`'s `Tpool`
grows, taking blocks from a base pool
(`blocksize = BumpToPow2(64 * sizeof(T))`, `cpp/amc/tpool.cpp`).

The semantics now has a heap, `NULL`, runtime-sized storage and runtime loop
bounds, so growth is expressible; the statements that would let generated code
allocate (`Stmt.alloc`/`Stmt.free` and the allocator oracle) are not written
yet. This is unfinished work, not a design position.

### 2.3 No multithreaded free

`amc` generates a CAS-based free path when `mtfree` is set
(`cpp/amc/tpool.cpp`). AMCC has no concurrency model at all, and adding one
would be a substantially larger project than everything here.

---

## 3. What `amc` does that AMCC has not attempted

Stated plainly so the comparison is not read as parity.

- **Storage providers**: `Lary` (390 uses), `Ptrary` (136), `Tary` (69),
  `Tpool` (40), `Lpool`, `Blkpool`, `Delptr`, `Malloc`, `Sbrk` — AMCC emits
  one, over `Inlary`.
- **Access patterns**: `Bheap`, `Atree`, `Count`, and a cursor for every access
  pattern, plus seven of `Llist`'s eight flavours. AMCC emits `Llist`'s `zdl`
  and a fixed-capacity `Thash` — `Llist`'s two linking laws are proved;
  `Thash.FindCorrect` is stated and not yet proved.
- **Cross-references** — the centre of the library. AMCC models them
  (`Amcc/Spec/Algebra.lean`) and emits none.
- **The ssim layer** entirely: `acr`, query mode, `ssimfile` loading,
  `Print`/`ReadStrptrMaybe`, `CopyIn`/`CopyOut`. AMCC's schemas are Lean terms
  by construction.
- **Scale**: the `amc` namespace alone generates ~54,000 lines across 130
  ctypes and 660 fields.

### 2.4 `Llist` membership is a stored flag, not the `(T*)-1` sentinel

`amc`'s `InLlistQ` is `row.$xfname_next != ($Cpptype*)-1` — the same
unconstructible pointer §1.2 records for the pool's double-delete guard. Every
one of `amc`'s eight list flavours needs a not-in-list marker, so this is not
specific to any of them.

The subset has no integer-to-pointer conversion, so AMCC's element gains one
generated `bool` instead. The cost is one byte per element against `amc`'s
zero. The return is that "is this row in the list" is a fact stored in the
program's own value domain, so `Insert`'s and `Remove`'s idempotence guards are
statements about the store — `Templates/Llist.lean`'s `insert_noop` and
`remove_noop` — rather than about implementation-defined behaviour.

AMCC also emits only the `zdl` flavour of the eight (zero-terminated,
doubly-linked, head insertion). Circular is ruled out by the same sentinel
problem; singly-linked is not, but `amc`'s singly-linked `Remove` scans from
the head to find the predecessor, which makes it O(n) and makes the unlink
argument a statement about a scan. The other seven are unattempted work, not a
design position.

### 2.5 `Llist.RemoveAll` and `qLast` (card `llist-rest`)

`RemoveAll` calls `RemoveFirst` as many times as the list's count, where
`amc` walks the list once and resets each row. The end state is the same
under §2.4's flag: every row that was in reads `next = prev = NULL`,
`in = false`, and the owner is empty; the cost is O(n) either way, with a
few more writes per row. Reusing a proved call keeps the proof a loop
invariant (`rep_removeAll`). `qLast` returns a pointer, where `amc` returns
a reference; on an empty list it returns `NULL` instead of dereferencing
one, and its specification, like `amc`'s use, takes the list non-empty only
in that it says what `qs.getLast?` is.

### 3.0 `Upptr` is exposed as four functions, not a public member

`cpp/amc/upptr.cpp` is nineteen lines: it declares the member
(`InsVar(R, field.p_ctype, "$Cpptype*", "$name", ...)`) and generates one
function, `Init`, whose body is `$parname.$name = NULL;`. There is no getter —
the member is public C++, and the cross-reference code assigns it inline
(`row.p_target = p_target;`, quoted in §1.1).

AMCC emits the member too (`Dmmeta.fieldTy` lowers `Upptr` to a pointer field,
so `row->p_level` still works), plus `Init`, `Get`, `Set` and `Q`. The extra
three are a divergence in *surface*, and the reason is this project's rather
than `amc`'s: a function is where a proof obligation can be attached.
`Templates/Upptr.lean` proves read-back (`get_set`) and frame — a `Set`
through one row is invisible through any non-overlapping path — and neither
statement can be made about a bare member assignment, because there is no
generated function to make it about.

The cost is four function symbols per up-pointer where `amc` emits one.

### 3.2 `Thash` has a fixed bucket array, a mask for a hash, and a bounded walk (the earlier template; round 1's grows, §4.5)

Three separate divergences, all in one template, and worth separating because
only one of them is a design position.

**Fixed capacity: no rehash, no growth.** `amc`'s `Thash` keeps its buckets in
a `Tary` and grows them through `$name_Reserve`, rehashing every element.
AMCC's bucket array is an inline array of a size the schema declares
(`dmmeta.inlary`), so the load factor rises without bound and nothing is ever
rehashed. This is §2.2's gap again — `Stmt.alloc`/`Stmt.free` and the allocator
oracle are not written, so nothing generated can allocate — and it is
**unfinished work, not a position we would defend**.

**The hash is a mask.** The subset has no division and no shifts, so
`key % nbuckets` is inexpressible. `key & (NB-1)` is, and it is the same
function when `NB` is a power of two, which the generator therefore requires
and refuses schemas without. Against `amc` this costs the freedom to pick any
bucket count, and it costs whatever a real hash function would buy on
adversarial keys — AMCC indexes the key directly, so keys that agree modulo
`NB` all collide. That is a genuine weakness for a general-purpose index.

**The chain walk is bounded.** There is no `while` and no `break` in the
subset: the only loop is `forN` with a bound read once, before the first
iteration. A hash chain has no static length, so `Find` and `Remove` run `CAP`
iterations — the declared element capacity, an upper bound on any chain — with
the body guarded so that it does nothing once the chain ends. Functionally that
is `amc`'s walk; operationally it is O(CAP) where `amc` is O(chain). This one
follows from Phase 0's decision that every loop must have a literal bound,
which is what makes `execStmt` total, so it is the cost of the design rather
than an oversight.

What is proved about the template is the count and the two idempotence guards.
`FindCorrect` and `BucketInRange` are stated and owed; see `Amcc.lean`'s "Still
open".

### 3.1 The pretty-printer is unverified

`MilestoneTheorem` (`Amcc/Templates/ArrayTableInsert.lean`) is closed: for
every well-formed schema, the generated table simulates the abstract map. It
certifies the **AST** — the `CSubset.Program` that `genC` builds — under
`CSubset`'s semantics.

`Amcc/Codegen/Print.lean` turns that AST into C text, and **nothing is proved
about it.** It is covered by byte-for-byte goldens (`Codegen/PrintChecks.lean`)
and by `scripts/smoke.sh`, which compiles the printed C with
`cc -Wall -Wextra -Werror` and diffs its answers against the Lean semantics on
the `ArrayTableChecks` call sequences. That is a differential test, not a
proof: it covers the schemas and the call sequences it was given.

So the honest statement of what AMCC currently certifies is *"the generated
AST implements a map"*, plus *"the printer agrees with the semantics on the
cases we ran"*. The gap between those two is the printer.

Two pieces of C's reading are proved rather than tested. `Codegen.SpanC`
reads the span helpers in a model of C17 pointers. `Codegen.IntC` reads the
infix integer operators, `~`, `!` and the casts in a model of C17's integer
rules (promotions, the usual arithmetic conversions, unsigned wrap, signed
overflow undefined; target: 32-bit two's-complement `int`): on operands that
are the semantics' values, C's result is defined and is the semantics'
result. That needs the printer's `(uint8_t)` cast on every `u8` arithmetic or
bitwise operator (`Print.wrapU8`): C computes `a + b`, `a - b`, `a * b`, `~a`
on `uint8_t` in `int`, so before the cast `(a - b) < c` and `(a + b) >> 1u`
meant something else in C (`IntC.old_sub_lt`, `old_add_shr`;
`scripts/u8-fuzz.sh` catches the old printer on about a fifth of random
calls). `Parse` refuses a `u8` operator printed without the cast, so the
per-file parse-back check covers it for every shipped file.

**What would discharge it.** A formal semantics for the fragment of C the
printer targets, and a theorem that `Print.program p` denotes what
`execStmt p` computes. That is a substantially larger project than everything
above it — it means committing to a C semantics — and the usual middle path is
to shrink the trusted base rather than eliminate it: prove the printer
*injective* and its output *reparseable* into the same AST, which turns "the
printer is correct" into "the C compiler agrees with our reading of C". Per
`docs/GOALS.md`, difficulty is not grounds for carving this out permanently.
It is owed.

### 3.3 The output is split into `.h` and `.c`, not `.h` and `.cpp`

`amc` emits `include/gen/<ns>_gen.h` and `cpp/gen/<ns>_gen.cpp` (plus an
`<ns>_gen.inl.h` for the inline bodies). AMCC now emits the same two-file
layout — the same banner shape, `#pragma once` as the include guard, struct
definitions and the database global's `extern` and one prototype per function
in the header; the header's `#include` first, the global's definition and the
bodies in the implementation — but names the second file `<name>_gen.c`.

**Why.** `docs/GOALS.md` puts AMCC in C rather than C++ by design ("same API
shape, same operation vocabulary, same reftypes — in C rather than C++"), and
the C subset has no member functions, no references and no overloading, so
there is nothing in the emitted text that a C++ compiler would accept and a C
compiler would not. Naming it `.cpp` would misdescribe the contents. There is
no `.inl.h`: `amc` needs one because it marks small accessors `inline` in the
header, and the subset has no `inline` — every function has exactly one
definition, in the implementation file.

**What would discharge it.** Nothing; this one is a consequence of the C target
and is expected to stay. It is recorded because a reader comparing directory
listings should not have to guess whether the missing `.cpp` means a missing
feature.

### 3.4 The header/implementation split is proved; the *rendering* still is not

The partition itself is an AST operation (`Amcc/Codegen/Split.lean`) and
`split_partition` proves the two halves together carry exactly the input's
declarations, with `split_protos_match` proving every body has a prototype and
every prototype a body. That was deliberate: a printer bug produces text that
fails to compile, but a *partition* bug produces two files that each compile
and a symbol that exists in neither — a failure the C toolchain only notices at
link time, and only if something calls it.

What is **not** proved is that `Print.header` and `Print.impl` render those
declarations faithfully — that the prototype the header carries has the same
signature as the body the implementation carries, as *text*. That is the same
gap as §3.1 and has the same discharge; until then, `scripts/smoke.sh` compiles
the two files together, and separately compiles a translation unit that
includes only the header, so a header that does not stand alone fails visibly.

**What would discharge it.** §3.1's theorem, applied twice: if
`Print.funDef fd` and `Print.funProto fd` both denote `fd`, then a prototype
that disagrees with its body is unreachable. A cheaper partial measure, worth
having on its own, is to prove `Print.funSig` is the shared prefix of both —
the printer is already written that way, so it is a statement about the code as
it stands rather than a redesign.

### 3.5 The front end reads four record types, not two hundred

`Amcc/Ssim/` reads `amc`'s ssim tuple format — the grammar of `txt/ssim.md`,
`algo::PickSsimQuoteChar`'s quoting rule and `algo::_PrintQuotedChar`'s escapes,
transcribed rather than approximated. What it reads *into* is much smaller than
what `amc` reads:

- **Four record types**: `dmmeta.ctype`, `dmmeta.field`, `dmmeta.inlary` and
  `amcc.root`. `data/dmmeta` alone has over a hundred ssimfiles, and `amc`
  consumes most of them. Every other tuple head is **rejected**, not skipped.
- **Eight of the thirty-five reftypes** — the ones a template or the storage
  lowering can act on. The other twenty-seven are rejected by name, with a message
  that distinguishes "no such reftype" from "AMCC cannot emit that yet". This
  is `docs/GOALS.md`'s standing rule applied to the front end: the reader must
  never run ahead of the generator, because a schema that parses and cannot be
  emitted is worse than one that does not parse.
- **`amcc.root` is ours.** `amc` designates the database ctype by the
  `<ns>.FDb` convention inside a namespace declared by `dmmeta.nsdb`. AMCC's
  `Dmmeta.Db` has no namespaces — a schema is a flat list of ctypes with one
  named as the root — so reusing `dmmeta.nsdb` would mean reading its `ns:`
  key as a ctype name. A head under our own namespace says what is happening
  instead of pretending to a compatibility that is not there.

**What would discharge it.** Reading more of `data/dmmeta` is not the
discharge; emitting more of what it describes is, and the reader should follow
one reftype at a time behind the templates. `supported` in
`Amcc/Ssim/Schema.lean` is the single list to extend, and it is deliberately
in one place so the gap stays countable.

### 3.6 The reader is unverified, and the round trip is what stands in

`Amcc/Ssim/` has no theorem about it. That matters more than the printer's
unverified status (§3.1), and in the opposite direction: a **back-end** bug
produces C that fails to compile or fails the differential test, but a
**front-end** bug produces a schema the user did not write, which
`Dmmeta.check` then accepts, every theorem proves about, and every smoke test
passes. The result is certified code against the wrong specification, with
nothing anywhere to notice.

What stands in for a proof is the round trip, run in both directions and
kernel-checked:

- `Db → text → Db` (`Amcc/Ssim/Checks.lean`, `rfl`) for every schema the
  templates are proved about, so a schema written as ssim and the same schema
  written as a Lean term are the same input to every theorem here;
- `text → Db → text` on hand-written text, in Lean and again over
  `scripts/ssim/*.ssim` in `scripts/smoke.sh`, which also diffs the
  checked-in text against what the built-in schema prints to — without that
  second diff the round trip would only say the reader and the printer agree
  with each other.

A reader that drops an attribute, mis-splits a quoted value or coerces a name
cannot survive those, because the printer has no way to invent back what the
reader threw away. It is not a proof: it says the pair is invertible on the
inputs given, not that either half means what `amc` means.

**What would discharge it.** A grammar for the tuple format and a theorem that
`printFile ∘ parseFile` is the identity on strings the grammar accepts, with
`parseFile ∘ printFile` the identity on tuples — the round trip promoted from
examples to a statement quantified over inputs. That is a self-contained
project and much smaller than §3.1's, because it needs no C semantics: both
sides are AMCC's own.

### 3.7 `Smallstr`: what `strict` enforces, and why only `rpascal` is safe to prove

`dmmeta.strtype` has three values and `data/dmmeta/smallstr.ssim` uses all
three — `rightpad` 83, `leftpad` 37, `rpascal` 20. AMCC will implement
`rpascal` first, and this entry is why.

**The three abstractions.** For a field of declared length `N` over a byte
array `ch`, the value the C sees is:

- **`rpascal`** — the count is **out of band**. `cpp/amc/smallstr.cpp` emits
  `u8 ch[N+1];` *and a separate* `u8 n_ch;`, and `ch_N` reads `n_ch`
  directly. So `abs(ch, n) = ch[0 … n]`, and the representation invariant is
  `n ≤ N`. (An earlier revision of this entry put the count in `ch[N]`, which
  is the classic Pascal-string layout but not the one `amc` generates; the
  correction is `Templates/Smallstr.lean`'s `RpascalInv`.) **Injective**: two
  representations agreeing on the count and on that many bytes are the same
  value, and every value of length ≤ N has exactly one canonical
  representation. `Templates.Smallstr.absRpascal_encode` is the read-back law,
  proved, with no side condition; `encodeRpascal_injective` is the same fact
  the other way. That invariant is a `RepInv` clause every write must
  preserve, which is the same shape as `CSubset.Chain`'s `Counted` and reuses
  the same machinery.
- **`rightpad`** — `abs(ch) = ch` with trailing `pad` bytes removed.
  `amc`'s generated `ch_N` is literally
  ```c
  ret = 10; while (ret>0 && parent.ch[ret-1]==u8(0)) ret--;
  ```
  (`include/gen/algo_gen.inl.h`, `algo::ch_N(const algo::RnullStr10&)`).
- **`leftpad`** — the mirror image, `pad` bytes removed from the front.

**Neither padded form is injective**, and that is the blocker. `"ab"` and
`"ab "` have the same representation under `rightpad` with `pad = ' '`, so
`abs` has no inverse and a read-back law — *`Get` after `Set` returns what was
set* — is **false** as stated. There is no way to write the law honestly
without knowing what rules out the ambiguous values.

**What `strict` actually does — and it is not that.** Read from
`cpp/amc/smallstr.cpp`, `CheckSmallstr`. Every use of `smallstr.strict` guards
a **naming-convention** check:

1. the numeric suffix in the ctype name must equal the declared length
   (`amc.badsuffix`);
2. for a `numstr`, the ctype name must start with the prefix the
   `strtype`/`pad` pair implies — `RspaceStr`, `LspaceStr`, `LnumStr`,
   `LnullStr`, `RnullStr` (`amc.numstr_badprefix`);
3. for a `numstr`, the base encoded in the ctype name must match
   `numstr.base` (`amc.badbase`).

**`strict` says nothing about values.** It constrains identifiers so a reader
can tell what a type is from its name. The two value-level checks in that
function are *not* guarded by `strict` at all:

- `ValidRnumPadQ` — a `rightpad` pad character may not be confusable with a
  digit (`amc.invalidpad`);
- a `numstr` may not be `rightpad` with pad `'0'` (`amc.rightpad_insanity`).

Both protect *numeric parsing*, not injectivity. And the generated writer does
not help either: `ch_SetStrptr` for a `rightpad` type copies `min(len, N)`
bytes and zero-fills the rest, with the comment "If RHS is too large, it is
silently clipped" — it neither rejects nor detects a value ending in the pad
byte.

**Conclusion.** In `amc`, a `rightpad`/`leftpad` smallstr **is** a lossy
representation, by design and without a guard. The honest statement of a
read-back law for those two therefore needs a side condition on the value —
"does not end in `pad`" for `rightpad`, "does not begin with it" for
`leftpad` — and that condition is AMCC's to state, because `amc` does not
state it anywhere. That is a design decision, not a transcription, so it is
deferred rather than guessed.

**What would discharge it.** Either the side-conditioned law, with the
generated `Set` rejecting or normalising ambiguous values and the divergence
from `amc`'s silent clipping recorded here; or a proof that the values
actually stored in the corpus never end in the pad, which would make the side
condition vacuous in practice and is checkable with the conformance harness.
The first is honest and diverges; the second is weaker and does not. The
choice is a later round's; nothing here picks between them.

**The witnesses are checked, not asserted.** `Templates/Smallstr.lean` states
all three abstractions, and the two that are owed carry a concrete pair:
`rightpad_ambiguous` exhibits `"a "` and `"a"` at capacity 2 with the same
bytes, and `leftpad_ambiguous` exhibits `"01"` and `"1"` at capacity 2 with
`amc`'s own `pad:"'0'"`. `absRightpad_encode_fails` and
`absLeftpad_encode_fails` are the read-back law failing on them. So the claim
"neither padded form is injective" is a proved fact in the build rather than a
paragraph, and `hasReadBack` is the single Boolean a future arm has to answer.

### 3.8 `Smallstr`: what is emitted and proved, and what is not

`u8` is in the C subset (`ScalarTy.u8`, its literals, casts and printer
spelling), so `Dmmeta.fieldTy` lowers every `Smallstr` field to its array:
`uint8_t f[N+1]` for `rpascal`, `uint8_t f[N]` for the padded shapes, as
`amc` sizes them. The checker keeps `amc`'s 255 ceiling on an `rpascal`
length (the count is one byte).

**Emitted and proved, `rpascal` only** (`Templates/Smallstr.lean`,
`Gen/SmallstrProof.lean`): the count byte `n_f` on the row, and
`C_f_Init`, `C_f_N`, `C_f_Max`, `C_f_Add`. Their call specifications are
stated on `Rep f N m o v` (the row holds the string `v`, `|v| ≤ N`) and
registered for every field of every schema; `Add` is proved in both outcomes,
and its requirement properties are proved too: on a full string it changes
nothing, it never alters the bytes before the count, and `N` after it is one
more (in `Nat`). Two departures, in the template: `Max` is a function
returning `N` (`amc`: an enum constant), and `Add` copies the count into a
`u32` local before indexing (a subscript must be one).

**Not emitted:**
- operations on padded strings (`rightpad`, `leftpad`): they are storage
  only; their read-back law needs a side condition `amc` never states (§3.7);
- `AssignStrptr`, `CtorStrptr`, `ReadStrptrMaybe`, `Print` (§3.9);
  `Getary`, `SetStrptr`, `AddStrptr` are emitted since card
  `smallstr-strptr` (§3.9);
- a view-level field rule: the database view (`Amcc/View/`) models scalar
  fields only, so a client reasons about a string through the call
  specifications above, not through `vcall_*`.

### 3.9 `Smallstr`: the span functions (card `smallstr-strptr`)

`Getary`, `SetStrptr`, `AddStrptr` are emitted and proved for `rpascal`
fields (`Gen/SmallstrStrptr.lean`), over the read-only span of card
`csubset-bytespan`. Where they depart from `amc`:

- **Clipping is kept.** `SetStrptr` and `AddStrptr` silently clip at `N`, as
  `amc`'s do; the call specifications state it (`s.take N`,
  `(v ++ s).take N`). `amc`'s comment on `AddStrptr` says it dumps core in
  debug mode when there is no room; its code does not, and neither does
  AMCC's.
- **`Getary` returns `amcc_span`** (read-only), not `aryptr<char>`
  (writable): bytes are written through the array, never through a span.
- **`AddStrptr` copies with a forward byte loop, not `memcpy`.** A source
  that overlaps the bytes written is undefined in `amc` (`memcpy` with
  overlap) and defined, but not specified, in AMCC. The specification covers
  every source apart from the row's array, and a source in it that lies
  within the value (self-append through `Getary`) or past it. `SetStrptr`'s
  forward loop is `amc`'s and is specified for every source.
- **The clip subtracts.** `AddStrptr` clips with `n < N - k` (`k ≤ N`)
  rather than `amc`'s `k + n > N` in `int`, so a span of any `u32` length
  cannot wrap the comparison.
- **`AssignStrptr`, `CtorStrptr` are not emitted**: in `amc` they are a C++
  `operator=` and a constructor (only for a ctype with one field) whose body
  is `SetStrptr`; C has neither form, and a client calls `SetStrptr`.
- `ReadStrptrMaybe`, `Print`: parsing and printing, card `ssim-read`
  (§3.10).

### 3.10 ssim lines: `ReadStrptrMaybe` and `Print` (card `ssim-read`)

A ctype with a `dmmeta.cfmt` record (`printfmt:Tuple`, `read:Y`, `print:Y`
only; other forms are rejected) gets a line reader and printer
(`Templates/Ssim.lean`). Where they depart from `amc`'s `GenRead`/`GenPrint`
and `algo_lib`:

- **Numbers are strict.** One or more decimal digits (after a `-` for
  `i64`), value within the field's width. `amc`'s `u8/u32/u64/i64_ReadStrptrMaybe`
  skip whitespace, accept `+` and `0x`, stop at the first non-digit (trailing
  junk accepted), read the empty string as `0` and saturate on overflow;
  AMCC rejects all of these, since a reference value out of range or
  malformed must not load silently.
- **The unquoted subset.** A string value is read only if every byte is in
  `amc`'s quote-safe set (`a-z A-Z 0-9 _ ; & * ^ % $ @ . ! : , + / -`), or
  it is exactly `""` or `''` (the empty string). Quoted values with escapes
  are rejected, as is any byte `amc` would quote; the printer returns `0`
  (refuses) for a row holding such a byte, where `amc` would quote it. A
  follow-up card can add quoting if a reference file needs it.
- **`bool` reads `Y N 1 0`** (`amc` also reads `yes no true false on off`);
  printing is `Y`/`N`, as `amc`'s.
- **The row is reset before the attributes are read**: every readable field
  to `0`, `false` or empty, what `amc`'s loaders do by reading into a newly
  constructed row; `amc`'s `ReadStrptrMaybe` alone leaves absent fields as
  they were. A tag mismatch leaves the row untouched in both. AMCC has no
  `dflt` (defaults are zero/empty).
- **Tokens are runs of non-whitespace** (space, tab, CR, LF); `amc` also
  breaks values at brackets and ends the line at a token starting with `#`.
  The first failing attribute stops the read in both (`retval && …`).
- **The tag is the ctype name** as written in the schema (AMCC has no
  `ssimfile`).
- **`Print` writes into `uint8_t (*out)[1024]`** from index 0 and returns the
  length, not an append to a `cstring`; the generator rejects a `cfmt` whose
  longest line (`maxLine`) exceeds 1024 bytes. Only `Val`/`Pkey` scalars and
  `rpascal` strings are printed; a `char`, record, padded string or other
  data field in a `cfmt` ctype rejects the schema.
- **`i64` is a builtin** stored as its two's complement `u64`; an `i64` sort
  key is rejected (the ordered indexes compare unsigned).

### 3.11 `Varlen`: the tail is inline (card `varlen`)

In `amc` a `Varlen` field is the bytes after a message struct:
`$name_Addr` is `(u8*)&parent + sizeof(parent)` and the element count comes
from the message's length field (`dmmeta.lenfld`) or a `$name_end` offset.
AMCC's memory is a tree of typed values with nothing past the end of a
struct, so (`Templates/Varlen.lean`):

- **The tail is stored inline**: `uint8_t f[K]` and a count `uint32_t n_f`
  added to the owner. `K` is the field's `dmmeta.inlary` `max`, else 1024.
  No `sizeof` arithmetic and no length field; the count is AMCC's.
- **`ReadStrptrMaybe(row, s)` refuses `|s| > K`** (returns `false`, row
  unchanged) and otherwise sets the tail to `s`; `amc` appends to the
  growing message buffer and always returns `true`.
- **`Getary` returns a read-only `amcc_span`**, not a writable `aryptr`.
- **`Addr` returns `&row->f[0]`**, of no further use without pointer
  arithmetic, which CSubset lacks.
- **`Init` resets the count for every tail**, the last one included (`amc`
  resets only a non-last field's `$name_end`).
- **Elements are bytes** (`arg:u8` or `char`); other element types are
  rejected. **`curs` is not emitted**: a loop over `Getary`'s span does the
  same walk. `Print` is card `varlen-ssim`.

### 3.12 `Fbuf`: an inline buffer without file descriptors (card `fbuf`)

`amc`'s `Fbuf` is a heap array between a file descriptor and its reader or
writer. AMCC generates the part that only moves bytes and the window
(`Templates/Fbuf.lean`):

- **The buffer is inline, `max` bytes**: `f_elems[max]`, `f_start`, `f_end`,
  `f_msglen` (`u32`), `f_eof`, `f_msgvalid` on the owner. No `Realloc`,
  `Uninit` or `WriteReserve` (growth); `Init` allocates nothing; `Max` is the
  constant, `u32`. No `err` field: `E2BIG` is only `eof = true`.
- **No file descriptors**: `BeginRead`, `BeginWrite`, `EndRead`, `EndWrite`,
  `Refill`, `Outflow`, the `Iohook` and the `insready`/`inseof` lists are not
  emitted; `iotype`, `insready` and `inseof` are read and ignored. `GetMsg`
  never refills.
- **`GetMsg` returns `bool`** and **`Msg` returns the message as an
  `amcc_span`** (empty when there is none): CSubset has no null span for
  `amc`'s `ret.elems == NULL`.
- **`WriteAll` takes an `amcc_span`**; a source inside the buffer's own
  array is not specified. Its fit test subtracts from `max`.
- **A `Linebuf`'s `ScanMsg` scans from the start of the valid bytes** with
  `span_find_byte`, not from the saved `msglen` (same result). The
  delimiter is `'\n'` (AMCC does not read `dflt`; every corpus `Linebuf`
  uses `'\n'`).
- `Bytebuf` and `Linebuf` only; `Msgbuf` (length-framed) and
  `BytebufExtern` (a user's `ScanMsg`) are rejected, and so is `WriteMsg`.

---

## 4. The schema generator of round 1 (`Amcc/Gen/`)

`amcc --ssim <spec> --out <dir>` generates a whole schema (`docs/ROUND-1.md`).
Every departure it makes from `amc`, with the reason. The functions are
`CSubset` terms printed by `Codegen/Print.lean` and parsed back by
`amcc --parse-back`; nothing below is proved yet (round 1, phase 2).

### 4.1 Names
- **Functions are `<Owner>_<field>_<Op>`.** `amc` emits `zd_item_Insert(FBucket&, …)`
  and `zd_item_Insert(FOwner&, …)` and lets C++ overloading tell them apart;
  C has no overloading, so the owner's name is part of the function's.
- **Fields added to an element are `$xfname_<x>`**, `amc`'s naming
  (`cpp/amc/tclass.cpp`): `$xfname` is the field under the root and
  `<owner>_<field>` otherwise. `amc`'s `$parname` is the parent's pool name or
  `parent`; AMCC uses the owner ctype lowercased (`bucket_zd_item_next`).
- **The root's instance is the global `g_<Root>`** (`amc`: `_db`), and its
  fields' functions take no parent, as `amc`'s take none.

### 4.2 Layout order
`amc` emits structs in dependency order whatever order the ctypes are
declared in. AMCC's checker asks an embedded ctype to be declared earlier, so
`--ssim` checks and generates from `Db.layoutSorted`, a stable sort that
satisfies it whenever the embedding graph is acyclic. A `Tary`'s element
orders like an embedding: C wants a complete element type for the pointer to
the array.

### 4.3 Membership flags instead of `(T*)-1`
As §2.4 for `Llist`, and for the same reason, every index marks membership
with a flag on the element: `Atree` (`amc`: `up == (T*)-1`), `Thash`
(`next == (T*)-1`), `Bheap` (`idx == -1`).

### 4.4 `Atree`
A port of `cpp/amc/avl.cpp` function by function. The depth is a `u32` (a
leaf is 1), not an `i32`, and `Balance`'s sign is a comparison of the two
depths: the subset has no signed integers. Every walk is a bounded loop that
stops by its guard (the bound, `2^32 - 1`, is never the reason it stops).
`Find(key)` is added (the round asks for exact lookup; `amc` has `FirstGe`
and friends); `RemoveAll`, recursive in `amc`, is not generated this round.

### 4.5 `Thash`
`amc`'s chained hash with growth (`cpp/amc/thash.cpp`, non-linear): stored
hash, buckets to the next power of two at least `n` (at least 4) when `n`
exceeds them, rehash by stored hash. Different: **the hash function** is
`hi32(k · 0x9E3779B97F4A7C15)` — `amc`'s `u64_Hash` is CRC32C, which needs a
table or an instruction the subset does not have; **the zero state is the
empty index** (no buckets until the first insert; `amc`'s `Init` allocates 4);
the chain unlink branches on "bucket head or predecessor" instead of using a
pointer to a pointer; only `unique:Y` is accepted. A key that is an `rpascal`
`Smallstr` field (card `thash-strkey`) is hashed by **FNV-1a 32** over its
bytes (`h = 2166136261; h = (h ^ b) * 16777619`), where `amc`'s
`algo::strptr_Hash` is CRC32C, for the same reason; `Find` takes the key as an
`amcc_span` (`amc`'s `const algo::strptr&`) and keys are equal when `span_eq`
says so (same length, same bytes), as `algo::strptr ==`. A string key with
`open:Y`, and a padded `Smallstr` as a key, are refused.

### 4.6 Growth is allocate, copy, free
`Tary`, `Bheap` and `Thash` grow as `amc`'s do (`max(2·max, n, 4)`, doubling,
next power of two), but by allocating the new array, copying, and freeing the
old one: the subset has no `realloc`. The elements' values are the same;
their addresses change, as `amc`'s may. A refused allocation traps with code 5,
where `amc` calls `FatalErrorExit`. `Bheap`'s `Compact` (shrinking after
removals) is not generated.

### 4.7 `Tpool`
`amc`'s free list (`cpp/amc/tpool.cpp`) over the allocator oracle:
`AllocMaybe` pops a row and clears it, else asks the allocator; `Alloc` traps
where `amc`'s exits; `Delete` unxrefs and pushes; `Reserve(n)` puts up to `n`
new rows on the list. Different: each row is its own block (`amc` carves rows
from chunks it reserves), the free link is a field `$xfname_next` (`amc`
overlays it on the row's memory, which the subset cannot express), and
**`Delete` does not free a row's owned `Tary` blocks**: `amc` invokes the row's
destructor (`Uninit`) on `Delete`, freeing any `Tary` heap array owned by the
row, whereas AMCC runs no destructors on `Delete` and `AllocMaybe` zeroes a
reused row's fields (which would orphan an unreleased block). Callers must call
the `Tary`'s `Release` function first (§4.18).

### 4.7a A reused row is cleared, inline arrays included
`AllocMaybe` clears a row taken off the free list field by field
(`zeroAt`), through nested structs and, element by element, through inline
arrays (`Inlary`, `Smallstr`), so nothing it held survives — `amc`'s `Alloc`
runs the row's constructor for the same effect. The generator first skipped
arrays, which left a reused `Desk`'s `slot[i]` lists pointing at stale rows;
the fuzzer could not see it (it compares the C with the semantics of the
same term) and the proof did not claim it. Fixed with `Tpool`'s proof, which
now states the whole row cleared. `Tary`'s element copy (`copyAt`) had the
same gap and copies arrays element by element too. A freed row is never
returned to the allocator, as in `amc`; it waits on the free list.

### 4.8 `xref`: all or nothing, through the up-pointer
Unlike §1.1, `<E>_XrefMaybe` checks every way it can fail before writing
anything — a parent pointer `NULL` where the condition holds, a unique hash
holding another row with the key — and then inserts into every index whose
`inscond` holds. A trap in a growth inside the commit (an allocation refused)
stops the program; that is fail-stop, not a half-linked row. The parent of an
index outside the root is read from the `via` up-pointer, which the caller
sets: `amc` resolves a `via` path by an index lookup on a key, and the paths
in scope are single up-pointers. `<E>_Unxref` removes the row from every index
it is in and clears every `via`.

An xref on an index whose owner is not the root and whose `via` is empty
names no way to the parent (in `amc` an empty `via` occurs only under the
global `FDb`): `XrefMaybe` and `Unxref` leave that index alone, and the client
maintains it with the index's own calls.

### 4.9 `Ptr` has two accessors
`amc` emits no functions for a `Ptr` field, a public member. Round 1 generates
`<O>_<f>_Get` and `<O>_<f>_Set` (the owner is the row holding the pointer, or
the root), with no xref and no ownership.

### 4.10 The earlier templates of these kinds are gone
One kind exists once (`docs/METHODOLOGY.md` §7). The fixed-bucket `Thash` and
the `zdl` `Llist` templates, with their proofs and `MiniDb`, and the unproved
example templates for `Atree`, `Bheap`, `Tpool` and `Rbtree`
(`Amcc/Templates/`), were deleted when the round-1 generator replaced them,
and the exchange round's `Containers/IList` and `Containers/OrdList` when
`Llist` and `Rbtree` were proved from them.
§2.4 and §3.2 describe those templates and stay as history.

### 4.11 `inscond` is a small language
`amc` pastes `inscond` into the generated C++ as text. AMCC has to give it a
meaning in the semantics, so it reads `true`, `false`, `row.f` (a `bool`
field), `row.f == n`, `row.f != n`, `!`, `&&`, `||` and parentheses, and
rejects anything else by name.

### 4.12 `Rbtree` is AMCC's proved sorted index
Decided for this round (`PHASE-2.md`): the sorted index that is proved is an
`Rbtree`, the generated form of the red-black tree threaded by a sorted list
proved earlier in `Containers/OrdList`, with `Atree`'s API (`Insert`,
`Remove`, `First`, `Last`, `Next`, `Prev`, `Find`, `FirstGe`, `InTreeQ`,
`N`, `EmptyQ`), ordered by `dmmeta.sortfld`. `Atree` stays generated, as
`amc`'s AVL tree, and unproved this round.

Upstream `amc` (`~/openacr` at `2b7fd42`) has only `Atree`. The fork
`~/openacr-mine-uts` adds an `amc` `Rbtree` (`cpp/amc/rbtree.cpp`); AMCC's is
not that one. It follows the proved tree, so it differs in:
* **a threaded list.** `First`/`Last`/`Next`/`Prev` follow `$xfname_next`/
  `_prev` and the owner's `<f>_head`/`_tail` in O(1), as `Llist`'s do; the
  fork walks parent pointers. The field names that both have are the fork's:
  `$xfname_left`, `_right`, `_up`, `_is_red`, `<f>_root`, `<f>_n` (`u32`: the
  subset has no signed integers).
* **internal functions take the owner.** `RotateLeft`, `RotateRight`,
  `InsertFixup`, `Place`, `Transplant`, `FirstImpl`, `RemoveFixup`,
  `TreeRemove`, `LowerBound`, `InsertImpl` and `RemoveImpl` take `parent`
  first even under the root (the API functions do not, as everywhere), so a
  function's frame is the same for every owner and one simulation proof
  covers them all. The API functions call them.
* **equal keys.** As in `Atree`, a row goes left of a node only when its key is
  strictly less, so equal keys keep insertion order. The proved tree assumed
  distinct keys; the port drops that (the order is `≤`, and `place` already
  sent an equal key right). `Find(key)` is the first row of that key in
  order, through `LowerBound` (`FirstGe`), not an exact-match walk, which
  could stop at any equal key.
* **the fix-up's null guards.** `RemoveFixup` stops if the sibling is `NULL`,
  which cannot happen in a red-black tree: the proof rests on the
  search-tree shape alone, not the colouring (balance is a performance
  property). The proved tree had the same guards.

### 4.13 `Thash open:Y`: an open-addressing hash, AMCC's own

`dmmeta.thash … open:Y` is not in `amc` (whose `Thash` is chained only). A
client measured the chained table at about 170 ns per `Find` against 83 ns
for an open-addressed table with the same keys: walking a chain reads the
key and the link of every row on it, scattered in memory. The variant
(`Amcc/Gen/Ohash.lean`) keeps the API and the view (a finite map from key to
row) and stores:

* one heap array of slots `<f>_slots` of `<f>_slots_n` slots (a power of two,
  or `0` before the first insert), linear probing from `hash & (slots_n - 1)`;
* in each slot, a record `<Owner>_<f>_slot` of the row pointer and that row's
  hash, next to each other, so a probe reads no row until a cached hash
  matches the key's;
* backward-shift deletion, no tombstones;
* growth inside `InsertMaybe` exactly as the chained table: `Reserve(1)`, which
  allocates when the slots are fewer than twice the rows (load at most one
  half), reinserting every row by its cached hash; a refused allocation traps.

The row keeps its stored hash and membership flag (no link). The slot's two
fields are named `_row` and `_hash`: a leading underscore no schema name has,
so the xref proofs can tell the slot array's fields from every row's and
owner's (`IxSpec.auxF`). The algorithm's proofs are ported from the exchange's
proved order index (`Amcc/Gen/OhashModel.lean`); `Find` and `InsertMaybe` share
one probe, which stops at the key or at the first empty slot.

### 4.14 `Ptrary` (card `ptrary`)

* `Remove` with `unique:Y` compacts the array (every entry but the row, in
  order, to the front) as `unique:N`'s does, where `amc` scans backward for
  the one occurrence and shifts what follows with `memmove`. With the row in
  the array once — what its flag means — the array left is the same; the
  cost is O(n) either way. One loop proof serves both uniquenesses.
* `ScanInsertMaybe`'s scan does not stop at the first match (the subset has
  no `break`); the answer and the array are the same.
* `Reserve` grows by allocate, copy, free (§4.6), to `max(2·max, 4)` as
  `amc`'s does; a refused allocation traps (`amc`: `FatalErrorExit`).
* `qFind` and `qLast` return the pointer, `amc` a reference; `N` returns a
  `u32`, `amc` an `i32`.
* `Init` is not generated: zero is the empty array (`PtraryC.Pa.rep_zero`).
* A `dmmeta.xref` over a `Ptrary` is rejected, `heaplike:Y` too (cards
  `ptrary-xref`, `ptrary-heaplike`); `Cascdel`, `Getary`, `Uninit` and the
  cursors are not generated yet.

### 4.15 `Lary` (card `lary`)

* **No preallocation; one block per level.** `amc`'s `Init` carves levels
  0–3 out of one block by pointer arithmetic, which CSubset does not have.
  AMCC's zero state is empty (every level pointer `NULL`) and `AllocMem`
  allocates level `k` (`2^k` elements) as its own block when it first needs
  it. Addresses are stable either way.
* **The level is found by a loop**, `_s` doubling while `_s ≤ _j` (at most
  31 rounds), not `bsr`: CSubset has no shifts or bit scans. Same level and
  index.
* **At most `2^31 - 1` rows** (levels 0–30): `AllocMem` returns `NULL` at that
  count; `amc`'s `i32` count would overflow there.
* **Types**: `AllocMem` returns `E *` (not `void *`), `qFind` a pointer (not a
  reference); indexes are `u32`. Out of range, `qFind` is an error of the
  semantics (`amc`: undefined).
* **The destructor is `Unxref`.** When the element has xrefs, `RemoveLast`
  calls `<E>_Unxref` on the last row (`amc` runs the row's destructor, which
  takes it out of its indexes) and `RemoveAll` runs `RemoveLast` `n` times;
  without xrefs `RemoveAll` sets `n = 0`, as `amc` does without a destructor.
* Not generated: `Init` (zero is empty), `Uninit` (AMCC runs no destructors;
  `amc` skips it under the root), `RowidFind` (C++ reflection), `qLast`
  (`amc`'s generator is empty), `curs` (card `cursors`).

### 4.16 `Inlary`'s counted form (card `inlary-rest`)

* **Storage `E f[max]` and `u32 f_n`.** `amc` keeps a counted `Inlary`
  (`min < max`) in raw storage (`u128 f_data[…]`) and constructs elements in
  place; C has no placement, so the room is an ordinary array whose unused
  elements are zero. A schema with `min:0 max:k` that AMCC used to read as a
  fixed array of `k` (`scripts/ssim/pool.ssim`) now gets `amc`'s counted
  form: `N` is the count and `Find` checks it.
* **`0 < min < max` is rejected** (`amc`'s `Init` preallocates `min`
  elements; AMCC's zero state is empty). No corpus field has it.
* **`rowid_Get` by a loop**: CSubset has no pointer subtraction, so it
  compares `&f[_i]` with the row for every `_i < max` and returns the match;
  a pointer to no element gives `0` (`amc`: undefined). `O(max)`.
* **Types**: `N`, `Max`, `rowid_Get` return `u32`; `AllocMem` returns `E *`,
  `qFind` a pointer and takes a `u32`; `Find` keeps `amc`'s `u64`. `Max`
  takes no parent, as the fixed form's `N` already does.
* **The destructor is `Unxref`**, as for `Lary` (§4.15).
* Not generated: `Cmp`, `Eq` (need a `ccmp` and element comparison, which
  AMCC does not generate), `Fill` (struct assignment is not in CSubset),
  `Getary`, `Setary` (an `aryptr` of elements; CSubset's span is of bytes),
  `Init` (zero is empty), `Uninit` (no destructors), `RowidFind` (C++
  reflection); `Print`, `ReadStrptrMaybe` (an `ssim` card), `curs` (card
  `cursors`).

### 4.18 The rest of `Tary` (card `tary-rest`)

* **Pointers, not `aryptr`.** `AllocN`, `AllocNVal`, `AllocNAt` return the
  first inserted element (`E *`), `NULL` when nothing is inserted at the
  end (`k = 0`); the length is the argument. `qLast`, `AllocAt` return a
  pointer, not a reference; `AllocNVal`'s `val` is an `E *`; `Max` returns a
  `u32`.
* **Built on the proved calls.** `AllocN` is `Reserve(k)` and `k` calls of
  `Alloc` (each with room); `AllocNVal` copies `*val` into each; `AllocNAt`
  is `AllocN`, then the shift up (a backward loop of element copies, for
  `memmove`) and the clearing of the gap; `AllocAt` is `AllocNAt(1, at)`;
  `Setary` is `RemoveAll`, `Reserve(rhs.n)`, and `Alloc` plus a copy per row.
  `Remove` shifts down by a forward loop of element copies. Same arrays as
  `amc`'s; growth is `Reserve`'s (§4.6).
* **The position check comes first**: `AllocNAt`/`AllocAt` trap (code 6) on
  `at > n` before reserving; `amc` reserves, then exits.
* **No destructors — `Release` is an AMCC addition**: `Remove`, `RemoveLast`
  move and drop elements (a `Tary` element has no xrefs; `amc` refuses them).
  Because AMCC does not generate `Uninit` or run destructors inside
  `Tpool.Delete` (§4.7), whereas `amc` frees a row's owned `Tary` blocks on
  `Delete`, AMCC emits `<owner>_<field>_Release` (`Tary.releaseDef`), which
  frees the backing array block (when non-null) and resets `elems = NULL`,
  `n = 0`, `max = 0`. Callers that delete a row owning a `Tary` must call
  `Release` before `Delete` (enforced by `ownedTarysUnallocB` in `GStore`).
* `AllocNVal` with `val` inside the array is not specified (`amc`'s
  reallocation may free it; here a growth frees it and the copy is an error
  of the semantics); the theorem asks for `val` apart from the array.
* Not generated: `Init` (zero is empty), `Uninit` (AMCC runs no
  destructors), `RowidFind` (C++ reflection), `AssignAryptr`, `CtorAryptr`
  (C++ members of a one-field owner), `rowid_Get` (pointer difference, which
  the subset does not have); `Getary`, `Addary`, `Insary`, `Setary2` (an
  `aryptr` of structs: the subset's span is of bytes), `Eq`, `Cmp` (need
  `dmmeta.ccmp`), `Print`, `ReadStrptrMaybe` (the element's ssim functions),
  `curs`.

### 4.19 The rest of `Bheap` (card `bheap-rest`)

* **`Reheap` calls `Insert`** for a row not in the heap (`amc` inlines the
  same steps: `Reserve(1)`, the count up, `Upheap` from the end), then returns
  the row's `idx`. For a row in it the steps are `amc`'s.
* **`ReheapFirst` calls `Reheap`** on the first row; its `Upheap` from 0
  returns at once, so the steps are `amc`'s. On an empty heap it returns `0`
  and writes nothing (`amc`: undefined).
* **`Set` and `SetIfBetter` are generated for every `Bheap`** (`amc`: only
  with a non-trivial `inscond`, `NeedSetQ`), named after the field
  (`<owner>_<field>_Set`; `amc`: after the sort field). Without an xref the
  condition is `true`. When it fails, `Set` puts the old key back around
  `Remove` and writes the new one after it: `Remove` does not read the row's
  key, so the result is `amc`'s.
* **`ElemLt` and `ElemLtval` take no parent** (`amc`'s only `(void)` it);
  `Upheap`/`Downheap` still compare inline.
* **`RemoveAll` clears the flags first to last** (`amc`: last to first).
* **`Dealloc` frees only an allocated block** (`max > 0`), as `Reserve` does.
* Not generated: `Init` (zero is empty: `Bh.rep_zero`), `Uninit` (AMCC runs no
  destructors; `Dealloc` is the explicit release), `Cascdel` and `Compact`
  (`dmmeta.cascdel`, `dmmeta.fcompact` are not read; cards `bheap-cascdel`,
  `bheap-compact`), `curs`/`unordcurs` (card `cursors`), the `fstep`
  (`FirstChanged`) calls.

---

## The honest summary

Three of `amc`'s design decisions cannot be justified from the generated code
alone: cross-referencing is not atomic and delegates recovery by prose,
double-free is detected rather than prevented and its sentinel is not a
constructible C value, and the compatibility rules between reftypes live in a
hand-written pass rather than in the types. Each is a reasonable engineering
trade for a mature system with a test suite and years of production use. Each
is also exactly the kind of thing a proof obligation does not let you leave
implicit — which is the argument for doing this at all.

Against that: AMCC currently emits a small fraction of what `amc` emits, and
two of its own divergences (index links, fixed-capacity pools) are restrictions
we have not yet lifted rather than positions we would defend. Its front end
reads five of `amc`'s record types and eight of its thirty-five reftypes, and
neither the front end nor the printer is proved — §3.1, §3.4 and §3.6 are the
three unverified links in a chain whose middle is machine-checked.

### 4.17 `Thash`: `FindX`, `FindRemove`, `Init` (card `thash-rest`)

- `FindX` traps (`me_trap(6)`) where `amc`'s throws `key_error`.
- `FindRemove` is `Find` then `Remove`, where `amc` walks the chain once with
  a pointer to the previous link; the row taken out is the same (the first on
  its chain with the key). AMCC emits it for every chained hash; `amc` only
  with `dmmeta.findrem`.
- Both answer an empty table (`n == 0`) at once.
- No `Init`: the zero state is the empty table, with no buckets until the
  first insert (`amc` allocates 4).

### 4.20 `Cascdel`, `Thash.GetOrCreate` (card `cascdel`)

- `Cascdel` is emitted, as in `amc`, only with `dmmeta.cascdel`; it is a
  function the client calls (`amc` calls it from the owner's destructor;
  AMCC runs none). Its rows go to the element's `Tpool` under the root
  (`amc`: the first pool of any kind); the index must be one of the
  element's xrefs that `Unxref` reaches, else `Delete` would not take the
  row out and the record is rejected.
- `Llist`: `n` rounds of `First` and `Delete` in place of `while (First())`.
- `Thash`: the head of bucket `b` while bucket `b` is non-empty (at most `n`
  times), bucket by bucket; `amc` walks each chain with a saved `next`.
  `Delete` takes the head out, so the next head is `amc`'s `next`: the same
  order.
- `Ptrary`: the last row `n` times, the row's own `Remove` (from `Unxref`)
  taking it out; `amc` clears `n` and the flags first so that `Remove` finds
  nothing ("somewhat of a hack"). Same order, last to first. Not accepted
  yet: AMCC rejects an xref over a `Ptrary` (card `ptrary-rest`).
- `GetOrCreate` returns `E *` and traps (code 7) where `amc` returns a
  reference and `vrfy` throws; only for a root hash with a scalar key (a
  row-owned hash would need the new row's up-pointer; a string key a copy).
- No `Uninit` for `Thash`: AMCC runs no destructors.

### 4.21 `Ptrary` under an xref, and heap-like (card `ptrary-rest`)

- The `unique:Y` flag is `<xf>_in`, where `amc`'s is `<xf>_in_ary`: one
  name for every AMCC index's membership flag, which `Unxref` tests and
  `IxSpec` reads.
- `dmmeta.reftype` says `isxref:N` for `Ptrary`, but `amc` reads xrefs over
  one; AMCC accepts them. `XrefMaybe` calls its `Insert`, `Unxref` its
  `Remove` behind the flag test (as for the other indexes; `amc`'s `Uninit`
  calls `Remove` unconditionally, a no-op for a row not in). An xref over a
  `unique:N` array is rejected: the row has no flag (no corpus field has
  one).
- Heap-like: the row keeps the flag `<xf>_in : bool` and `<xf>_idx : u32`;
  `amc` keeps one `i32 <xf>_idx`, `-1` for out. CSubset has no signed type,
  and a new row is zero, which must read as out. `InAryQ` reads the flag; a
  removed row's `idx` is left as it was (`amc`: `-1`).
- `RemoveFirst` and `RemoveLast` are `First`/`Last` then `Remove` of the
  row (as AMCC's `Bheap.RemoveFirst`); the array left is `amc`'s. `amc`
  emits them, and `First`/`Last`, only for `heaplike:Y`, and so does AMCC.
- Not generated: `Getary` (an `aryptr<E*>`; CSubset's span is of bytes),
  `Uninit` (AMCC runs no destructors).

### 4.23 Byte arrays in the ssim line (card `ssim-arrays`)

- A `Varlen` tail of bytes and a fixed `Inlary` of bytes are string fields
  of the line, as `amc`'s `Inlary_Print` (`rhs << Getary`) makes them: one
  attribute `f:<bytes>`. Reading takes at most the capacity of quote-safe
  bytes (or `""`/`''`); a longer value or one with a byte `amc` would quote
  is refused, where `amc` truncates and succeeds. The printer refuses a row
  whose array holds such a byte (§3.10, 2); a fixed array prints all its
  bytes, so it prints only when all are quote-safe (a zero byte is not).
- A fixed byte `Inlary` reads zero-padded: the bytes after the value are
  zero (the line reader resets every field first, §3.10, 4; `amc` copies
  into a fresh row, the same).
- The tail's ssim field reader is `C_f_ReadSsimMaybe`: the name
  `C_f_ReadStrptrMaybe` is `Varlen`'s setter (card `varlen`), which takes
  any bytes.
- Rejected in a `cfmt` ctype: an `Inlary` of anything but bytes
  (`amc.inlary_not_printed`, as `amc` without `cfmt.sep`, which AMCC does
  not read); a counted byte `Inlary` (`min < max`: AMCC keeps no count for
  an `Inlary` of a scalar); a `Tary` whose element has a `cfmt` (`amc`
  prints it `t.0:"<tuple>"  t.1:…`, quoted tuples outside the unquoted
  subset). `Tary.Print` and `Tary.ReadStrptrMaybe` are not generated.

### 4.24 `Bitfld`, `Ptr` as an index, and the rest of tier 3 (card `tier3-small`)

- `Bitfld`: `Get` and `Set` reach the run by `/ 2^offset` and
  `* 2^offset`, not by `>>` and `<<` (CSubset has no shifts); the masks are
  literals of the source's type, and `~(mask << offset)` is the literal
  `keep`. The checker asks for an unsigned source field (`u8`, `u32`, `u64`)
  of the same ctype and `offset + width` within its width; `amc` only checks
  `width <= 64`. No `fbigend` source (AMCC has none).
- `Ptr` under an xref: the row keeps a flag `$xfname_in`, which `Unxref`
  tests as for every AMCC index; `amc` keeps none, and its `Remove` compares
  the pointer (AMCC's does too). `XrefMaybe` calls `InsertMaybe`, as
  `amc`'s, and folds its answer into its own. Its proof covers a row going
  into an empty `Ptr` (`Xref.ptrIx`'s `Ok`): `XrefMaybe` does not check the
  `Ptr` before writing, so a `Ptr` already holding another row makes it
  return `false` with the other indexes written, which is `amc`'s behavior
  and not §4.8's all-or-nothing. `InsertMaybe`'s own specification covers
  both answers. `Set` still writes the field alone and leaves the flags.
- `Ptr.Cascdel` calls the pool's `Delete` on the row and leaves the field to
  `Delete`'s `Unxref` (`amc` then also sets it to `NULL`).
- Not generated: `Init` of `Ptr`, `Upptr`, `Tpool` (a new row is zero);
  `Val.Init`/`Bitfld.Init` (`dflt`; card `dflt`); `Tpool.AllocMem`,
  `FreeMem`, `ReserveMem` (`amc`'s pool internals, §4.7); `Val.N`,
  `Val.RowidFind` (reflection); `Base.*` (AMCC does not clone a base's
  fields; `Castbase`/`Castdown` are pointer casts).

### 4.22 Cursors (card `cursors`)

- A cursor is a C struct `<O>_<f>_<k>` passed by pointer to
  `<O>_<f>_<k>_Reset(curs, parent)`, `_ValidQ`, `_Next`, `_Access`; `Access`
  returns the element's pointer (`amc`: a reference). Under the root `Reset`
  takes no parent, as every AMCC root function.
- `delcurs` is emitted for every `Llist` (`amc`: with a `dmmeta.fcurs`
  record); with no current row, `Reset` and `Next` leave `next` as it was, as
  `amc`'s.
- `Ptrary`, `Tary` and `Bheap.unordcurs` keep the owner and call `N` and
  `qFind`, where `amc` copies the element pointer and the count at `Reset`:
  the same walk while the array is not changed, which is all `amc` promises.
  A `Bheap` gets `qFind` (`Ptrary`'s; the block is the same) for it.
- `Thash.curs` keeps the current bucket and row, where `amc` keeps a pointer
  to the link (`T **prow`): CSubset has no pointer into a pointer field. The
  advance over empty buckets is an internal `Scan(i)`. With no bucket array
  (AMCC's empty hash; `amc` always has 4) the walk is empty.
- Every cursor function reads the structure before it writes the cursor
  (`amc`'s `Llist.delcurs` writes `row` before reading `next`), so that a
  call's result does not depend on where the cursor lives.
- Not generated: `Ptrary.oncecurs` (`Reset` empties the array while the rows
  not yet visited keep their flags; no representation holds during the walk,
  and an insert in the body overwrites what the walk still reads), `Bheap.curs`
  (the sorted cursor owns a copy of the heap freed by its destructor; AMCC
  runs no destructors; the walk in key order is `First`/`RemoveFirst`). No
  cursor for the open hash (`Ohash`).

### 4.26 `Atree` is the `Rbtree`; `Charset`; `Lpool` and `Count` not generated (card `tier4`)

- **An `Atree` field is generated as an `Rbtree`** (`Gen.atreeAsRbtree`, at
  `genSchema` and at `amcc`'s entry points, so the statements and the fuzzer
  read the same schema). This supersedes §4.4: the AVL emitter
  (`Gen/Atree.lean`) is removed. The functions are `amc`'s `Atree` API; the
  element's fields are the `Rbtree`'s (`_left`, `_right`, `_up`, `_is_red`,
  `_next`, `_prev`, `_in`; `amc`: `_left`, `_right`, `_up`, `_depth`) and the
  owner has `_head` and `_tail`. `amc`'s balancing functions (`Balance`,
  `Rebalance`, `Turn`, `TallerChild`, `UpdateDepth`, `Propagate`,
  `Connect`, `Disconnect`, `FirstImpl`, `LastImpl`, `InsertImpl`,
  `RemoveAllImpl`) have no counterpart: AMCC balances as a red-black tree.
- Every `Rbtree` gains `ElemLt(a, b)` (no parent, as `Bheap`'s),
  `RemoveFirst` (returns the row, as `Llist`'s; `amc`'s returns nothing),
  `LastLt(key)` (the row before `LowerBound`, or the tail; `amc` walks down
  and back with `Prev`: the same row), `RemoveAll` (`RemoveFirst` `n` times;
  `amc` clears the links by a recursive walk), `curs` (the list cursor on
  the threaded list; no `delcurs`, as `amc`'s `Atree`), and `Cascdel` with
  `dmmeta.cascdel` (`First` and `Delete` `n` times, `Cascdel.llistDef`; `amc`
  deletes in a post-order walk).
- Not generated: `Init` (zero is the empty tree), `Reinsert` (it is used
  after the row's key changed, when the tree is out of order at the row;
  `Rep` includes the order, so `Remove`'s specification does not apply
  there — the client calls `Remove`, changes the key, then `Insert`).
- **`Charset`**: `dmmeta.charset` is read; the function is
  `<Owner>_<f>_Match(u32 ch)` (`amc`: `<f>Q`), always the range-test form
  whatever `calc` says (`amc`'s `calc:N` keeps a 256-bit table filled by
  `Init`), one test per run as written (`lo <= ch && ch <= hi`, or
  `ch == c`), not per maximal run of the bitmap: the same answer for every
  `ch`. A character past 127 in the expression is refused (`amc` reads the
  expression's bytes as signed `char`), as is a range whose end is below its
  start (`amc`: "Invalid char range").
- **`Lpool`** is not generated: its blocks are untyped (`void *`), split in
  halves by pointer arithmetic, and copied by `memcpy`; CSubset's memory is
  structured. AMCC's pool is `Tpool`.
- **`Count`** is not generated: no corpus field uses it, and as an xref
  reftype it needs an `IxSpec` in every xref proof.

### 4.25 Element spans, `Bheap.Cascdel`, and the last of tier 3 (card `tier3-last`)

- **An `aryptr<E>` is two values**: a pointer to an element array (`E (*)[…]`,
  the type of `<f>_elems`) and a `u32` count. CSubset has no pointer
  arithmetic, so the pointer is always to the start of a block: `Getary`
  returns the owner's `elems` (`NULL` before the first growth; the count is
  `N()`), and `Addary`, `Insary`, `Setary2` take `(rhs, n_elems)`. A span
  into the middle of an array, or over an inline array, cannot be passed.
- `Addary` returns the first inserted element (`NULL` when none), as
  `AllocN` (§4.18), not an `aryptr`. `Insary` returns nothing, as `amc`'s.
  `amc`'s second `Setary` (`Setary(const aryptr &)`, an overload) is
  `<O>_<f>_Setary2`; row-owned only, as `amc`.
- **Built on the proved calls**: `Addary` is `AllocN(n)` then a copy of
  `rhs[0 … n-1]` into the new rows, `Insary` is `AllocNAt(n, at)` then the
  same copy, `Setary2` is `RemoveAll` then `Addary`. Growth happens in
  `Reserve`, before the copy, as in `amc`.
- **Alias check**: a non-empty source equal to the array's own block traps
  (code 8, `trapAlias`), where `amc` exits (`tary_alias`). `amc` tests any
  overlap with `[elems, elems + max)`; without pointer arithmetic the only
  overlap is the block itself. `Insary`'s check runs before `AllocNAt`'s
  position check (trap 6); `amc`'s position check compares `at` with the
  `elems` pointer (a bug: `u64(at) >= u64(elems+1)`), AMCC's with `n`.
- A count past the source's own `n` reads its block's unused slots: the
  call specification requires the source to hold `n` rows (`SrcV`).
- `Bheap.Cascdel` deletes the heap's top `n` times (`First`, then the
  pool's `Delete`, whose `Unxref` takes the row out); `amc` deletes from the
  last slot down after marking each row out of the heap. Same end state; the
  order differs (key order here).
- Not generated, with the reasons in `docs/port/cards/tier3-last.md`:
  `Tary.Eq`, `Tary.Cmp` (`dmmeta.ccmp`), `Bheap.Compact` (`dmmeta.fcompact`,
  no corpus field), `Val.Init`, `Bitfld.Init` (non-zero `dflt`). A field
  with a `dflt` other than `""`, `0`, `false` is now rejected by the schema
  reader (`field <o>.<f>: dflt:<v> (a default other than zero) is not
  generated; new rows are cleared to zero`); before this card the default
  was silently ignored.

### 4.27 `Bitset`, `Pmask`, and the rest of tier 5 (card `tier5-triage`)

- `Bitset` is generated for one integer word only: a `Val` of `u8`, `u32`
  or `u64` with `dmmeta.fbitset`. `amc`'s array forms (a `Tary` or `Inlary`
  of words, as `algo_lib.Bitset` and `algo.Charset`) are rejected
  (`not a record for a Tary field`); card `bitset-ary`. No `u16`/`u128`
  word (CSubset has neither).
- `1 << s` is `2^(W-1) >> ((W-1) - s)` and `~x` is `(2^W - 1) ^ x` (CSubset
  has `>>` but no `<<` or `~`); `(T)val << s` is `(T)val * (1 << s)`.
  `Sum1s` and `Sup` loop over the `W` bits where `amc` calls
  `algo::u64_Count1s` and `u64_BitScanReverse`. `N` and `Nbits` return
  `u32` (`amc`: `int`) and take no parent (they read none; a fixed
  `Inlary`'s `N` is the same); `NBits` is printed `Nbits`, as `amc`'s
  prototype names it. `Sup` returns `u32` (`amc`: `i32`, never negative).
- `qFind` is not generated: for one word it is a C++ reference to the field.
  `OrBits`/`ClearBits` are not generated under the root, as in `amc`.
- `Pmask`: members are `amc`'s default (every field but a `Base` and the
  masks); `dmmeta.pmaskfld_member` is not read (an unknown table is an
  error), and `filter_print:Y` is rejected (the ssim printer does not filter).
  `amc`'s `Set` of a member also sets its presence bit, and its reader
  marks it; AMCC's members have no `Set` of their own and `ReadStrptrMaybe`
  does not mark the mask. `Present_GetBit` returns `u32` and takes no parent.
- The rest of tier 5 is decided in `docs/port/reports/tier5-triage.md`:
  excluded rows are C++-only (operators, constructors, destructors,
  conversions, references), process and I/O (`Exec`, `Global.Main`,
  `Load*`/`Save*`, `Step`), allocator internals (`Malloc`, `Sbrk`,
  `Blkpool`, §4.7), threads (`ZSListMT`), function pointers (`Hook`),
  floating point (`Dec.*Double`), the regex engine (`Regx`, `RegxSql`), and
  user-written hooks; the others are follow-up cards.

### 4.30 A ctype's comparison and hash; sorting a `Ptrary` (card `t5c`)

- `Ctype.Cmp` returns `u8` `0`/`1`/`2` for below/equal/above (`amc`: `i32`
  `-1`/`0`/`1`): CSubset has no signed type. It is the first differing
  field's comparison, as `amc`'s chain of field `Cmp`s; `Lt` is the strict
  lexicographic order as one expression (`amc` calls `Cmp` for more than
  one field), `Update`'s test is `Eq`'s expression (`amc` calls `Eq`).
- A `ccmp` ctype's fields must all be scalar `Val`s (`u8`, `u32`, `u64`,
  `bool`); a field of another reftype (a `Smallstr`, a pointer, a nested
  ctype, a `Tary`) is rejected, as is an `i64` (it would compare unsigned).
  `extrn:Y` is rejected; `genop:` is carried but no C++ operators exist.
  Each field is compared as a number through a cast to `u64`.
- `Min`/`Max` return a pointer to the lesser (greater) argument; `amc`
  returns the value (a C subset function returns a scalar or a pointer).
  Every function takes its rows by pointer (`amc`: by value or reference).
- `Hash` mixes each field in as `(u32)((((u64)h ^ x) * 0x9E3779B97F4A7C15) >> 32)`,
  where `amc` chains CRC32C (`_mm_crc32_*`); only `dmmeta.chash
  hashtype:CRC32` is read, and it needs a `ccmp`. Equal rows hash equal.
- `Cmp.Cmp`, `Cmp.Lt`, `Cmp.Nextchar` (`dmmeta.fcmp`: a string field
  compared case-insensitively or in version order) are not generated: no
  string field is accepted in a `ccmp` ctype yet (card `fcmp`).
- `dmmeta.fsort` is accepted on a `Ptrary` (not heap-like) only; on a
  `Tary`, `Inlary` or `Varlen` it is rejected (`not a record for a Tary
  field`; a follow-up). The key must be a scalar field of the element (not
  an `i64`).
- `HeapSort` and `QuickSort` run the insertion sort (one body with
  `InsertionSort`): the same array, quadratic time. `IntHeapSort` and
  `IntQuickSort` are not generated. The insertion sort moves an element
  down by adjacent exchanges (`amc` shifts and stores once); the result
  is the same (the stable sort).
- `Swap` and `Rotleft` take the array's owner and indices, not two (three)
  C++ element references; `Rotleft`'s specification is for three distinct
  indices (`amc` calls it so). `SortedQ` reads every element (no early
  return). The helpers are public, as every generated function here.

### 4.28 A full `Ptr` stops `XrefMaybe`; `Fconst` (card `t5a`)

- `XrefMaybe` checks a `Ptr` index before any insert, as it checks a unique
  hash with `Find`: `_f = Get(); if (_f != NULL && _f != row) return false;`
  (`XrefIx.fitCall?`). A `Ptr` already holding another row now makes the
  call return `false` with nothing written, so §4.8's all-or-nothing holds
  for every index. This replaces §4.24's sentence about a full `Ptr`; `amc`
  does not check, and returns `false` after the other indexes were written.
  `Xref.ptrIx`'s `Fit` is the field empty or holding the row, its `Ok` the
  row apart from the owner.
- `Fconst` (`dmmeta.fconst`, `Gen/Fconst.lean`): the names are
  `static const T <Owner>_<field>_<name>` in the header (`amc`: a C++ enum
  `<ns>_<Ctype>_<field>_<name>` with its `_N`); the functions take the
  row's pointer, the root's address under the root (`amc` takes none there).
  `GetEnum` returns, and `SetEnum` takes, the field's type (`amc`: the enum).
  CSubset has no string constants: `ToCstr` writes the first name of the
  value into the caller's line `uint8_t (*out)[1024]` from `pos` and returns
  the position after it, `pos` when the value has none (`amc`: a static C
  string or `NULL`); `Print` does the same with the name or the number
  (`amc` appends to a `cstring`). `SetStrptrMaybe` compares the span with
  each name in file order (`amc` switches on the length and the first eight
  bytes; the same answer, the first constant of a name).
  `ReadStrptrMaybe` is emitted for every such field (`amc`: only in a ctype
  with a `cfmt`); its number is decimal, within the field's width, as the
  ssim reader's. Rejected: string-valued fields (`amc`'s `const char *`
  constants), `bool`, values other than decimal numbers (`LE_STR…`, C
  expressions), empty names or names with other than letters, digits and
  `_`, a bit set or a `Bitfld`'s source (`amc` emits no functions there), a
  ctype with a `cfmt` (the ssim line would read and print the field by name,
  `amc`'s behaviour; not generated this round), a name given twice.

### 4.29 `fdec`, `numstr`, `substr` (card `t5b`)

- Every function takes the row (`row`), the root included, as a
  `Smallstr`'s do; `Dec.GetScale` is per field (`<O>_<f>_GetScale`, `amc`:
  `<Ctype>_GetScale`).
- `fdec`: on `u32`, `u64` and `i64` only, `1 ≤ nplace ≤ 18` (the fraction
  is printed as the `u64` `10^k + fraction` with its leading `1` overwritten
  by the `.`); rejected in a `cfmt` ctype (the ssim line would read it as
  an integer) and on a bit set. `Print` writes into the caller's
  `uint8_t (*out)[1024]` at `pos` and returns the position after it (as
  `C_Print`; `amc` appends to a `cstring`). `ReadStrptrMaybe` reads `amc`'s
  language (an optional sign, digits with at most one `.`, digits past the
  `nplace`-th fraction digit ignored, the missing ones zeros; the empty
  string, `.`, `+`, `-` read as `0`), with an exact overflow test against
  the type's limit (`amc` tests `newval >= val`, which misses some wraps,
  and truncates a `u32` field); `i64` magnitudes up to `2^63 - 1`, as
  `amc`. It goes through two read-only helpers, `<O>_<f>_ReadOk(in)` and
  `<O>_<f>_ReadVal(in)` (each scans the span once).
- `numstr`: base 10 only, `numtype` `u32`/`u64`/`i64`, `min_len ≤ 1`.
  `Getnum(row)` returns the value and `GetnumOk(row)` its validity (`amc`'s
  `bool &and_ok`; CSubset returns one scalar, as `span_parse_u64`/`_ok`);
  `Geti64` returns `Getnum` widened, its validity being `GetnumOk`. The
  digits are `span_parse_u64`/`i64`'s: one or more, a leading `-` for
  `i64`; `-` alone is not valid (`amc`: `0`). `ForAllStrings` is not
  generated (function pointers).
- `substr`: a field with a `dmmeta.substr` record has no storage; its
  `dmmeta.field` line is dropped when the schema is read. The source must
  be an `rpascal` `Smallstr` of the same ctype. `Get(row)` and `Get2(s)`
  return the `Pathcomp` window as a span (a window onto the source), not a
  value of the field's type; reading it into that type is the caller's
  (`span_parse_*`, `SetStrptr`). `Get2` is generated for every ctype (`amc`:
  `ssimdb` namespaces only). `Field.Concat` is not generated (it builds a
  heap string). Rejected in a `cfmt` ctype.

### 4.31 `Alias`, `Delptr`, `Ctype.Init`, `Bitset.bitcurs` (card `t6a`)

- `Alias`: the source must be a scalar `Val` (`u8`, `u32`, `u64`, `bool`)
  of the same ctype and type (`amc` takes any field `AssignExpr` can
  assign). `ReadStrptrMaybe` exists only where the source has an ssim
  reader (the owner has a `cfmt`); it is not one of the line's attributes
  (`amc`'s `ReadFieldMaybe` and its command-line reader accept the alias's
  name).
- `Delptr`: `Access` returns `T *` (`amc`: `T&`) and traps 5 when the
  allocator refuses (`amc`: `FatalErrorExit`); the value starts at `T`'s
  zero, and a non-zero `dflt:` is still rejected (`amc` constructs
  `T(dflt)`). `Delete` frees the block with `amcc_free`. No `Init` (a new
  owner is zero, the pointer `NULL`) and no `Uninit`: AMCC runs no
  destructors, so deleting or reusing the owner does not free the value —
  the client calls `Delete` first (`amc`: the owner's destructor does).
  `T` must be a scalar or a record (`amc`: any `cpptype`).
- `Ctype.Init`: `<C>_Init(parent)` (the root's: no parameter) writes the
  non-zero defaults only, and is not called by `Alloc`: rows stay cleared
  to zero, as every allocation theorem says, and the client calls `Init`
  after `Alloc` (`amc`'s constructor calls `Init`). Only a `u8`, `u32`,
  `u64` or `bool` `Val` may have a non-zero `dflt:` (decimal, or `true`);
  any other is rejected by the reader, as before. The ssim reader still
  starts an absent attribute at zero, not at its default.
- `Bitset.bitcurs`: for the one-word bit set only (no array forms yet). The
  struct holds the owner and the bit (`amc`: the word pointer, the count
  and the bit); `Next` and `Reset` search with a loop over the word's `W`
  bits (`amc`: `u64_BitScanForward`); `Access` returns the bit (`amc`:
  `int&`), `ValidQ` is `bit < W`.
- `Bitset.ExpandBits`, `AllocBit` are not generated: `amc` emits them only
  for a `Tary` or counted `Inlary` of words, and AMCC generates neither for
  an integer element (card `bitset-tary`).

### 4.33 Length-framed messages; the Kafka codec (card `t6c`)

- **The `Opt` record is inline.** AMCC's memory has nothing past a struct,
  so an `Opt` field `f` of type `C` is the member `C f` the template adds to
  the owner (`amc`: the bytes after `sizeof(parent)`); the owner's length
  field (`dmmeta.lenfld`) says whether it is there, as in `amc`. `sizeof`
  is the packed size of the declared fields (`Msgs.wireSize`: scalars,
  nested records, `Smallstr` arrays; the `Opt` itself and `Bitfld`s count
  nothing); a message may hold only `Val`, `Pkey`, `Smallstr` and `Bitfld`
  fields and one last `Opt`. An `Opt` needs a `dmmeta.lenfld` on its owner
  (`amc` accepts none, and `Get` is then always `NULL`).
- **The length tests are exact.** `Get`'s `sizeof(P) + sizeof(C) <=
  length` (and, for a record with its own length field, its two further
  tests) are made on `uint64_t` with `extra` moved to the side where it is
  non-negative, so they are the integer inequalities `amc` writes on `i32`,
  without its overflow. Length fields are `u8` or `u32`, `scale` 1 … 65535,
  `|extra|` below 65536 (`amc`: any integer field and `i32`s).
- `GetMsgLength(row)` returns `uint32_t`, `field * scale - extra` modulo
  `2^32` (`amc`: `i32`, the same bits).
- `Opt.Print(row, out)` writes the record's ssim line into the caller's line
  from its start (`C_Print`) and returns its length, `0` when the record is
  absent (`amc` appends to a `cstring`; `Msgs` dispatch for a `typefld` is
  not generated). Emitted when the record has a `cfmt`.
- `Opt.ReadStrptrMaybe(row, s)` reads the record with `C_ReadStrptrMaybe`
  and, on success, sets the owner's length field to the least value that
  makes the record present (`cover`); emitted when the record has a `cfmt`
  and no length field of its own. `amc` reads only a record that has a
  length field, appends it to the message being built (`varlenbuf`), sets
  the record's length field and leaves the owner's to the owner's reader.
- Not emitted: `Ctype.GetMsgMemptr` and `Opt.Getary` (a struct's bytes as a
  span: a span is a window onto a `u8` array, and a struct in AMCC's memory
  is a value, not bytes); a `Varlen` tail with a `dmmeta.lenfld` (card
  `varlen-elem`).
- **Kafka** (`dmmeta.ckafka`, `dmmeta.fkafka`): generated for fields of
  `u8`, `bool`, `u32`, `u64` and `i64` (Kafka's `int8`, `boolean`, `uint32`,
  `int64` as two's complement); rejected: `flexible_versions` (tagged
  fields and compact encodings), `nullable_versions`, `tagged_versions`,
  `kind:response` (its decoder writes `request_api_version`), other field
  types (`i16`, `i32`, strings, byte arrays, arrays, records: CSubset has no
  signed or 16-bit type, and no growing buffer). The version is `uint32_t`
  (`amc`: `i16`); a field's versions are checked in full (`amc` omits the
  bound it shares with the ctype's, the same answer). `KafkaEncode(row, out,
  pos, version)` writes into the caller's line from `pos` and returns the
  position after; it writes nothing and returns `pos` when the version is
  not valid or the bytes do not fit (`amc` appends to a growing `ByteAry`).
  `KafkaDecode(row, s, version)` reads from the start of the span and checks
  that the span holds the whole encoding before writing anything (`amc`
  decodes field by field, may stop half way, and advances the caller's
  `memptr`; the length consumed here is `encLen version`).
- Not generated: `FastEncode`, `FastDecode` (FAST: stop-bit integers,
  presence maps, operator dictionaries kept across messages, templates;
  no corpus ctype has a `dmmeta.cfast`); `FixEncode` (emitted by `amc` only
  for `dmmeta.cfast` ctypes, the FAST template's FIX rendering; the FIX
  gateway lives in OpenACR).

### 4.32 A ssim line into a new row; string fields compared (card `t6b`)

- `<E>_InsertStrptrMaybe(s)` (one per `cfmt` ctype with a root `Tpool`)
  reads the line into the row `Alloc` gives, then calls `XrefMaybe`; on
  either refusal the row goes to `Delete` and the call returns `NULL`.
  `amc`'s `Global.InsertStrptrMaybe` reads into a value, calls the table's
  user-written `InputMaybe` (usually `InsertMaybe`, a copy), and counts the
  error; AMCC reads in place (no copy) and has no error counter or text.
  `<Root>_InsertStrptrMaybe(s)` dispatches by the line's first word against
  each table's tag in declaration order (`amc`: `GetTypeTag`, then a switch
  on the `TableId` enum); a line no table takes returns `false`.
- `<E>_InsertMaybe(rhs)` is generated in a schema with a `cfmt`, for a ctype
  with a root `Tpool` whose fields are all scalar `Val`s; `amc` generates it
  for every pool whose ctype can be copied. The copy is field by field
  (`amc`'s `CopyIn`). A ctype with a string or array field gets none.
- Not generated: `Io.LoadStatic` (static tuples as compiled-in strings) and
  `Pool.UpdateMaybe` (`dmmeta.finput update:Y` is not read).
- `dmmeta.fcmp` is read on an `rpascal` `Smallstr` only; `versionsort:Y`
  and `extrn:Y` are rejected. The field gets `C_f_Cmp` and `C_f_Lt` over
  the library `span_cmp` (`u8` `0`/`1`/`2`, as `Ctype.Cmp`); `amc`'s private
  `Nextchar` is `span_cmp`'s case fold and is not emitted. Bytes compare
  unsigned, the first difference deciding and a proper prefix below, as
  `amc`'s loop; `casesens:N` folds `A`…`Z` to `a`…`z`.
- A `ccmp` ctype may now hold `rpascal` `Smallstr` fields (card `t5c`
  rejected them). Its `Cmp`, `Eq`, `Lt`, `Min`, `Max` run `span_cmp` once per
  string field, then one expression; a string field without `fcmp` compares
  in byte order (`amc`'s `strptr_Cmp`). `Eq` is "`Cmp` is `1`", so a
  `casesens:N` field is equal without case (`amc`'s `Eq` compares bytes).
  `Update`, `UpdateMin`, `UpdateMax` (a string is copied by a loop) and
  `Hash` (`chash`) are not generated for such a ctype; `chash` is rejected.
- The `Fconst` field in a `cfmt` ctype (card `t5a`'s rejection) stays
  rejected; see `docs/port/reports/t6b.md`.

### 4.34 AMCC container extensions (`amcc.lru`, `amcc.winmm`, `amcc.wheel`, `amcc.rangemap`, `reftype:Ufind`)

These are AMCC-specific extensions beyond `amc`'s `dmmeta` vocabulary, all
prefixed `amcc.*` (except the new `reftype:Ufind`) so existing `amc` schemas
remain byte-for-byte unaffected:

- `amcc.lru` (card `lru`), `amcc.winmm` (card `winmm`), `amcc.wheel` (card
  `wheel`), and `amcc.rangemap` (card `rangemap`) are attribute records layered
  over existing `Llist`, `Inlary`, and `Rbtree` fields rather than new
  reftypes. `amcc.lru` and `amcc.rangemap` inherit full `dmmeta.xref` and
  `Tpool.Delete` support from their backing `Llist`/`Rbtree`.
- `reftype:Ufind` (card `ufind`) adds a 37th entry to `Dmmeta.Reftype`
  (`Ufind`, not present in `dmmeta/reftype.ssim`): an intrusive union-by-rank,
  path-halving disjoint-set forest with per-row `<f>_up`, `<f>_rank` (`u8`),
  `<f>_sz` (`u32`), `<f>_in` (`bool`) and per-owner `<f>_n`, `<f>_nclass`.
  Because union-find is monotone (no element removal or class split), `Ufind`
  is explicitly **not** an `xref` index (`Reftype.isxref .Ufind = false`;
  `dmmeta.xref` on a `Ufind` field is rejected by `Dmmeta.check`).
- `Amcc.Gen.Manifest` (`amcc --manifest`, `docs/CAPABILITIES.tsv`, card
  `manifest`) exports the machine-readable catalog of every construct's
  operations, shared abstract `ModelKind`, `xref` flag, declared cost class,
  and Lean-checked `callSpec`/`viewRule` theorem names.
