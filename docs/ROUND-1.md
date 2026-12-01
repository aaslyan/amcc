# Round 1: a schema in, generated C and its theorems out

*Scope document for this round. `docs/GOALS.md` stays canonical: everything
here is a subset of amc's real capability, chosen by what is needed first.
Nothing outside this list is done in this round; it is not dropped, it is
later.*

## The deliverable

Any schema the checker accepts that uses only the reftypes and records below
goes through `amcc --ssim <spec> --out <dir>`. The result is:

1. one C file plus a header, amc's API adapted to C, compiling with
   `-Wall -Wextra -Werror` under gcc and clang;
2. a Lean module stating what each generated function does. The statements
   are **instances of theorems proved once per reftype, for every accepted
   schema**, not proved again per schema.

`scripts/ssim/round1.ssim` is the test schema. It uses every reftype and
record in scope, with a row (`Item`) in five indexes at once through xrefs.
Every check in this round runs on it.

## In scope

| Reftype or record | What is needed |
| --- | --- |
| `Pkey`, `Val` (scalars `u8`, `u32`, `u64`, `bool`) | fields; `Pkey` is the key that `thash`/`sortfld` name |
| `Upptr` | the parent pointer an xref's `via` sets and clears |
| `Llist` (`zd`: doubly linked, tail, count; `dmmeta.llist havetail havecount`) | Insert (at tail), Remove (any member), First, Next, Last, Prev, RemoveFirst, InLlistQ, N, EmptyQ |
| `Atree` (AVL, `dmmeta.sortfld`, ascending) | Insert, Remove, First, Last, Next, Prev, Find by key, FirstGe, InTreeQ, N, EmptyQ — generated, not proved this round |
| `Rbtree` (red-black, `dmmeta.sortfld`, ascending; AMCC's own) | the same API as `Atree`; the proved sorted index of this round |
| `Ptr` | a plain pointer to one row: Get, Set; no xref, no ownership |
| `Thash` (`dmmeta.thash hashfld unique:Y`, growth inside the call) | InsertMaybe, Find, Remove, N, Reserve |
| `Tpool` (rows from the allocator oracle; `Stmt.alloc`/`free`) | Alloc, AllocMaybe, Delete, Reserve |
| `Inlary` of a ctype (`min = max`, here 2) | index by a scalar field (`Root.group[i]`); each element is a full ctype with its own fields |
| `Bheap` (`dmmeta.sortfld`) | Insert, Remove, First, RemoveFirst, InBheapQ, N |
| `Tary` | Alloc (append), N, index read, RemoveAll, Reserve |
| `dmmeta.xref` (`inscond`, `via`) | `XrefMaybe` inserts a row into every index whose `inscond` holds and sets each `via` Upptr; `Unxref` undoes it; `Delete` = Unxref then free |

The records `dmmeta.sortfld`, `thash`, `llist`, `tary`, `xref`, `inlary` (with `min`)
and comments are read, checked and round-tripped by the ssim reader.

## Allocation: the verified allocator, in Lean and in C

The proofs already take the allocator oracle from `verified-alloc`'s laws
(vendored in `deps/verified-alloc/`, tag `v0.1.0`, `Amcc/Alloc.lean`,
`ofValloc`). The generated C must run on the same allocator:
- Ship the runtime header the printer includes, `amcc_alloc.h`, implemented on
  `verified-alloc`'s `alloc.h` (`deps/verified-alloc/alloc.h`, copied to
  `runtime/valloc.h`):
  - `amcc_alloc` takes a row from a verified pool for that row size, one pool
    per size, chunks from one TLSF heap;
  - `amcc_alloc_n` takes an array from the TLSF heap;
  - `amcc_free` and `amcc_free_n` return the memory to the same place.
- The mapping, which size goes to which pool and arrays to the heap, is the
  one `Alloc.lean` states, so the Lean oracle and the C agree by
  construction.
- The region source is the only thing the client supplies (for example
  `malloc`).
- No `malloc` or `free` anywhere else in generated or runtime C.
- The smoke and differential tests link against it, including fault
  injection on the region source to exercise the refusal paths.

## Out of scope this round

Lpool, Blkpool, Lary, Ptrary, Delptr, Count, Hook, Cursor, field hooks,
`basepool` chains, Smallstr beyond today's work, every other amc record, and
everything `amc` generates that no reftype above needs. If something in scope
cannot be done without one of these, stop and say so.

## The facts to prove (the storage contract)

For each reftype in scope, state an abstract view of the field and prove each
generated operation against it, under the reftype's representation
invariant. The views are:
- `Llist` and `Tary`: the list of rows;
- `Atree` and `Bheap`: the list sorted by the sort field, or the multiset with
  its minimum;
- `Thash`: a finite map from key to row;
- `Tpool`: the set of live rows.

The facts every client needs, in plain terms:

1. **Insert then find.** After an insert, find by key returns that row. For
   Llist and Tary, the row is the new last element.
2. **No phantom rows.** A row never inserted, or removed since, is not found
   and is not met by any walk.
3. **Walk order.** Llist First/Next visits rows in insertion order. Atree
   First/Next visits them ascending by the sort field, and Last/Prev
   descending. Bheap First is a minimum. Tary is visited in index order.
4. **Exact effect.** Each operation changes its field's view exactly as
   stated: insert adds one row, remove takes away exactly that row, and
   nothing else in the view moves.
5. **Frame.** An operation on one field leaves every other field's view and
   every row's other fields unchanged. This is the composition law: one row
   can sit in several indexes, and the theorems compose without new proof.
   Build it on the field-level footprints and the frame rule already in
   the repo.
6. **Xref is all or nothing.** `XrefMaybe` either inserts the row into every
   index whose `inscond` holds and sets every `via`, or, when a unique
   insert fails, changes nothing. `Unxref` removes it from exactly those
   indexes and clears the `via`s.
7. **Allocation.** `Tpool` Alloc returns a fresh row, distinct from every
   live row, or fails as a value when the oracle refuses. Delete returns the
   row. The oracle is the verified allocator's laws (`Valloc.Contract`),
   cited, not re-proved.
8. **Growth.** `Thash` growth inside InsertMaybe keeps the map and every
   other fact.

Publish them per reftype in `docs/API.md`: operation, C signature,
precondition, effect on the view, and theorem name.

## Performance (measured, not proved)

Llist ops are O(1). Atree insert, remove and find are O(log n); Next/Prev are
amortized O(1). Thash is O(1) expected, with growth amortized. Tpool is O(1).
Report ns/op for each hot operation on the test schema at 10³ to 10⁶ rows
in `docs/BENCH.md`. Profile with gprof only.

## Material already in this repository

- The program logic, `Stmt.alloc`/`free` with the allocator oracle, and the
  field-level footprints and frame rule. These carry over unchanged.
- The `IList`, `OrdList` and `HashIdx` work, proofs of a FIFO list, a
  balanced tree threaded by a sorted list, and open addressing with growth.
  This is starting material for `Llist`, `Atree` and `Thash`. Fold it into
  those reftypes and delete the copies; no second container of the same kind
  stays.
- The existing `Llist` (`zdl`), `Thash` (fixed buckets), `Pool` and `Xref`
  templates, extended to the forms above.

## Docs to retire in this round

`docs/EXCHANGE-ROUND.md`, `docs/EXCHANGE-NEEDS.md`, `docs/EXCHANGE-API.md`
and `PROMPT-EXCHANGE-ROUND.md` describe an earlier, wrong direction.
- Delete them.
- Move any reftype fact worth keeping from `EXCHANGE-API.md` into
  `docs/API.md`, stated generically.
- Update `README-VENDORED.md` and `docs/PLAN.md` to this round.

## Acceptance: every table in the schema gets its Lean properties

The round is done only when this holds for **any** schema the checker
accepts, not just the test schemas:

1. `amcc --ssim <spec> --out <dir>` writes, next to the C, a Lean file with
   the properties of every table and field in the schema. For each index
   field (Llist, Rbtree, Thash, Bheap, Tary, Inlary) and each row type
   (Tpool, Upptr, Ptr, Xref), that is facts 1–8 above, stated for that field
   and proved.
2. Those proofs are **instantiations only**: the per-reftype theorems
   applied to that schema's fields, closed by `rfl`, `decide` or
   application. There is not one hand-written proof line per schema.
3. `lake build` on the generated file succeeds with no `sorry` and standard
   axioms. Changing the schema (adding a field or a table, changing a sort
   field, adding an xref) and regenerating gives a new Lean file that builds
   the same way, with no proof edits.
4. **A check enforces it:** `scripts/schema-proofs.sh` generates and builds
   the Lean file for every schema in `scripts/ssim/`, including at least
   one written without looking at the templates. Add a random-schema mode:
   draw a schema from the in-scope reftypes and records with random tables,
   fields and xrefs, accept it, generate it and build it, for several seeds.
   A failure means a per-reftype theorem is too narrow; fix the theorem, not
   the schema.

A field whose reftype isn't proved yet gets no theorem. The generated file
lists it under "not covered" by name, so nothing is silently unproved.
