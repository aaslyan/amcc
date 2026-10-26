Phase 2 checked. I rebuilt `bbe1345` from a clean clone on the server:
- `lake build` has no errors and no `sorry`.
- `scripts/schema-proofs.sh` gives your table exactly.
- Five random seeds of my own (31–35) also pass.
- The statements are real call specifications. For example, `Llist.rep_insert`
  states the view, the exact effect and the write set, and `xrefMaybe_spec`
  is all or nothing, with a trap only on a refused growth.
- The per-schema files are instantiation only.

I also ran it on a larger outside schema: 25 xrefs and every round-1 reftype.
It came to 661 theorems on the standard axioms, with 298 of 345 functions
covered. The 47 it doesn't cover are exactly this phase's work: Bheap, Tary,
Inlary, Ptr, and the xref of an element with a Bheap index.

Your two proposals are accepted: Bheap gets its xref index specification in
this phase, and Tpool Delete composed with Unxref gets a generic theorem. The
build time is fine; don't split further for it.

## One fix first: the fuzzer on a struct-valued field
A `Val` field whose `arg` is a ctype (an inline struct, for example
`field:Owner.cur arg:Cursor reftype:Val`) breaks the fuzz driver. The driver
emits `->cur = 0`, which gcc rejects: "incompatible types when assigning to
type 'struct Cursor' from type 'int'". The generated C itself compiles.
- The driver should skip such fields, or zero them with `memset`.
- Add such a field to `wide.ssim`, and make `randschema.py` draw them.

## Phase 3: the remaining round-1 reftypes, proved the same way
Each item gets the same deliverables as phase 2:
- call specifications per `METHODOLOGY.md` §3;
- instantiation in every schema's generated file;
- its `docs/API.md` entry;
- `randschema.py` draws it.

1. **Bheap** (`dmmeta.sortfld`): Insert, Remove (any member, by its stored
   index), First, RemoveFirst, InBheapQ, N, Reserve.
   - The view is the multiset of rows. First returns a row whose sort key is
     a minimum. Remove takes away exactly that row.
   - Growth inside Insert follows Thash: a refusal is a trap.
   - Give it an `XrefIx` instance, so XrefMaybe and Unxref cover any element
     with Bheap indexes, with or without an `inscond`.
   - Port from the earlier proofs of selection where they help
     (`.../spec/Store/C/ScrSel.lean`, `spec/Store/Select.lean`, read-only).
2. **Tary:** Alloc (append), N, Find and qFind (index read), RemoveAll,
   Reserve.
   - The view is the list of rows. Alloc appends one row at the end, and
     index `i` reads the `i`-th row.
   - Growth refusal is a trap, unless Reserve already covered the size; state
     that case as no trap.
3. **Inlary of a ctype** (`min = max`): Find, qFind, N.
   - N is the constant. Find(i) returns element `i` for `i < N`, and null
     otherwise.
   - **The elements are disjoint,** and this is the fact that matters. An
     operation on any index inside element `i` leaves every index inside
     element `j ≠ i` unchanged. Prove it from the footprints, once, so that a
     client can treat `owner.arr[i].tree` as an ordinary field indexed by `i`
     and get the frame law for free. A schema that uses an Inlary of 2 for two
     symmetric halves relies on this.
4. **Ptr:** Get and Set. Get returns what Set stored, and Set writes only
   that field.
5. **Delete = Unxref then free:** one generic theorem.
   - The row leaves every index it was in, and every `via` is cleared.
   - The row is no longer live in its pool.
   - Every other row and every other field's view is unchanged.
6. **`docs/BENCH.md`:** ns/op for the hot operations on `round1.ssim` at 10³
   to 10⁶ rows. Cover Llist Insert/Remove, Rbtree Insert/Remove/Find/First,
   Thash InsertMaybe/Find/Remove, Tpool Alloc/Delete, Bheap Insert/RemoveFirst
   and XrefMaybe/Unxref of the five-index Item. Use the verified-allocator
   runtime, with gprof only.
   - Also say what one Tpool row costs against a bare pool allocation, since
     each row is its own allocator block (phase-1 decision 4).

**Done means:** on every test schema and every random seed, "not covered"
lists only `Atree` functions. Run the fuzzer on every schema, plain and with
`FAULT`, under ASan and UBSan.

Stop at the end of phase 3, commit, and report as before.
