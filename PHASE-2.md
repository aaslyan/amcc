Phase 1 checked. It's good work, and it passed on a second, larger schema
too: 22 ctypes, about 180 fields, 23 xrefs, every round-1 reftype. That
schema generated 4,846 lines of C with all the Find, Insert, Remove,
First/Next, Alloc/Delete and XrefMaybe/Unxref functions present. Answers
first, then three phase-1 fixes, then phase 2.

## Your four decisions: all accepted
1. **XrefMaybe:** the caller sets the `via` Upptr, then XrefMaybe reads it.
   Keep it. That's how clients use it.
2. **Thash:** a multiplicative hash is fine. Note it in `docs/BENCH.md`
   later.
3. **Names:** `<Owner>_<field>_<Op>` is fine.
4. **Tpool:** each row is its own allocator block. Fine, since the
   verified pool hands rows out of chunks anyway. Measure it in phase 3.

Your two proposals are accepted too: delete the old `Templates/Llist`
(zdl) and fixed-bucket `Thash` first, and add a per-function coverage count
to the fuzzer.

## Phase-1 fixes, before phase 2
Every generated function must compile cleanly at `-Wall -Wextra -Werror`
for **every** accepted schema, not only round1.ssim. On the larger schema,
four warnings became errors:
- `<Owner>_<inlary>_N(struct Owner *parent)`: `parent` is unused when the
  Inlary's owner isn't the root.
- An XrefMaybe/Unxref body declares parent locals (`_p8`, `_p9`, `_p10`)
  that are never used. This happens when an xref's `via` is empty on a
  non-root owner.

Add a second test schema to `scripts/ssim/` covering those shapes, and run
the smoke test and the fuzzer on both:
- an Inlary of a ctype under a non-root owner;
- several xrefs with empty `via` on non-root owners;
- one ctype with four or more indexes.

Also generate **Ptr**: a plain pointer field to one row, with get and set,
no xref and no ownership. It's needed this round. Add it to `ROUND-1.md`'s
in-scope table.

## Phase 2: prove by porting, not from scratch
**Decision (user): the sorted index this round is `Rbtree`,** AMCC's own
reftype, a red-black tree.
- `Containers/OrdList` already proves a red-black tree threaded by a sorted
  list. Make `Rbtree` the generated form of that proved tree, with the same
  API as Atree: Insert, Remove, First, Last, Next, Prev, Find, FirstGe,
  InTreeQ, N, EmptyQ, ordered by `sortfld`.
- `Atree` (AVL) stays generated but unproved this round, for amc parity
  later.
- Add an `Rbtree` field to `round1.ssim` next to the Atree one.
- Record it in `docs/DIVERGENCE.md`: Rbtree is AMCC's own; amc has only
  Atree.

**Reuse everything already proved.** Each reftype's proof starts from these
and generalises them from one layout to every accepted schema:

| Reftype | Start from (in this repo) | Earlier proofs of the same algorithm (read-only, another project) |
| --- | --- | --- |
| `Llist` (zd) | `Amcc/Containers/IList/*` | `~/universal/multi-asset-exchange/spec/Store/C/List.lean`, `ListC.lean`, `ListBridge.lean` |
| `Rbtree` | `Amcc/Containers/OrdList/*` | `.../spec/Store/C/Tree.lean`, `TreeC.lean`, `Side.lean`, `SideC.lean` |
| `Tpool` | `Amcc/Alloc.lean`, `Amcc/Spec/Pool.lean` | `.../spec/Store/C/Pool.lean`, `Partition.lean` (a free-list pool proved on memory) |
| `Xref` frame and composition | `Amcc/Containers/*/Footprint.lean`, `Amcc/Logic/*` | `.../spec/Store/C/Footprint.lean`, `Frame.lean`, `Coupled.lean` |
| `Thash` | `Amcc/Containers/HashIdx/*` (with growth) | `.../spec/Store/C/Hash.lean`, `HashC.lean` |
| `Bheap` and selection (phase 3) | — | `.../spec/Store/C/ScrSel.lean`, `spec/Store/Select.lean` (radix selection) |

Fold the `Containers/*` copies into the generated reftypes and delete the
copies. When a lemma exists in one of the read-only proofs and not here,
port it; don't re-derive it. Report, per reftype, how many lines were
ported against how many are new.

Phase 2 order: Llist, Rbtree, Tpool, Xref (all or nothing, plus the frame
law across indexes), Thash. Each one ends with:
- its call specifications per `METHODOLOGY.md` §3;
- the generated Lean file instantiating them for both test schemas, with no
  per-schema proof;
- its `docs/API.md` entry.

Stop after Llist and Rbtree so I can check that the instantiation works on
the larger schema before you do the rest.

## Addendum: many instances, one thread, one allocator
A client runs many matcher-like instances of a schema, but **all on one
thread**. There's no concurrency anywhere: no locks, no thread tests.
- **Many instances are rows,** not separate programs. A schema expresses
  them with a parent table (for example a Book row per instrument under the
  root), and every generated function on a non-root field already takes its
  owner row. A single root per program, `g_<Root>`, is fine.
- **The allocator is one per program, shared.** There's exactly one TLSF
  heap, and it is the only thing that calls the region source. Pools take
  their chunks from that heap, one pool per row size, shared by every table
  and every instance with that row size. `Alloc.lean`'s oracle is the one
  program-wide oracle. Rows of different instances are disjoint because a
  pool never hands out a live row twice.
- **Test:** a schema with many owner rows (thousands of instances),
  exercised by the fuzzer, interleaving operations across instances.
