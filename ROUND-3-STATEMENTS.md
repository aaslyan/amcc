# Round 3 — what will be proved (statements only, for review)

Goal: a client writes a short loop in the C subset that calls the generated
functions, and proves it correct **without ever mentioning memory**. Today
every theorem is per container and stated on `Mem` (`Llist.Rep c m o qs`,
`PWrites …`); the client has to compose them and prove the frames itself.
Round 3 adds one layer on top, generated per schema and proved once
generically, as in rounds 1–2. Nothing below is about any particular client.

Notation: `S` is a schema; everything named `S.…` is generated from it.
`Ref` is a row identity (today's block number `b`, path `rowP b`), opaque to
clients.

## 1. The database view (pure Lean, no `Mem`)

For each ctype `T` of `S`:

```lean
structure S.T.Row where          -- one field per Val/Pkey field of T, with its Lean type
  f₁ : UInt64; f₂ : Bool; …      -- and per Ptr/Upptr field: Option Ref
```

and one record for the whole database:

```lean
structure S.State where
  -- each Tpool table: its live rows
  T     : Ref → Option S.T.Row                    -- one per Tpool field
  -- each index field F of owner type O over element type E:
  F     : S.O.Owner → S.F.View                    -- Owner: a Ref, the root, or (Ref, inlary field, i)
  -- root Val fields, Tary contents, …
```

with the view of an index fixed by its reftype:

| Reftype | `View` | Meaning |
|---|---|---|
| Llist | `List Ref` | the list in order, head first |
| Rbtree | `List Ref` | ascending by `sortfld`; equal keys in insertion order |
| Thash (chained, open) | `List Ref` | the members; keys pairwise distinct when `unique:Y` |
| Bheap | `List Ref` | the members as a multiset (order not meaningful) |
| Tary | `List S.E.Row` | the rows, index `i` is element `i` |
| Inlary of a ctype | — | not a view: element `i` is an owner `(r, f, i)` |
| Ptr, Upptr | in `Row` | `Option Ref` |

## 2. The abstraction

```lean
def S.Abs (m : Mem) (s : S.State) : Prop
```

"Memory `m` holds database `s`": every table's `PoolRep`, every index's `Rep`
of its view, every live row's fields decode to its `Row`, the separation
facts. Plus a client-level well-formedness predicate, separate from `Abs`:

```lean
def S.Wf (s : S.State) : Prop
  -- every index member is a live row; a row is in at most one owner's index per field;
  -- Rbtree views sorted; unique Thash keys distinct;
def S.XrefOk (s : S.State) : Prop
  -- for each xref (F, inscond C, via V): a live row r is in F (V r) ↔ C r
```

Proved generically:

```lean
theorem S.abs_init  : S.Abs (S.initMem) S.State.empty                    -- after the root's init
theorem S.abs_wf    : S.Abs m s → S.Wf s
```

## 3. Every generated function as a function on the view

For each generated function `f` of `S`, a pure specification

```lean
def S.f.Pre  (s : S.State) (args : S.f.Args) : Prop
def S.f.Post (s : S.State) (args : S.f.Args) (s' : S.State) (ret : S.f.Ret) : Prop
```

and one theorem, instantiated per schema (by instantiation only, as today):

```lean
theorem S.f_correct (h : S.Abs m s) (hp : S.f.Pre s args) (d : Nat) :
    ∃ m' r, callAt S.prog (d + k) m "f" (S.f.enc args) = .ok (m', r) ∧
      ∃ s' ret, S.Abs m' s' ∧ r = S.f.encRet ret ∧ S.f.Post s args s' ret
    -- or, only for a function that can allocate, the call traps because the allocator refused
```

**The frame is automatic:** `Post` says `s' = { s with <the fields f changes> := … }`,
so every other table, row and index is equal by construction. No `PWrites`,
no footprints, no `SepOn` in the client's proof.

The posts, per reftype (owner `o`, row `r`, key `key r` the `hashfld`/`sortfld`):

- **Tpool**:
  - `Alloc`: `ret = some r` with `r` fresh, its `Row` all zero and every index
    inside it (Inlary elements included) empty. Or `ret = none` and `s' = s`.
  - `Delete r`: `r` leaves every index it is in, and its row is gone.
- **Xref**: `XrefMaybe r` inserts `r` into every xref'd index whose inscond
  holds, at owner `via r`. It returns `false` and `s' = s` exactly when a
  `unique:Y` hash already holds `r`'s key: all or nothing. `Unxref r` removes
  `r` from all of them.
- **Llist**:
  - `Insert o r` gives `F o ++ [r]` (or `r :: F o` for head insert).
  - `Remove o r` gives `(F o).erase r`.
  - `First o = (F o).head?`.
  - `Next r` is the element after `r`.
  - `N o = (F o).length`.
  - `EmptyQ`, `InLlistQ`.
- **Rbtree**:
  - `Insert o r` gives `insertSorted key r (F o)`, placing `r` after the equal keys.
  - `Remove o r` gives `erase`.
  - `First`/`Last` are the head and the last element.
  - `Next`/`Prev` are the neighbours in `F o`.
  - `Find o k` is the first element with key `k`.
  - `FirstGe o k` is the first element with key `≥ k`.
- **Thash**:
  - `InsertMaybe o r`: if some `x ∈ F o` has `key x = key r`, it returns
    `false` and `s' = s`. Otherwise it returns `true` and `F o` gains `r`.
  - `Find o k` returns the member with key `k`, or `none`.
  - `Remove o r`.
- **Bheap**:
  - `Insert o r`.
  - `Remove o r`.
  - `First o` returns some member whose key is minimal, `none` if empty.
    Which member is not specified.
  - `RemoveFirst`.
- **Tary**: `Alloc` appends a zero row; `Find i` reads row `i`; `N`; `RemoveAll`.
- **Ptr**: `Get` reads the field and `Set` writes it.
- **Reserve** and the reserved facts: `Reserve` changes no view. After
  `Reserve n`, the next inserts up to `n` neither allocate nor trap. Stated on
  `S.State` with a capacity component, so a client can prove "no trap" once.

## 4. Field access by the client's own code

The client's loop reads and writes row fields directly (`o->qty`):

```lean
theorem S.read_field  (h : S.Abs m s) (hr : s.T r = some row) :
    readMem m (fldPath (rowP r) "f") = some (S.enc row.f)
theorem S.write_field (h : S.Abs m s) (hr : s.T r = some row) (hfree : S.FieldFree s r "f") :
    S.Abs (writeMem m (fldPath (rowP r) "f") (S.enc v)) { s with T := update r { row with f := v } }
```

`FieldFree s r f` says that writing `f` cannot break an index: `f` is not the
key of an index `r` is in, and not read by the inscond of an xref `r` is in.
Otherwise the client must remove `r`, write, and reinsert, which is the honest
rule.

## 5. A program logic for the client's code over the view

Hoare triples whose state is the view plus the locals:

```lean
def S.Triple (P : S.State → Locals → Prop) (c : Stmt) (Q : S.State → Locals → Outcome → Prop) : Prop :=
  ∀ m σ s, S.Abs m s → P s σ.locals →
    ∃ fuel σ' out, execStmt S.prog fuel c ⟨σ, m⟩ = .ok (⟨σ', m'⟩, out) ∧
      ∃ s', S.Abs m' s' ∧ Q s' σ'.locals out
    -- or the run trapped on a refused allocation (fail-stop), as today
```

The rules, each proved once:
- skip, seq;
- local assignment, with expressions over locals and field reads (§4);
- field write (§4);
- if;
- **while**, from an invariant and a decreasing measure, so the triple is total;
- return;
- **call of a generated function**, from §3;
- **call of a client function**, from that function's own triple, so a client's
  proof is modular per function.

What a client then writes: one triple per function of its loop, proved with
these rules and the §3 posts, plus the theorem connecting the view to its own
specification (for a matcher, "the view's FIFO book is the spec's book").

For round 3 only three of these rules are needed: seq, field write, and call
of a generated function. A client's small helper (for example 4 lines that
write two fields and call one generated insert) is proved with them. `while`
and the modular client-function call can wait until a client needs them.

## Nothing here is new mathematics: port, don't re-prove

Every statement above is a composition of facts that are already proved:

| Statement | Already proved in | What changes |
|---|---|---|
| §2 `S.Abs` (all Reps, row decodes, separation) | the exchange's `spec/Store/A/Coupling.lean`, `Names.lean`, `Paths.lean` (the same conjunction, for one schema) | generated per schema instead of written by hand |
| §3 frame: an operation on one index keeps every other index, row and table | the exchange's `spec/Store/A/Keep.lean` (`keepW`, `noclash`) on AMCC's own `frame_disjoint` / `PWrites` | proved once, generically, over the schema's footprints |
| §3 the post of each function | AMCC's existing call specs (`rep_insert`, `insertMaybe_spec`, `alloc_spec`, `xrefMaybe_spec`, `delete_spec`, …) | the existing spec plus the frame, restated on `S.State` |
| §3 reserved inserts, zero is empty | AMCC round 2 | restated on `S.State` |
| §4 field read and write | the exchange's `spec/Store/A/Reads.lean`, `Facts.lean` | generic over the schema's fields |
| §2 `abs_init` | the exchange's `spec/Store/A/Init.lean`, `InitSpec.lean` | generic |

Those exchange files are about 2,800 lines for one schema. Read them
read-only, at `~/universal/multi-asset-exchange/spec/Store/A/`, and port them.
The exchange side then shrinks to: `proj : Store.State → Db`, and per store
operation one view equality (`proj (post) = db.op …`) plus its helper's
three-rule proof.

## 6. Not in round 3

- Atree stays uncovered.
- No performance work.
- No client-specific statement.

## Acceptance

On the exchange's `store.ssim`, the exchange can prove its queue-insert
interface field (`qPush`: `st_q_push` = two field writes and
`Level_zd_order_Insert`) from §§2–5 alone. That proof is about 30 lines and
never mentions `Mem`, `Rep`, `PWrites` or a path; today it is 359 lines.
