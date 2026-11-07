# Card: cascdel — cascading delete through an index, and `Thash.GetOrCreate`

## 0. Header

| | |
|---|---|
| id | `cascdel` (branch `port/cascdel`) |
| reftype | `Llist`, `Thash` (chained), `Ptrary`; the record `dmmeta.cascdel` |
| catalog rows | `Llist.Cascdel`, `Ptrary.Cascdel`, `Thash.Cascdel`, `Thash.GetOrCreate`, `Thash.Uninit` (taken over from `thash-pool`) |
| tier | 2 |
| depends on | `thash-rest`, `ptrary`, `llist-rest`, `lary` (the `_after` form) |
| reference template | `Llist.rep_removeAll` (a `forN` of a callee), `Lary.removeAll_after` (a callee's behavior as a hypothesis), `ThashC.G.find_spec_nu` (reading a bucket) |
| shared files touched | `Dmmeta.lean` (the record), `Ssim/Schema.lean` (its reader), `Gen/Schema.lean` (emission after the pools), `Gen/Statements.lean` (a `cascdel` section), `Core.lean` (an import), `scripts/Statements.lean`, `scripts/randschema.py`, `Gen/Fuzz.lean`, `docs/API.md`, `docs/DIVERGENCE.md` |
| budget | S1–S2 1.5 h, S4 4 h, S5 1 h; `GetOrCreate` what is left |
| status | `proved` except `Ptrary.Cascdel` (`ptrary_after` proved; accepted once an xref over a `Ptrary` is, card `ptrary-rest`) (2026-11-07; report `docs/port/reports/cascdel.md`) |

## 1. Scope

- In: `Cascdel()` of a `Llist`, a chained `Thash` (any key, either
  uniqueness: `ThashC.G`), a `unique:Y` `Ptrary`; each deletes every row of
  the index through the element's pool `Delete`.
- `Thash.GetOrCreate(key)`: in scope; proved if the budget allows, else
  `emitted` with the reason (§9).
- Excluded: `Thash.Uninit` (frees the bucket block from the owner's
  destructor; AMCC runs no destructors, as `Lary.Uninit`, `Tary`'s and
  `Ptrary`'s are excluded; `amc` itself skips it under the root).
- **Emitted only with `dmmeta.cascdel field:<owner>.<field>`**, as in `amc`
  (`field.c_cascdel`). The record is read and printed; it is accepted on a
  `Llist`, a chained `Thash`, a `Ptrary`. Rejections (exact messages,
  `loc` = `cascdel <owner>.<field>`):
  - another reftype: `{loc}: not a record for a <R> field` (the `fits` table);
  - an open `Thash`: `{loc}: cascdel on an open:Y Thash is not generated this round`;
  - a `unique:N` `Ptrary`: `{loc}: Ptrary with unique:N cannot be cascdel` (`amc`'s `amc.explicit_multi_delete`);
  - no `Tpool` of the element under the root: `{loc}: the element <E> has no Tpool under the root`;
  - the field is not one of the element's xrefs (no `dmmeta.xref`): `{loc}: <owner>.<field> has no dmmeta.xref, so Delete would not take the row out`.

## 2. `amc`'s behavior

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Llist.Cascdel` | parent | — | `while (First()) Delete(First())` | — | `tfunc_Llist_Cascdel` |
| `Ptrary.Cascdel` | parent | `unique:Y` | `n0 = n; n = 0`; for `i = n0-1 … 0`: clear the row's flag, `Delete(elems[i])` | — | `tfunc_Ptrary_Cascdel` |
| `Thash.Cascdel` | parent | — | if `n`: for each bucket, walk its chain, saving `next` before `Delete(elem)` | — | `tfunc_Thash_Cascdel` |
| `Thash.GetOrCreate` | parent, key | pool and xref exist | `Find(key)`; if none: `Alloc`, set the key, `XrefMaybe`; on `false` `Delete` the row and `vrfy` fails (throws) | the row (by reference) | `tfunc_Thash_GetOrCreate` |
| `Thash.Uninit` | parent | — | frees the bucket block (skipped under the root) | — | `tfunc_Thash_Uninit` |

`Delete` is `DeleteExpr`: the element's first pool's `Delete`, with the
parent only when the pool is not global. Cascdel is called from the
owner's `Uninit` in `amc`; in AMCC it is a function the client calls.

Divergences (`docs/DIVERGENCE.md` §4.20):
1. **Ptrary**: `amc` clears `n` and the flags first so that each
   `Delete`'s `Remove` finds nothing (its comment: "somewhat of a hack");
   AMCC deletes the last row `n` times, and the row's own `Remove` takes it
   out. Same order (last to first), same end state.
2. **Thash**: the chain is not walked with a saved `next`; the head of
   bucket `b` is deleted while bucket `b` is non-empty (at most `n` times),
   then the next bucket. `Delete` takes the head out, so the next head is
   `amc`'s saved `next`: same order.
3. **Llist**: a `forN` of `n` rounds of `First` + `Delete` in place of the
   unbounded `while`.
4. **The pool must be a `Tpool` under the root** (CSubset's pools with
   `Delete`); `amc` takes the first instance of any pool.
5. `GetOrCreate` returns `E *` and traps (code 7, `trapCreate`) where
   `amc`'s `vrfy` throws; a refused `Alloc` traps as `Alloc` does.

## 3. The abstract model

The index's model, as its card has it: `Llist.Rep m o qs` (a list),
`ThashC.G.Rep m o rs` (a set as a duplicate-free list), `PtraryC.Pa.Rep m
o A` (a list). `Cascdel` maps any of them to the empty one.

What the pool's `Delete` does to the rest of the database is `Delete.delete_spec`'s
business and depends on every index of the element, so the cascade states it
as a hypothesis on an invariant `I` the client picks (as `Lary.removeAll_after`
does with `Unxref`): `I m xs` implies the index holds `xs`, and `Delete` of
the row `Cascdel` picks next, from any memory satisfying `I m xs`, returns
with `I m' xs'` for `xs'` the index without that row. A client discharges it
with `delete_spec` (the row leaves every index, `Ix.dl`).

## 4. The CSubset shape

`del` is the pool's `Delete` (`<Root>_<pool>_Delete`, no parent argument).

```c
void O_f_Cascdel(O *parent) {            /* Llist */
  _k = parent->f_n;
  for (_i = 0; _i < _k; ++_i) { _r = O_f_First(parent); del(_r); }
}
void O_f_Cascdel(O *parent) {            /* Ptrary */
  _k = parent->f_n;
  for (_i = 0; _i < _k; ++_i) { _r = O_f_qLast(parent); del(_r); }
}
void O_f_Cascdel(O *parent) {            /* Thash */
  _k = parent->f_n; _nb = parent->f_buckets_n; _a = parent->f_buckets_elems;
  for (_b = 0; _b < _nb; ++_b)
    for (_j = 0; _j < _k && (*_a)[_b] != NULL; ++_j) del((*_a)[_b]);
}
E *O_f_GetOrCreate(O *parent, K key) {   /* unique scalar-key Thash */
  _r = O_f_Find(parent, key);
  if (_r == NULL) {
    _r = pool_Alloc(); _r->key = key;
    _ok = E_XrefMaybe(_r);
    if (!_ok) { pool_Delete(_r); trap 7; }
  }
  return _r;
}
```

Emitted after the pools (they call `Delete`). No new CSubset features.

## 5. Theorems (`Amcc/Gen/CascdelProof.lean`, namespace `Amcc.Gen.Cascdel`)

### 5.1 Call specifications
- `llist_after`: `hI : ∀ m qs, I m qs → Llist.Rep c m o qs`,
  `hD : ∀ m q qs, I m (q :: qs) → ∃ m', callAt p d m del [.ptr q] = .ok (m', none) ∧ I m' qs`,
  `I m qs` → `∃ m', callAt p (d + 1) m (c.fn "Cascdel") (argsV c o) = .ok (m', none) ∧ I m' []`.
- `ptrary_after`: as above with `PtraryC.Pa.Rep`, the last row and `dropLast`.
- `thash_after`: `hI : I m rs → G.Rep m o rs`, and that the bucket count,
  the bucket pointer and every row's stored hash read as in the starting
  memory; `hD : I m rs → q ∈ rs → … I m' (rs.erase q)` → `I m' []`.
- `getOrCreate_found`: `Find` answers `r` → returns `r`, memory unchanged.
- `getOrCreate_created`: `Find` answers `NULL`, `Alloc` returns `q`, `XrefMaybe(q)`
  (key written) returns `true` at `m3` → returns `q` at `m3`.
- `getOrCreate_refused`: … `XrefMaybe` returns `false`, `Delete(q)` → trap 7.
- `getOrCreate_noMem`: `Find` answers `NULL`, `Alloc` traps → the same trap.
  (Each case from its callees' answers, which `find_spec_nu`, `alloc_ok`,
  `xrefMaybe_spec`, `delete_spec` give.)
### 5.2 Index / xref: n/a (uses `Delete`, i.e. `Unxref`).
### 5.3 View: n/a this card (a view-level `Delete` of an indexed row does not exist yet).
### 5.4 Laws: n/a.
### 5.5 Requirement: every row reachable through the index is given to `Delete`, once, and the index is empty after (`I m' []`).
### 5.6 Strengthenings: none.

## 6. Tests

- `scripts/ssim/cascdel.ssim`: root `Db` with a `Tpool` of `Child`
  (xrefs: a root `Llist`, a row-owned `Llist`, `Ptrary` and `Thash` on a
  `Parent` row through a `via`) and a `Tpool` of `Parent`; `dmmeta.cascdel`
  on the four indexes.
- `scripts/fuzz.sh scripts/ssim/cascdel.ssim 4000 1 2 3`, with `FAULT=7`.
- `scripts/schema-proofs.sh --random 1 2 3 4 5`; `randschema.py` draws a
  `dmmeta.cascdel` record now and then.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5.1 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates passed
- [x] `docs/API.md` section; `docs/DIVERGENCE.md` §4.20
- [x] report `docs/port/reports/cascdel.md`

## 8. Files to read

`~/openacr/cpp/amc/{llist,ptrary,thash}.cpp`; `Amcc/Gen/LlistProof.lean`
(`rep_removeAll`, `rep_first`); `Amcc/Gen/PtraryC.lean` (`qLast_spec`);
`Amcc/Gen/ThashFind.lean` (`find_spec_nu`, reading a bucket);
`Amcc/Gen/LaryRemove.lean` (`removeAll_after`); `Amcc/Gen/DeleteProof.lean`.

## 9. Open questions

- `GetOrCreate`'s full composition (`find_spec_nu`, `Tpool.alloc_ok`,
  `xrefMaybe_spec`, `delete_spec`) needs every index of the element's `Ix`
  data for a fresh row; the generated xref sections have it per schema, the
  generic theorem does not. Decided at S4: the four cases are stated from the
  callees' answers (the `_after` form), each answer being a callee's theorem.
- `Ptrary.Cascdel`: emitted and accepted once card `ptrary-rest` lets an
  xref over a `Ptrary` in; then `cascdelDef`/`cascdelSection` already handle
  it (untested until then).
