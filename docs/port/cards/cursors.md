# Card: cursors — `Reset`, `ValidQ`, `Next`, `Access` for every index

## 0. Header

| | |
|---|---|
| id | `cursors` (branch `port/cursors`) |
| reftype | `Llist`, `Thash` (chained), `Ptrary` (both forms), `Lary`, `Tary`, `Inlary` (fixed and counted), `Bheap` |
| catalog rows | `Llist.curs`, `Llist.delcurs`, `Thash.curs`, `Ptrary.curs`, `Lary.curs`, `Tary.curs`, `Inlary.curs`, `Bheap.unordcurs` → `proved`; `Ptrary.oncecurs`, `Bheap.curs` → `excluded` |
| tier | 2 (`Lary` 388, `Thash` 236, `Ptrary` 135, `Llist` 117 corpus fields), 3 (`Tary`, `Inlary`, `Bheap`) |
| depends on | `lary`, `ptrary`, `ptrary-rest`, `tary-rest`, `inlary-rest`, `llist-rest`, `thash-rest`, `bheap-rest` (all `proved`) |
| reference template | the readers of each reftype (`N`, `qFind`, `First`, `Next`), called by the cursor; `Thash`'s `Chain`/`Bk` for the bucket walk |
| shared files touched | `Gen/Schema.lean` (`cursEmit`, the structs and functions appended), `Gen/Statements.lean` (`cursTerm`, the cursor ops and sections), `Gen/Fuzz.lean` (the `walk` operation), `scripts/randschema.py` (none needed: every drawn index gets cursors), `docs/API.md`, `docs/DIVERGENCE.md` §4.22 |
| budget | S1–S2 1 h, S3 0.5 h, S4 4 h, S5 1 h |
| status | `proved` (2026-11-07; report `docs/port/reports/cursors.md`) |

## 1. Scope

- In: for every field of the reftypes above, a cursor struct
  `<Owner>_<f>_<k>` and `<Owner>_<f>_<k>_Reset(curs, parent)`, `_ValidQ`,
  `_Next`, `_Access` (`k` = `curs`; `delcurs` for `Llist`; `unordcurs` for
  `Bheap`). Emitted for every such field (`amc` emits `delcurs` only with a
  `dmmeta.fcurs` record; an unused function costs nothing).
- Excluded:
  - `Ptrary.oncecurs`: `Reset` sets the array's count to 0 while the rows
    not yet visited keep their membership flags, cleared one by one by
    `Next`; between `Reset` and the end of the walk no representation holds
    (rows flagged in, an empty array), and a body that inserts writes over
    the slots the walk still reads (`amc`'s `elems[0]` is shared). What a
    client gets from it is `RemoveAll` after a walk, which it writes with
    `curs` and `RemoveAll`.
  - `Bheap.curs` (the sorted cursor): it copies the heap into a temporary
    array the cursor owns (`Reserve`, `FreeMem` in the destructor) and pops
    it; AMCC runs no destructors and a cursor owns no block. The walk in key
    order is `First`/`RemoveFirst` on the heap, already proved; the walk in
    array order is `unordcurs`.
  - The open hash (`Ohash`, `Thash` with `open:Y`): not `amc`'s `Thash.curs`
    (its `curs` walks chains); no catalog row.
- Nothing accepted or rejected changes in the checker.

## 2. `amc`'s behavior

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Lary/Tary/Inlary.curs_Reset` | curs, parent | — | `parent`, `index = 0` | — | `tfunc_Lary_curs`, `tfunc_Tary_curs`, `tfunc_Inlary_curs` |
| `…curs_ValidQ` | curs | — | — | `index < N(parent)` (`Tary`, `Ptrary`: the count copied at `Reset`) | |
| `…curs_Next` | curs | — | `index++` | — | |
| `…curs_Access` | curs | valid | — | the element `index` (`qFind`) | |
| `Ptrary.curs_*`, `Bheap.unordcurs_*` | as above | | `Reset` copies `elems`, `n` | `*elems[index]` | `Ptrary_curs`, `tfunc_Bheap_unordcurs` |
| `Llist.curs_Reset` | curs, parent | — | `row = head` | — | `Llist_curs(false)` |
| `Llist.curs_ValidQ` / `Access` / `Next` | curs | `Access`, `Next`: valid | `Next`: `row = row->next` | `row != NULL` / `*row` | |
| `Llist.delcurs_*` | as `curs` | | `Reset`, `Next` also read `next = row->next` (when `row`); `Next` is `row = next` | | `Llist_curs(true)` |
| `Thash.curs_Reset` | curs, parent | — | `bucket = 0`, `prow = &buckets[0]`, then advance over empty buckets | — | `tfunc_Thash_curs` |
| `Thash.curs_Next` | curs | valid | `prow = &row->next`, then advance over empty buckets | — | |
| `Thash.curs_ValidQ` / `Access` | curs | | | `*prow != NULL` / `**prow` | |

Unspecified by `amc`: the walk when the structure changes under it (except
`delcurs`'s current row, and the snapshot of `Ptrary`); the order of a hash.

Divergences (`docs/DIVERGENCE.md` §4.22):
1. The cursor is passed by pointer; `Access` returns the pointer (`amc`: a
   reference). Under the root `Reset` takes no parent, as every AMCC root
   function.
2. `Ptrary`, `Tary` and `Bheap`'s cursors keep the owner and call `N` and
   `qFind` instead of copying the element pointer and count at `Reset`: the
   same walk while the array is unchanged (all `amc` promises); a `Bheap`
   gets a `qFind` (`Ptrary`'s) for it.
3. `Thash`'s cursor keeps the current row and the next bucket to scan instead
   of a pointer to the link (`T **prow`): CSubset has no pointer to a pointer
   field. An internal `Skip` is the advance loop. With no bucket array yet
   (AMCC's empty hash), the walk is empty (`amc` always has buckets).
4. `delcurs`: with no current row `Reset`/`Next` leave `next` as it was, as
   `amc`'s.

## 3. The abstract model

The cursor's meaning is the rest of the walk, a list `rest`:
- arrays: `ACur m cp o v rest`: the cursor at `cp` holds the owner `o` and
  an index `i ≤ |v|`, and `rest = v.drop i` (`v` the array's view: rows for
  `Ptrary`, row values for `Lary`/`Tary`/`Inlary`, the heap array for
  `Bheap`, a permutation of its set);
- `Llist`: `LCur m cp v rest`: `rest` is a suffix of `v` and the cursor's
  `row` is `rest.head?`;
- `delcurs`: `DCur m cp v rest`: empty and `row = NULL`, or `rest = x :: r`
  with `r` a suffix of `v`, `x ∉ r`, `row = x`, `next = r.head?` — so `x`
  itself need not be in `v` any more;
- `Thash`: `TCur m cp o rest`: the cursor holds `o`, the next bucket `i`
  and the row `rest.head?`, and `rest` is the chain from that row followed
  by the chains of the buckets from `i` on; after `Reset` it is
  `chs.flatten`, a permutation of the hash's set.
`ValidQ` is `rest ≠ []`, `Access` the head, `Next` drops it; `Reset` makes
`rest` the whole view. A client's loop therefore visits each row of the view
once, in the view's order.

## 4. The CSubset shape

```c
typedef struct O_f_curs { struct O *parent; uint32_t index; } O_f_curs;   /* arrays */
void O_f_curs_Reset(O_f_curs *curs, O *parent) { curs->parent = parent; curs->index = 0u; }
bool O_f_curs_ValidQ(O_f_curs *curs) { O *parent = curs->parent; _n = O_f_N(parent); return curs->index < _n; }
E *O_f_curs_Access(O_f_curs *curs) { … _i = curs->index; _r = O_f_qFind(parent, _i); return _r; }
void O_f_curs_Next(O_f_curs *curs) { curs->index = curs->index + 1u; }
/* Thash: parent, bucket, row; Skip(curs): if (row == NULL) scan
   for (_j = 0; _j < buckets_n - bucket && _r == NULL; ++_j) _r = buckets[bucket + _j];
   then bucket += _j, row = _r */
```
No allocation, no trap. The functions come after every other function of
the schema (they call the readers).

## 5. Theorems

### 5.1 Call specifications

`Amcc/Gen/CursA.lean` (namespace `Amcc.Gen.Curs`), generic over an array's
`N`/`qFind` specifications: `aReset_spec`, `aValidQ_spec`, `aValidQ0_spec`
(an `N` without parent), `aAccess_spec`, `aNext_spec`; instances
`<rt>_reset`, `<rt>_validQ`, `<rt>_access`, `<rt>_next` for `lary`, `tary`,
`inlary` (fixed), `inlaryV` (counted), `ptrary`, `ptraryH`, `bheap`.
`Amcc/Gen/CursL.lean`: `lReset_spec`, `lValidQ_spec`, `lAccess_spec`,
`lNext_spec`; `dReset_spec`, `dValidQ_spec`, `dAccess_spec`, `dNext_spec`,
`dcur_erase` (removing the current row keeps the cursor).
`Amcc/Gen/CursT.lean`: `tReset_spec`, `tValidQ_spec`, `tAccess_spec`,
`tNext_spec` over `ThashC.G`.
Each writing function states it writes only the cursor's fields (`CW`).
### 5.2 Index / xref: n/a (a cursor is not an index).
### 5.3 View: n/a this card (the client rules over `VIx` are card `cursors-view`).
### 5.4 Laws: n/a (`List.drop`).
### 5.5 Requirement properties: the walk visits the view in order (the
fuzzer's `walk` compares the whole walk with the semantics').
### 5.6 Strengthenings: none.

## 6. Tests

- `scripts/ssim/cursors.ssim`: every reftype above, on the root and on a
  pooled row (`Book`), a unique and a non-unique hash, both `Ptrary` forms,
  both `Inlary` forms.
- `scripts/fuzz.sh scripts/ssim/cursors.ssim 4000 1 2 3`, also `FAULT=7`: the
  operation `walk <cursor> [owner]` runs a whole walk on a fresh cursor, in
  the semantics and in the C driver, and compares the rows visited.
- `schema-proofs.sh --random 1 2 3 4 5`: every random index gets cursors.

## 7. Acceptance checklist

- [x] rows `proved` / `excluded` as §0
- [x] every theorem in §5, no `sorry`/new `axiom`
- [x] gates
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.22
- [x] report

## 8. Files to read

`Amcc/Gen/Curs.lean`, the readers' specs (`LaryC`, `TaryC`, `InlaryProof`,
`InlaryVarProof`, `PtraryC`, `PtraryH`, `BheapC`, `LlistProof`), `ThashC`
(`Chain`, `Bk`, `Rep`), `Amcc/Logic/Ex.lean` (`ex_forW_inv`).

## 9. Open questions

- `delcurs` for every `Llist`, not only with `dmmeta.fcurs`. Default: every.
