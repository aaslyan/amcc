# Card: ptrary-rest — `Ptrary` under an xref, heap-like `Ptrary`, the rest

## 0. Header

| | |
|---|---|
| id | `ptrary-rest` (branch `port/ptrary-rest`) |
| reftype | `Ptrary`, with `dmmeta.ptrary` (`unique`, `heaplike`) and `dmmeta.xref` over it |
| catalog rows | `Ptrary.First`, `Last`, `RemoveFirst`, `RemoveLast` → `proved` (heap-like); `Getary`, `Uninit` → `excluded`; xref over a `unique:Y` `Ptrary` (the element's `XrefMaybe`/`Unxref`) covered; `curs`, `oncecurs` stay `todo` (card `cursors`); `Cascdel` is card `cascdel`'s |
| tier | 2 (135 corpus fields; 97 under an xref, all `unique:Y`; 5 `heaplike:Y`) |
| depends on | `ptrary`, `thash-g-ixspec` (both `proved`) |
| reference template | `Xref.llistIx` / `Xref.thashGIx` (`Gen/XrefIx.lean`) for the `IxSpec`; `Bheap` (`Gen/Seq.lean`, `BheapC`, `BheapRem`) for the `idx` field, the swap with the last, `RemoveFirst` by `First` and `Remove` |
| shared files touched | `Dmmeta.lean` (the `xref` fit, the `unique:N` refusal, `heaplike:Y` accepted), `Gen/Schema.lean` (`insertOp`), `Gen/XrefIx.lean` (a `Ptrary` section), `Gen/Statements.lean` (`ixDepth`, `ixSpecTerm`, `ixCtxTerm`, the heap-like specs), `scripts/randschema.py` (a stream of its own), `docs/API.md`, `docs/DIVERGENCE.md` |
| budget | S1–S2 1 h, S3 0.5 h, S4 5 h, S5 1 h |
| status | `proved` (2026-11-07; report `docs/port/reports/ptrary-rest.md`) |

## 1. Scope

- **`ptrary-xref`.** `Xref.ptraryIx`: an `IxSpec` for a `unique:Y`
  `Ptrary`. `amc`'s `XrefMaybe` calls a `Ptrary`'s `Insert`
  (`ctype.cpp`, `tfunc_Ctype_XrefMaybe`: `InsertMaybe` only for `Thash` and
  `Ptr`), which for `unique:Y` appends when the flag is clear; its `Uninit`
  calls `Remove`. AMCC's `insertOp .Ptrary` is `Insert`, returning nothing.
  The checker accepts `dmmeta.xref` over a `Ptrary` (`dmmeta.reftype` says
  `isxref:N`, but `amc` reads xrefs over it: 97 corpus fields).
- Rejected: an xref over a `unique:N` `Ptrary` — the row keeps no flag, and
  `IxSpec` (and `Unxref`'s test) are about a flag. No corpus field has one.
  Message: `xref <O>.<f>: an xref over a unique:N Ptrary is not generated
  (the row has no membership flag)`.
- **`ptrary-heaplike`.** `heaplike:Y` (requires `unique:Y`): the row keeps
  its position in the array, so `Remove` is O(1): the last row moves into
  the hole. `First`, `Last` (`NULL` when empty), `RemoveFirst`, `RemoveLast`
  (`NULL` when empty, else the row taken out). `amc` emits these four only
  for `heaplike:Y`; `RemoveLast` without `heaplike` is not emitted by `amc`
  and is not added.
- Excluded:
  - `Getary`: returns `algo::aryptr<E*>`, an array of pointers; CSubset's
    span is of bytes (as `inlary-rest`'s `Getary`).
  - `Uninit`: frees the block when the owner is destroyed; AMCC runs no
    destructors (as `Tary`, `Lary`, `Inlary`).
- To other cards: `curs`, `oncecurs` (card `cursors`), `Cascdel` (card
  `cascdel`), the view (`VIx`) of a `Ptrary` (card `ptrary-view`).

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/ptrary.cpp`, heap-like (`$xfname_idx : i32` on the
row, `-1` when out):

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Insert` | row | — | when `idx == -1`: `Reserve(1)`, `elems[n] := &row`, `idx := n`, `n++` | — | `tfunc_Ptrary_Insert` |
| `Remove` | row | — | when `idx != -1`: `last := elems[n-1]`, `last.idx := idx`, `elems[idx] := last`, `row.idx := -1`, `n--` | — | `tfunc_Ptrary_Remove` |
| `RemoveAll` | — | — | every row's `idx := -1`, `n := 0` | — | `tfunc_Ptrary_RemoveAll` |
| `InAryQ` | row | — | — | `idx != -1` | `tfunc_Ptrary_InAryQ` |
| `First` | — | — | — | `n ? elems[0] : NULL` | `tfunc_Ptrary_First` |
| `Last` | — | — | — | `n ? elems[n-1] : NULL` | `tfunc_Ptrary_Last` |
| `RemoveFirst` | — | — | `n > 0`: as `Remove(elems[0])` | `NULL`, or the row | `tfunc_Ptrary_RemoveFirst` |
| `RemoveLast` | — | — | `n > 0`: `n--`, its `idx := -1` | `NULL`, or the row | `tfunc_Ptrary_RemoveLast` |

`InsertMaybe`, `Reserve`, `Find`, `qFind`, `qLast`, `N`, `EmptyQ` are the
`unique:Y` ones.

Divergences (`docs/DIVERGENCE.md` §4.18):
- The `unique:Y` flag is `<xf>_in` (`amc`: `<xf>_in_ary`), the name of every
  AMCC index's flag, which `Unxref` tests.
- Heap-like: the row keeps the flag `<xf>_in` and a `u32` `<xf>_idx`, where
  `amc` keeps an `i32` `idx` with `-1` for out: CSubset has no signed type,
  and a new row is zero, which must read as out. `InAryQ` reads the flag.
  `idx` is left as it was when the row goes out.
- `RemoveFirst` and `RemoveLast` are `First`/`Last` then `Remove` (as AMCC's
  `Bheap.RemoveFirst`); the array left is the same.

## 3. The abstract model

- xref: the view is `A : List Path`, `ins A q = A ++ [q]`, `del A q =
  A.erase q`; a row is ready when its flag is clear; every row fits.
- heap-like: `A : List Path`, `Insert q`: `A ++ [q]`; `Remove q` (`q = A[i]`):
  `(A.set i A.getLast).dropLast` (`PtraryH.hdel`); `First`: `A.head?`,
  `Last`: `A.getLast?`; `RemoveFirst`: `hdel A A[0]`, `RemoveLast`:
  `A.dropLast`.
- `Rep` heap-like (`PtraryH.Ph.Rep`): `Pa.Rep` for `unique:Y` and every
  `A[i]`'s `idx` is `i`.

## 4. The CSubset shape

```c
void O_f_Remove(O *parent, E *row) {      /* heap-like */
  if (row->f_in) { row->f_in = false; _n = parent->f_n; _a = parent->f_elems;
    _j = _n - 1; _i = row->f_idx; _e = (*_a)[_j]; _e->f_idx = _i; (*_a)[_i] = _e;
    parent->f_n = _j; } }
E *O_f_RemoveFirst(O *parent) { _r = O_f_First(parent); if (_r) O_f_Remove(parent, _r); return _r; }
```
`Insert` is `unique:Y`'s with `row->f_idx = _n` after the flag.

## 5. Theorems

### 5.1 Call specifications

`Amcc/Gen/PtraryH*.lean`, namespace `PtraryC.Ph` (heap-like): `rep_pa`,
`reserve_spec`, `removeEnd_spec` (the two below, by the row `First`/`Last` names), `insert_spec`, `insert_in`, `insertMaybe_spec`,
`remove_spec`, `remove_out`, `removeAll_spec`, `first_spec`, `last_spec`,
`removeFirst_spec`, `removeLast_spec`, `rep_zero`, `rep_frame`; the readers
(`Find`, `qFind`, `qLast`, `N`, `EmptyQ`, `InAryQ`) through `Pa`'s specs on
`rep_pa`.

### 5.2 Index / xref

`Xref.ptraryIx t p hv (hu : t.uniq = true) hlkI hlkR hlkD : IxSpec p t.c`:
`Rep := t.Rep`, `ins v q := v ++ [q]`, `del v q := v.erase q`, `on :=
t.parFields`, `wn = rn := [t.inl]`, `aux := t.blkW`, `Ready := flag clear`,
`Ok o v q := SepOn o (q :: v) ∧ |v| + 1 ≤ 2^29`, `insOp := "Insert"`,
`kIns := 1`. Heap-like: `Xref.ptraryHIx` with `del := hdel`.

### 5.3 View: n/a (card `ptrary-view`).
### 5.4 Laws: n/a (`List`'s).
### 5.5 Strengthenings: none.

## 6. Tests

- `scripts/ssim/ptrary.ssim`: xrefs over `Shop.c_open` (an `inscond`) and
  `Customer.c_watch` (through `Order.p_customer`); a heap-like
  `Shop.c_heap`.
- `scripts/randschema.py`: `Ptrary` fields from a stream of their own, on
  the root and on row owners, `unique:Y`/`N`, heap-like, half with an xref.
- `fuzz.sh ptrary 4000 1 2 3`, also `FAULT=7`.
- Checker `#guard`s: xref over `unique:Y` accepted, over `unique:N` refused;
  `heaplike:Y` accepted.

## 7. Acceptance checklist

- [x] rows `proved` / `excluded` as §0
- [x] every theorem in §5, no `sorry`/new `axiom`
- [x] gates
- [x] `docs/API.md`, `docs/DIVERGENCE.md`
- [x] report

## 8. Files to read

`Amcc/Gen/Ptrary*.lean`, `Amcc/Gen/XrefIx.lean` (`llistIx`), `IxSpec` in
`Amcc/Gen/XrefProof.lean`, `Amcc/Gen/Seq.lean` (`Bheap`),
`Amcc/Gen/BheapRem.lean`, `~/openacr/cpp/amc/ptrary.cpp`,
`~/openacr/cpp/amc/ctype.cpp` (`XrefMaybe`, `Uninit`).

## 9. Open questions

- Flag name `_in` instead of `amc`'s `_in_ary`. Default: `_in` (one name for
  every index's flag keeps `Unxref` and `IxSpec` as they are).
