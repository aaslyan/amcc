# Card: ptrary — the array of row pointers

## 0. Header

| | |
|---|---|
| id | `ptrary` (branch `port/ptrary`) |
| reftype | `Ptrary`, with `dmmeta.ptrary unique:Y heaplike:N` and `unique:N heaplike:N` |
| catalog rows | `Ptrary.Reserve`, `Insert`, `InsertMaybe`, `ScanInsertMaybe`, `InAryQ`, `Remove`, `RemoveAll`, `Find`, `qFind`, `qLast`, `N`, `EmptyQ` → `proved`; `Init` → `excluded`; `First`, `Last`, `RemoveFirst`, `RemoveLast` (heap-like only), `Getary`, `Cascdel`, `Uninit`, `curs`, `oncecurs` → other cards (§1) |
| tier | 2 (135 corpus fields: 101 `unique:Y`, 29 `unique:N`, 5 `heaplike:Y`) |
| depends on | none |
| reference template | `Bheap` (the same owner fields and the same `Reserve`), `Tary` (`Find`, `qFind`, `RemoveAll`) |
| shared files touched | `Dmmeta.lean` (the `ptrary` record: tag, payload, check, `ptraryUnique`), `Ssim/Schema.lean` (its reader), `Ssim/Checks.lean` (the tag list), `Schema.lean` (`generated`, `emitField`), `Statements.lean` (a `Ptrary` section), `docs/API.md`, `docs/DIVERGENCE.md` |
| budget | S1–S2 1 h, S3 0.5 h, S4 5 h, S5 1 h |
| status | `S6` (call specifications proved, 2026-11-07; report `docs/port/reports/ptrary.md`) |

## 1. Scope

- In, for `unique:Y` and `unique:N` (`heaplike:N`): `Reserve`, `Insert`,
  `Remove`, `RemoveAll`, `Find`, `qFind`, `qLast`, `N`, `EmptyQ`; for
  `unique:Y` also `InsertMaybe`, `InAryQ`; for `unique:N` also
  `ScanInsertMaybe` (`amc` emits each only for that uniqueness).
- Excluded, with reasons:
  - `Init`: AMCC's zero state is the empty array (`elems = NULL`, `n = max =
    0`), as for `Tary` and `Bheap`; there is nothing to initialize.
- To other cards:
  - `ptrary-heaplike`: `heaplike:Y` (5 fields) and the four functions `amc`
    emits only for it (`First`, `Last`, `RemoveFirst`, `RemoveLast`). The
    checker rejects it: `ptrary <o>.<f>: heaplike:Y is not generated this
    round` (and `amc`'s `amc.heaplike` check: `heaplike:Y requires unique:Y`).
  - `ptrary-xref`: a `dmmeta.xref` over a `Ptrary` (97 of the 135 fields).
    `dmmeta.reftype` has `isxref:N` for `Ptrary`, and AMCC's checker takes
    that literally: an `xref` record on a `Ptrary` is rejected (`not a
    record for a Ptrary field`). Covering it needs an `IxSpec`
    (`Gen/XrefIx.lean`), in flight in card `thash-g-ixspec`.
  - `Cascdel` (card `cascdel`, with `Llist`'s and `Thash`'s: needs the
    element's pool `Delete`), `curs`/`oncecurs` (card `cursors`),
    `Getary` (an `aryptr` of pointers: CSubset's span is of bytes),
    `Uninit` (no AMCC owner frees its storage yet; with the others).
- Accepted after this card: `reftype:Ptrary` with a `dmmeta.ptrary` record
  (required, as `amc` requires it), `heaplike:N`.

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/ptrary.cpp` (`tclass_Ptrary`: owner fields
`$name_elems`, `$name_n`, `$name_max`; `unique:Y` adds `$xfname_in_ary` on
the element):

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Reserve` | n | — | when `n_used + n > max`: `max := max(4, 2·max)`, realloc; a refusal exits | — | `tfunc_Ptrary_Reserve` |
| `Insert` | row | `unique:Y`: none (no-op when in); `unique:N`: none | `Reserve(1)`, `elems[n++] := &row`; `unique:Y`: only when `!in_ary`, sets it | — | `tfunc_Ptrary_Insert` |
| `InsertMaybe` | row | `unique:Y` only | `Insert` | whether it was not in | `tfunc_Ptrary_InsertMaybe` |
| `ScanInsertMaybe` | row | `unique:N` only | linear scan; when absent, `Reserve(1)` and append | whether it was absent | `tfunc_Ptrary_ScanInsertMaybe` |
| `InAryQ` | row | `unique:Y` only | — | `in_ary` | `tfunc_Ptrary_InAryQ` |
| `Remove` | row | — | `unique:Y`: when `in_ary`, clear it, scan backward for `&row`, shift the rest down one; `unique:N`: compaction removing every occurrence | — | `tfunc_Ptrary_Remove` |
| `RemoveAll` | — | — | `unique:Y`: every row's `in_ary := false`; `n := 0` | — | `tfunc_Ptrary_RemoveAll` |
| `Find` | i (`u32`) | — | — | `elems[i]`, or NULL when `i ≥ n` | `tfunc_Ptrary_Find` |
| `qFind` | i | `i < n` | — | `*elems[i]` | `tfunc_Ptrary_qFind` |
| `qLast` | — | `n > 0` | — | `*elems[n-1]` | `tfunc_Ptrary_qLast` |
| `N` | — | — | — | `n` (`i32`) | `tfunc_Ptrary_N` |
| `EmptyQ` | — | — | — | `n == 0` | `tfunc_Ptrary_EmptyQ` |

Divergences (`docs/DIVERGENCE.md`, card `ptrary`):
- `Reserve` grows by allocate, copy, free (the subset has no `realloc`),
  as `Bheap`'s and `Tary`'s; same end state. A refused growth traps.
- `Remove` with `unique:Y` runs the compaction `unique:N` uses, instead of
  the backward scan and `memmove`: with the row in the array once (what the
  flag means) the resulting array is the same. Cost O(n) either way.
- `ScanInsertMaybe`'s scan does not stop at the first match (no `break` in
  the subset); the answer and the array are the same.
- `qFind`, `qLast` return the pointer (CSubset has no references); `N`
  returns a `u32` (as AMCC's other `N`s).
- An `xref` on a `Ptrary` is rejected (§1).

## 3. The abstract model

- The structure means a **list of rows in order** (`A : List Path`), the
  array's first `n` entries. `unique:Y`: no duplicates, every row's flag set.
- `Insert(q)`: `A ++ [q]` (`unique:Y`, `q`'s flag clear; with it set,
  nothing changes). `ScanInsertMaybe(q)`: `A` when `q ∈ A`, else `A ++ [q]`.
- `Remove(q)`: `A.filter (· ≠ q)` (`unique:Y`, `q ∈ A`: `A.erase q`).
- `RemoveAll`: `[]`. `Find(i)`: `A[i]?`. `qFind(i)`: `A[i]`. `qLast`:
  `A.getLast`. `N`: `|A|`. `EmptyQ`: `A = []`.

## 4. The CSubset shape

Owner fields `<f>_elems : E *(*)[2^31]`, `<f>_n`, `<f>_max : u32`; element
field `<xf>_in_ary : bool` for `unique:Y` only.

```c
void O_f_Insert(O *parent, E *row) {      /* unique:Y; unique:N without the if */
  if (!row->f_in_ary) { O_f_Reserve(parent, 1); _n = parent->f_n; _a = parent->f_elems;
                        (*_a)[_n] = row; parent->f_n = _n + 1; row->f_in_ary = true; } }
void O_f_Remove(O *parent, E *row) {      /* unique:N without the if and the flag */
  if (row->f_in_ary) { row->f_in_ary = false; _n = parent->f_n; _a = parent->f_elems;
    for (_i = 0; _i < _n; ++_i) { _e = (*_a)[_i]; if (_e != row) { (*_a)[_j] = _e; _j = _j + 1; } }
    parent->f_n = _j; } }
```
`Reserve` is `Bheap`'s. No new CSubset features.

## 5. Theorems

### 5.1 Call specifications (`Amcc/Gen/PtraryC.lean`, `PtraryGrow.lean`, `PtraryIns.lean`, `PtraryRem.lean`; namespace `PtraryC.Pa`)

`Pa := { c : FieldCtx, uniq : Bool }`. `Rep m o A`: `n = |A|`, `max = mx`,
`elems` `NULL` with `mx = 0` or a block of `mx` pointers whose first `|A|`
are `A`, `|A| ≤ mx ≤ 2^30`, and when `uniq`: `A.Nodup`, every row's flag
`true`, `SepOn o A`. `opW m o R`: the owner's three fields, the flags of
the rows in `R`, the block `elems` points at.

- `n_spec`, `emptyQ_spec`, `inAryQ_spec`: the count, `A = []`, the flag;
  memory unchanged.
- `find_spec`: `Find(i)` returns `encPtr A[i]?`. `qFind_spec`: `i < |A|` →
  `A[i]`. `qLast_spec`: `A ≠ []` → `A.getLast`.
- `reserve_spec`: as `Bheap.reserve_spec`, on `Pa.Rep`.
- `insert_spec`: `Rep m o A`, fresh memory, `|A| + 3 < 2^29`; `uniq`: `q`'s
  flag `false` and `SepOn o (q :: A)` → a trap (only when `max < |A| + 1`)
  or `Rep m' o (A ++ [q])`, writes in `opW m o (· = q)`, `m'` fresh, the
  block old or fresh. `insert_reserved`: with `max ≥ |A| + 1`, no trap.
  `insert_in`: `uniq`, `q`'s flag `true` → nothing changes.
- `insertMaybe_spec`, `insertMaybe_in`: `Insert`'s, returning `true` / `false`.
- `scanInsertMaybe_spec`: `¬uniq`; `q ∈ A` → `false`, nothing changes;
  `q ∉ A` → `true` and as `insert_spec` (or its trap).
- `remove_spec`: `uniq = false` → `Rep m' o (A.filter (· ≠ q))`;
  `uniq = true`, `q ∈ A` → `Rep m' o (A.erase q)` and `q`'s flag `false`;
  writes in `opW m o (· = q)`. `remove_out`: `uniq`, flag `false` → nothing changes.
- `removeAll_spec`: `Rep m' o []`; `uniq`: every `q ∈ A` has its flag
  `false`; writes in `opW m o (· ∈ A)`.

### 5.2 Index / xref: n/a this card (§1, `ptrary-xref`).
### 5.3 View: n/a this card (no `VIx`; follows the xref card).
### 5.4 Laws: n/a (the model is a list; its laws are `List`'s).
### 5.5 Strengthenings: none.

## 6. Tests

- Schema `scripts/ssim/ptrary.ssim`: a root owning a `unique:Y` array
  (`c_open`) and a `unique:N` one (`c_pick`) of `Order`; a `Customer` row
  owning a `unique:Y` array (`c_watch`).
- Differential: `scripts/fuzz.sh scripts/ssim/ptrary.ssim 4000 1 2 3`, and
  `FAULT=7` (Reserve allocates).
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5` (the new schema
  is among the checked-in ones).
- Checker: `Dmmeta.lean` examples — a `Ptrary` without its record, with
  `unique:N`, with `heaplike:Y`, with `heaplike:Y unique:N`.

## 7. Acceptance checklist

- [x] the twelve catalog rows `proved`, `Init` `excluded`
- [x] every theorem in §5.1, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gates
- [x] `docs/API.md` `Ptrary` section; `docs/DIVERGENCE.md` lines
- [x] report `docs/port/reports/ptrary.md`

## 8. Files to read

`Amcc/Gen/Seq.lean` (`Bheap`), `Amcc/Gen/BheapC.lean` (`Rep`, `Cons`),
`Amcc/Gen/BheapGrow.lean` (`reserve_spec`), `Amcc/Gen/BheapIns.lean`
(`insert_spec`, `pw_trans_fresh`), `Amcc/Gen/TaryC.lean` (`find_spec`),
`Amcc/Gen/Calls.lean`, `Amcc/Logic/Ex.lean` (`ex_forN_inv`),
`Amcc/Gen/Statements.lean` (`bheapSection`), `~/openacr/cpp/amc/ptrary.cpp`.

## 9. Open questions

- Should `Remove` for `unique:Y` scan backward and shift, as `amc`'s does?
  Default: no; one compaction proof serves both uniquenesses, and the
  array it leaves is the same.
