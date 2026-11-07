# Card: inlary-rest — the rest of the inline array (`Inlary`): its counted form, `Max`, `rowid_Get`

## 0. Header

| | |
|---|---|
| id | `inlary-rest` (branch `port/inlary-rest`) |
| reftype | `Inlary` of a ctype, with `dmmeta.inlary min max` |
| catalog rows | `Inlary.AllocMem`, `EmptyQ`, `Find`, `Max`, `N`, `RemoveAll`, `RemoveLast`, `rowid_Get` → `proved`; `Cmp`, `Eq`, `Fill`, `Getary`, `Init`, `RowidFind`, `Setary`, `Uninit` → `excluded`; `Print`, `ReadStrptrMaybe` → card `ssim-inlary` (`todo`); `curs` → card `cursors` (`todo`) |
| tier | 3 (20 corpus fields: 10 fixed, 10 counted) |
| depends on | none |
| reference template | `Lary` (`Amcc/Gen/Lary.lean`, `LaryRemove.lean`, `LaryAlloc.lean`): `AllocMem`/`AllocMaybe`/`Alloc`, `RemoveLast` calling `Unxref`, `RemoveAll`; the existing `Inlary` (`Amcc/Gen/InlaryProof.lean`): `elemP`, `ev_addr_elem`, `find_spec` |
| shared files touched | `Schema.lean` (the `Inlary` arm, the pool order), `Statements.lean` (an `inlary-rest` section, the `Inlary` arms), `scripts/randschema.py`, `docs/API.md`, `docs/DIVERGENCE.md` |
| budget | S1–S2 1.5 h, S3 0.5 h, S4 5 h, S5 1 h |
| status | `proved` (2026-11-07; report `docs/port/reports/inlary-rest.md`) |

## 1. Scope

**What AMCC's `Inlary` is today.** An `Inlary` of a ctype is lowered to
`E f[max]` inside its owner (`Dmmeta.fieldTy`) and treated as **fixed**
whatever its `min`: `N` returns `max`, `Find(i)` checks `i < max`. That is
`amc`'s fixed array (`min = max`). `amc`'s other form, `min < max`, is a
**pool with a count** (`tclass Pool`): `$name_n` live elements at the front
of room for `max`, `AllocMem` taking the next, `RemoveLast` dropping one.
Half the corpus fields (10 of 20) are of that form, and so is
`scripts/ssim/pool.ssim` (`min:0 max:4`), which AMCC currently reads as a
fixed array of 4.

This card keeps the fixed form as it is and adds the counted form.

- In, fixed (`min = max`): `Find`, `qFind`, `N` (already emitted and proved:
  `find_spec`, `qFind_spec`, `n_spec`), and `Max` (new; returns `max`).
- In, counted (`min = 0 < max`): `N` (the count), `Max`, `EmptyQ`, `Find`
  (checked against the count), `qFind`, `AllocMem`, and the pool functions
  `amc` generates for it (`tclass Pool`): `AllocMaybe`, `Alloc`; `RemoveLast`,
  `RemoveAll`, `rowid_Get`.
- Rejected after this card: `0 < min < max` — `amc`'s `Init` then
  preallocates `min` elements, which AMCC's zero state (empty) cannot be. No
  corpus field has it. Message: `<O>.<f>: Inlary with 0 < min < max is not
  generated this round`.
- Excluded, with reasons:
  - `Cmp`, `Eq`: `amc` emits them only when the owner ctype has a
    `dmmeta.ccmp`; they compare elements with the element's `==` / `_Cmp`,
    which AMCC does not generate for a ctype (no `ccmp` in AMCC; CSubset has
    no struct comparison). A `ccmp` card would bring both.
  - `Fill` (fixed only): `parelems[i] = rhs` is a struct assignment, which
    CSubset leaves out (`CSubset/Syntax.lean`, "Deliberate omissions"); a
    copy field by field would also duplicate the heads of the indexes an
    element owns.
  - `Getary`, `Setary`: an `algo::aryptr<E>` of elements; CSubset's span is
    of bytes. (An `Inlary` of `u8`/`char` would be a byte span, but AMCC
    lowers an `Inlary` of a scalar to a plain array with no functions: a card
    `inlary-scalar`.)
  - `Init`: AMCC's zero state is the empty array (`n = 0`); fixed `Init`
    assigns a `dflt`, which AMCC has no notion of for a ctype element; the
    counted `min > 0` case is rejected (above).
  - `Uninit`: AMCC runs no destructors (as `Lary`, `Tary`); `amc` skips it
    under the root anyway.
  - `RowidFind`: `amc` emits it only for `field.reflect`, returning C++'s
    `algo::ImrowPtr`.
- To other cards: `Print`, `ReadStrptrMaybe` (an `ssim` card: they print and
  read through the element's `cfmt`), `curs` (card `cursors`).

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/inlary.cpp`. `fixed` is `min == max`;
`$lenexpr` is `max` when fixed, else `parent.$name_n`.

| function | form | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|---|
| `N` | both | parent | — | — | `$lenexpr` (`i32`) | `tfunc_Inlary_N` |
| `Max` | both | parent (unused) | — | — | `max` (`i32`) | `tfunc_Inlary_Max` |
| `EmptyQ` | counted | parent | — | — | `n == 0` | `tfunc_Inlary_EmptyQ` |
| `Find` | both | parent, `t` (`u64`) | — | — | `&elems[t]` if `t < $lenexpr`, else `NULL` | `tfunc_Inlary_Find` |
| `qFind` | both | parent, `t` | `t` in range (else undefined) | — | `elems[t]` by reference | `tfunc_Inlary_qFind` |
| `AllocMem` | counted | parent | — | if `n < max`: `n += 1` | `&elems[old n]` (uninitialized), `NULL` when full | `tfunc_Inlary_AllocMem` |
| `AllocMaybe` | counted | parent | — | `AllocMem`, then the element constructed | the element or `NULL` | `tclass Pool` |
| `Alloc` | counted | parent | — | `AllocMaybe`; dies on `NULL` | the element | `tclass Pool` |
| `RemoveLast` | counted | parent | — | if `n > 0`: destroy element `n-1`, `n -= 1` | — | `tfunc_Inlary_RemoveLast` |
| `RemoveAll` | counted | parent | — | without a destructor `n = 0`; with one, elements destroyed last to first | — | `tfunc_Inlary_RemoveAll` |
| `rowid_Get` | counted | parent, `row` | `row` an element | — | `&row - elems` (`u64`) | `tfunc_Inlary_rowid_Get` |

Divergences (`docs/DIVERGENCE.md` §4.16):
1. **The counted form's storage is `E f[max]` and `u32 f_n`**, not a raw
   `u128 f_data[…]` with placement construction (no placement in C); the
   elements past `n` are ordinary zeroed elements.
2. **`rowid_Get` by a loop**: CSubset has no pointer subtraction, so it
   compares `&parent->f[_i]` with `row` for `_i < max` and returns the
   match, `0` for a pointer to no element (`amc`: undefined). `O(max)`.
3. **Types**: `N`, `Max`, `rowid_Get` return `u32` (AMCC's other counts
   are `u32`); `AllocMem` returns `E *`, `qFind` a pointer; `qFind` takes a
   `u32`, `Find` keeps `amc`'s `u64`. The fixed form's `N` and `Max` take no
   parent (the value is a constant), as `N` already does.
4. **"Destructor" means `Unxref`** (as `Lary`): `RemoveLast` calls
   `<E>_Unxref` on the last element when its ctype has xrefs; `RemoveAll`
   then runs `RemoveLast` `n` times, without xrefs it sets `n = 0`.
5. **`0 < min < max` is rejected** (§1).

## 3. The abstract model

- A fixed `Inlary` means its `max` elements, each an ordinary object at
  `elemP o f i` (unchanged from the existing proofs).
- A counted `Inlary` means **its count `n`**: the live elements are
  `elemP o f i` for `i < n`, each an ordinary object (it may own indexes,
  whose own `Rep`s say what it holds). The count is the model, not a list of
  the elements' leaves, so that an operation on an index inside a live
  element does not touch the array's `Rep`.
- `AllocMem`: `n < max` → `n + 1`, returns element `n`; else `NULL`.
  `AllocMaybe`/`Alloc`: also element `n`'s leaves are zero (`Tary.zrow`).
  `RemoveLast`: `n - 1` (`0` stays `0`). `RemoveAll`: `0`. `Find i`: element
  `i` if `i < n`. `N`: `n`. `EmptyQ`: `n = 0`. `rowid_Get (elemP o f k)`:
  `k`.
- `RepN m o n` (`Amcc/Gen/InlaryVarProof.lean`): the owner's `f_n` reads
  `n`, `n ≤ max`, `max < 2^31`. The array's elements being readable
  (`ArrOk m o`: `elemP o f i` readable for `i < max`) is a separate
  hypothesis of the functions that take an element's address, so that `RepN`
  reads one field only.

## 4. The CSubset shape

Owner fields: the field itself `E f[max]` (unchanged), and for the counted
form `<f>_n : u32`. Locals `_i : u32`, `_r : E *`.

```c
uint32_t Max(void)      { return max; }                 /* both forms */
/* counted form */
uint32_t N(parent)      { return parent->f_n; }
bool     EmptyQ(parent) { return parent->f_n == 0; }
E *Find(parent, uint64_t i) { if ((uint64_t)parent->f_n <= i) return NULL; _i = (uint32_t)i; return &parent->f[_i]; }
E *qFind(parent, uint32_t i) { _i = i; return &parent->f[_i]; }        /* the existing qFindDef */
E *AllocMem(parent) { _i = parent->f_n; if (max <= _i) return NULL; parent->f_n = _i + 1; return &parent->f[_i]; }
E *AllocMaybe(parent) { _r = AllocMem(parent); if (_r != NULL) { zero *_r }; return _r; }
E *Alloc(parent)      { _r = AllocMaybe(parent); if (_r == NULL) trap 5; return _r; }   /* Tpool.allocDef */
void RemoveLast(parent) { if (0 < parent->f_n) { [_r = qFind(parent, n-1); E_Unxref(_r);] parent->f_n = parent->f_n - 1; } }
void RemoveAll(parent)  { parent->f_n = 0; }                                  /* no xrefs */
void RemoveAll(parent)  { _k = parent->f_n; for (_i < _k) RemoveLast(parent); } /* xrefs */
uint32_t rowid_Get(parent, E *row) { _r = 0; for (_i < max) { if (&parent->f[_i] == row) _r = _i; } return _r; }
```

No new CSubset features, no allocation. Trap: `Alloc`'s, code 5
(`trapNoMem`), when the array is full. A counted `Inlary` is emitted with the
pools, after the xrefs (its `RemoveLast` calls `Unxref`), as `Lary` is.

## 5. Theorems

### 5.1 Call specifications (`Amcc/Gen/InlaryVarProof.lean`; namespace `Amcc.Gen.Inlary`)

Fixed:
- `max_spec`: `Max()` returns `max`, memory unchanged. (`n_spec`,
  `find_spec`, `qFind_spec` exist.)

Counted (`RepN c bound m o n`, `ArrOk c bound m o`):
- `nV_spec`: `RepN` → `N` returns `n`, memory unchanged.
- `maxV_spec`: as `max_spec` (the same function).
- `emptyQ_spec`: `RepN` → `EmptyQ` returns `n = 0`.
- `findV_spec`: `RepN`, `ArrOk` → `Find(i)` returns `elemP o f i` if
  `i < n`, else `NULL`; memory unchanged.
- `qFind_spec` (existing): element `i` for `i < max`.
- `allocMem_spec`: `RepN`, `ArrOk` → `n = max` and `NULL`, memory
  unchanged; or `n < max`, `elemP o f n`, `RepN m' o (n+1)`, `m'` is `m`
  with `f_n` written (`PWrites (· = fldPath o nF)`), `ArrOk m'`.
- `allocMaybe_spec`: as `allocMem_spec`, with element `n`'s leaves zero
  (`Tary.leaves … = Tary.zrow`) and the writes `f_n` and those leaves.
- `alloc_spec`: as `allocMaybe_spec`, a trap (`trapNoMem`) in place of
  `NULL`.
- `removeLast_spec` (no xrefs): `RepN m' o (n - 1)`, writes `f_n` only.
- `removeLast_after` (xrefs): from whatever `<E>_Unxref` on element `n-1`
  leaves (`m1` with `RepN m1 o n`), `RepN m' o (n - 1)`;
  `removeLast_empty`: `n = 0` → nothing called, memory unchanged.
- `removeAll_spec` (no xrefs): `RepN m' o 0`, writes `f_n` only.
- `removeAll_after` (xrefs): given that `Unxref` on the last element of any
  non-empty `RepN` returns with `RepN` of the same count, `RepN m' o 0`.
- `rowidGet_spec`: `ArrOk`, `k < max` → `rowid_Get(elemP o f k)` returns
  `k`, memory unchanged.
- `repN_reads`: `RepN` reads only `fldPath o nF` (a frame rule for clients).

### 5.2 Index / xref: n/a. A counted `Inlary` is a pool; its elements' indexes are the element's xrefs, called from `RemoveLast`. Indexes inside elements keep the existing `frame_elems`, `insert_keeps`, `remove_keeps`.
### 5.3 View: n/a this card (the view knows `Tpool` pools; a counted `Inlary` in `VSch` would be a card `inlary-view`, as `lary-view`).
### 5.4 Laws: n/a (the model is a count).
### 5.5 Requirement properties: §5.1 is `amc`'s behavior (§2) on the count; addresses are stable (an element never moves: `elemP o f i` is the same path in every state).
### 5.6 Strengthenings: none; the existing fixed-form theorems are unchanged.

## 6. Tests

- Schema `scripts/ssim/inlary.ssim`: a root with a counted `Inlary` of
  `Order` (whose ctype has xrefs: a unique `Thash` by id and a `Llist`), a
  counted `Inlary` of `Tick` (no xrefs), a fixed `Inlary` of 2 `Half`s (for
  `Max` on the fixed form), and a `Tpool` of `Book` rows each owning a
  counted `Inlary` of `Level` (row-owned).
- Differential: `scripts/fuzz.sh scripts/ssim/inlary.ssim 4000 1 2 3`, and
  with `FAULT=7`.
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5`; the checked-in
  schemas with a fixed `Inlary` (`round1`, `wide`) gain `Max` and are
  regenerated.
- Smoke: `scripts/smoke.sh` (templates, unaffected).

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5.1 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates passed (`lake build`, `statements.sh`, `schema-proofs.sh --random 1 2 3 4 5`, `smoke.sh`, `fuzz.sh` with and without `FAULT=7`)
- [x] `docs/API.md` `Inlary` additions; `docs/DIVERGENCE.md` §4.16
- [x] report `docs/port/reports/inlary-rest.md`

## 8. Files to read

`~/openacr/cpp/amc/inlary.cpp`; `Amcc/Gen/Seq.lean` (`Inlary`),
`Amcc/Gen/InlaryProof.lean`; `Amcc/Gen/Lary.lean`, `LaryRemove.lean`,
`LaryAlloc.lean` (`allocMaybe_spec`, `alloc_spec`, `frame_r`);
`Amcc/Gen/TaryGrow.lean` (`zeroAt_eq`, `ex_writesL`);
`Amcc/Logic/Ex.lean` (`ex_forN_inv`); `Amcc/Gen/Statements.lean`
(`larySection`, `inlarySection`).

## 9. Open questions

- Should the fixed form's `N`/`Max` take the parent, as `amc`'s do? Default:
  no (unchanged `N`; `Max` follows it).
- A counted `Inlary` in the view (`VSch`): card `inlary-view`.
