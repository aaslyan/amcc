# Card: lary — the level array (`Lary`): stable rows in levels that double

## 0. Header

| | |
|---|---|
| id | `lary` (branch `port/lary`) |
| reftype | `Lary` (no attribute records) |
| catalog rows | `Lary.AllocMem`, `EmptyQ`, `Find`, `Last`, `N`, `RemoveAll`, `RemoveLast`, `qFind` → `proved`; `Lary.Init`, `Uninit`, `RowidFind`, `qLast` → `excluded`; `Lary.curs` → card `cursors` |
| tier | 2 (388 corpus fields: `amc`'s workhorse pool) |
| depends on | none |
| reference template | `Tary` (`Amcc/Gen/Seq.lean`, `TaryC.lean`, `TaryGrow.lean`): the rows as leaf lists, the zeroing; `Tpool` for `Alloc`/`AllocMaybe` and the `Unxref` call |
| shared files touched | `Dmmeta.lean` (layout order: a `Lary` orders like a `Tary`), `Schema.lean` (`generated`, `emitField`, emitted after the xrefs like a pool), `Statements.lean` (a `Lary` section), `docs/API.md` |
| budget | S1–S2 1.5 h, S3 0.5 h, S4 5 h, S5 1 h |
| status | `proved` (2026-11-07; report `docs/port/reports/lary.md`) |

## 1. Scope

- In: `N`, `EmptyQ`, `qFind`, `Find`, `Last`, `AllocMem`, `RemoveLast`,
  `RemoveAll`; and the pool functions `amc` generates for every `Lary`
  (`tclass Pool`): `AllocMaybe`, `Alloc`.
- Excluded, with reasons:
  - `Init`: AMCC's zero state is the empty array (all level pointers `NULL`,
    `n = 0`; `docs/API.md` "Zero is empty"). `amc`'s `Init` also
    preallocates the first four levels in one block; AMCC allocates each
    level when it is first needed (§2, divergence 1).
  - `Uninit`: AMCC runs no destructors (a row's `Delete` does not uninit its
    fields, as for `Tary`); `amc` skips it under the root anyway ("skip
    destruction in global scope").
  - `RowidFind`: emitted by `amc` only for reflected fields
    (`field.reflect`), returning C++'s `algo::ImrowPtr`; no meaning in C.
  - `qLast`: `amc`'s generator body is commented out (`tfunc_Lary_qLast`).
  - `curs`: cursors for every reftype are card `cursors`.
- Accepted after this card: a `Lary` field on the root or on a row (any
  ctype owning a `Lary` of a ctype). The rejection `reftype Lary is not
  generated this round` goes.

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/lary.cpp` (`nlevels = 32`, `prealloc = 4`). Row
`t` lives on level `k = bsr(t+1)` at index `t + 1 - 2^k`; level `k` holds
`2^k` rows, so a level, once allocated, never moves.

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `AllocMem` | parent | — | level `bsr(n+1)` allocated if `NULL` (`2^k` rows from the base pool); on success `n += 1` | the new row's memory (uninitialized), `NULL` if the level could not be allocated | `tfunc_Lary_AllocMem` |
| `AllocMaybe` | parent | — | `AllocMem`, then the row is constructed (fields to their defaults) | the row or `NULL` | `tclass Pool` (`amc_gen.cpp` `ns_AllocMaybe`) |
| `Alloc` | parent | — | `AllocMaybe`; dies on `NULL` | the row | `tclass Pool` |
| `EmptyQ` | parent | — | none | `n == 0` | `tfunc_Lary_EmptyQ` |
| `Find` | parent, `t` | — | none | row `t` if `t < n`, else `NULL` | `tfunc_Lary_Find` |
| `Last` | parent | — | none | `Find(n-1)`: `NULL` when empty (`n-1` wraps) | `tfunc_Lary_Last` |
| `N` | parent | — | none | `n` | `tfunc_Lary_N` |
| `qFind` | parent, `t` | `t < n` (else undefined) | none | row `t` by reference | `tfunc_Lary_qFind` |
| `RemoveLast` | parent | — | if `n > 0`: destroy row `n-1` (its destructor takes it out of its indexes), `n -= 1`; levels stay | — | `tfunc_Lary_RemoveLast` |
| `RemoveAll` | parent | — | without a destructor `n = 0`; with one, rows destroyed last to first | — | `tfunc_Lary_RemoveAll` |

Divergences (each a line in `docs/DIVERGENCE.md` §4.15):
1. **No preallocation, one block per level.** `amc`'s `Init` carves levels
   0–3 out of one block by pointer arithmetic, which CSubset does not have;
   AMCC allocates level `k` (`2^k` rows) as its own block on the `AllocMem`
   that first needs it. Addresses are stable either way.
2. **The level is found by a loop**, not `bsr` (CSubset has no shifts or
   bit scans): `_s` doubles while `_s ≤ _j`, subtracting as it goes, at most
   31 rounds. Same level and index.
3. **At most `2^31 - 1` rows** (levels 0–30): `AllocMem` returns `NULL` at
   that count. `amc`'s `n` is an `i32`; past it the count would overflow.
4. **`AllocMem` returns `E *`**, not `void *`, and `qFind` a pointer, not a
   reference; out of range `qFind` is an error of the semantics (`amc`:
   undefined). Indexes are `u32` (`amc`: the row id type).
5. **"Destructor" means `Unxref`.** `RemoveLast` calls `<E>_Unxref` on the
   last row when its ctype has xrefs (as `Tpool`'s `Delete` does);
   `RemoveAll` then runs `RemoveLast` `n` times, and without xrefs sets
   `n = 0` (as `amc` does without a destructor).

## 3. The abstract model

- The structure means the **list of its rows, in order**, a row being its
  leaves (`Tary.Row`, `Tary.leaves`), as for `Tary`.
- `AllocMem`: a granted call appends a row whose leaves are unknown (what
  the slot held: zero on a new level, the old row's after a `RemoveLast`);
  `AllocMaybe` / `Alloc` append `Tary.zrow`. `RemoveLast`: `es.dropLast`.
  `RemoveAll`: `[]`. `Find i`: row `i` if `i < |es|`. `N`: `|es|`.
- `RepL c structs m o Ls es` (`Amcc/Gen/LaryC.lean`): `Ls` the blocks of the
  allocated levels, level `k` being `Ls[k]`; the owner's `n` is `|es|`,
  `|es| ≤ 2^31 - 1`; `lary[k]` reads `Ls[k]` for `k < |Ls|` and `NULL` for
  `|Ls| ≤ k < 32`; `|Ls| ≤ 31`; each `Ls[k]` holds `2^k` elements whose
  leaves can be read, is not the owner's block, and the blocks are distinct;
  every row's level is allocated (`lev (|es| - 1) < |Ls|`); row `i` is
  element `off i` of block `Ls[lev i]`, `lev i = log2 (i+1)`,
  `off i = i + 1 - 2^(lev i)`. `Rep m o es := ∃ Ls, RepL m o Ls es`.

## 4. The CSubset shape

Owner fields: `<f>_lary : E (*[32])[heapBound]` (an inline array of level
pointers), `<f>_n : u32`. Locals `_j _s _k _it : u32`, `_a : E (*)[…]`.

```c
uint32_t N(parent)      { return parent->f_n; }
bool     EmptyQ(parent) { return parent->f_n == 0; }
E *qFind(parent, uint32_t i) {
  _j = i; _s = 1; _k = 0;
  for (_it = 0; _it < 32 && _s <= _j; ++_it) { _j = _j - _s; _s = _s + _s; _k = _k + 1; }
  _a = parent->f_lary[_k]; return &(*_a)[_j];
}
E *Find(parent, uint32_t i) { if (parent->f_n <= i) return NULL; _r = qFind(parent, i); return _r; }
E *Last(parent) { _r = Find(parent, parent->f_n - 1); return _r; }
E *AllocMem(parent) {
  _i = parent->f_n; if (2147483647 <= _i) return NULL;
  (the level loop on _i);
  _a = parent->f_lary[_k];
  if (_a == NULL) { _a = alloc(E[_s]); if (_a == NULL) return NULL; parent->f_lary[_k] = _a; }
  parent->f_n = _i + 1; return &(*_a)[_j];
}
E *AllocMaybe(parent) { _r = AllocMem(parent); if (_r != NULL) { zero *_r }; return _r; }
E *Alloc(parent)      { _r = AllocMaybe(parent); if (_r == NULL) trap 5; return _r; }   /* Tpool.allocDef */
void RemoveLast(parent) { if (0 < parent->f_n) { [_r = qFind(parent, n-1); E_Unxref(_r);] parent->f_n = parent->f_n - 1; } }
void RemoveAll(parent)  { parent->f_n = 0; }            /* no xrefs */
void RemoveAll(parent)  { _k = parent->f_n; for (_i < _k) RemoveLast(parent); }   /* xrefs */
```

No new CSubset features. Allocation: one `Stmt.alloc` of an array of `2^k`
elements; a refusal makes `AllocMem` return `NULL` with nothing written but
the refusal. Trap: `Alloc`'s, code 5 (`trapNoMem`).

## 5. Theorems

### 5.1 Call specifications (`Amcc/Gen/LaryC.lean`, `LaryRemove.lean`, `LaryAlloc.lean`; namespace `Amcc.Gen.Lary`)

- `n_spec`: `RepL` → `N` returns `|es|`, memory unchanged.
- `emptyQ_spec`: `RepL` → `EmptyQ` returns `|es| = 0`.
- `qFind_spec`: `RepL`, `i < |es|` → `qFind(i)` returns `atL Ls i`, and
  `RepL.atL_row`: the leaves there are `es[i]`.
- `find_spec`: `RepL` → `Find(i)` returns `atL Ls i` if `i < |es|`, else `NULL`.
- `last_spec`: `RepL` → `Last` returns `NULL` if `es = []`, else `atL Ls (|es|-1)`.
- `allocMem_spec`: `RepL`, `m.Fresh` → either `NULL` with the memory
  changed only by a refusal (and then the level was missing or `|es|` is at
  the bound), or the new row's pointer `atL Ls' |es|`, `RepL m' o Ls' (es ++ [r])`
  for the row `r` the slot holds, `Ls'` = `Ls` or `Ls ++ [m.next]`, writes
  only to the owner's `n` and `lary` (`opW`), `m'.Fresh`.
- `allocMaybe_spec`: as `allocMem_spec`, with the new row `zrow`.
- `alloc_spec`: as `allocMaybe_spec`, a trap in place of `NULL`.
- `removeLast_spec` (no xrefs): `RepL` → `RepL m' o Ls es.dropLast`, writes `n` only.
- `removeLast_after` (xrefs): from whatever `<E>_Unxref` on the last row
  leaves (`m1` with `RepL m1 o Ls es1`, `|es1| = |es|`), `RepL m' o Ls es1.dropLast`.
- `removeAll_spec` (no xrefs): `RepL m' o Ls []`, writes `n` only.
- `removeAll_after` (xrefs): given that `Unxref` on the last row of any
  non-empty `RepL` returns with a `RepL` of as many rows, `RepL m' o Ls []`.
- `rep_reads`: `RepL` depends only on the owner's two fields and the level
  blocks (a frame rule for clients).

### 5.2 Index / xref: n/a. A `Lary` is a pool, not an index; its rows' indexes are the element's xrefs, called from `RemoveLast`.
### 5.3 View: deferred to a card `lary-view` (the view knows `Tpool` pools and `Tary` arrays; a `Lary` pool in `VSch` is that card's work).
### 5.4 Laws: n/a (the model is a list; `dropLast`, `++ [r]`).
### 5.5 Requirement properties: the specifications above are `amc`'s behavior (§2) stated on the list; addresses are stable: `allocMem_spec` keeps `Ls` as a prefix of `Ls'`, so every earlier `atL Ls i` is still row `i`.
### 5.6 Strengthenings: none.

## 6. Tests

- Schema `scripts/ssim/lary.ssim`: a root with a `Lary` of `Order` (whose
  ctype has xrefs: a unique `Thash` by id and a `Llist`), a `Lary` of
  `Tick` (no xrefs), and a `Tpool` of `Book` rows each owning a `Lary` of
  `Level` (row-owned).
- Differential: `scripts/fuzz.sh scripts/ssim/lary.ssim 4000 1 2 3`, and
  with `FAULT=7` (`AllocMem` allocates levels).
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5` (checked-in
  schemas unchanged: none uses `Lary`).
- Smoke: `scripts/gen/lary_gen.*` are the old `Templates/Lary.lean` demo's
  goldens and stay as they are.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5.1 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates passed (`lake build`, `statements.sh`, `schema-proofs.sh --random 1 2 3 4 5`, `smoke.sh`, `fuzz.sh` with and without `FAULT=7`)
- [x] `docs/API.md` `Lary` section; `docs/DIVERGENCE.md` §4.15
- [x] report `docs/port/reports/lary.md`

## 8. Files to read

`~/openacr/cpp/amc/lary.cpp`; `Amcc/Gen/Seq.lean` (`Tary`, `Tpool`);
`Amcc/Gen/TaryC.lean` (`Row`, `leaves`, `Arr`, `find_spec`),
`TaryGrow.lean` (`readMem_newArr`, `zeroAt_eq`, `ex_writesL`, `alloc_spec`);
`Amcc/Gen/TpoolProof.lean` (`alloc_ok`, `delete_after`);
`Amcc/Logic/Ex.lean` (`ex_forW_inv`, `ex_forN_inv`);
`Amcc/Gen/Statements.lean` (`tarySection`).

## 9. Open questions

- Preallocate the first levels as `amc`'s `Init` does? Default: no; zero is
  empty, and level 0–3 allocations are four small blocks.
- `RemoveLast` frees nothing (levels stay, as in `amc`). A later `Compact`
  is not in `amc` either.
