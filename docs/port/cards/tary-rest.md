# Card: tary-rest — the rest of `Tary` (readers, removal, bulk and positional allocation, copy)

## 0. Header

| | |
|---|---|
| id | `tary-rest` (branch `port/tary-rest`) |
| reftype | `Tary` (record `dmmeta.tary aliased:N`, as before) |
| catalog rows | `Tary.EmptyQ`, `Max`, `Last`, `qLast`, `RemoveLast`, `Remove`, `AllocN`, `AllocNVal`, `AllocNAt`, `AllocAt`, `Setary` → `proved`; `Init`, `Uninit`, `RowidFind`, `AssignAryptr`, `CtorAryptr`, `rowid_Get` → `excluded`; `Getary`, `Addary`, `Insary`, `Setary2` → card `elem-span`; `Eq`, `Cmp` → card `ccmp`; `Print`, `ReadStrptrMaybe` → card `tary-ssim`; `curs` → card `cursors` |
| tier | 3 (69 corpus fields) |
| depends on | none (the proved `Tary` core: `RepB`, `find_spec`, `qFind_spec`, `reserve_spec`, `alloc_room`, `ex_copies`, `ex_writesL`, `RepB.row_frame`) |
| reference template | `Tary` itself (`Amcc/Gen/Seq.lean`, `TaryC.lean`, `TaryGrow.lean`, `TaryWrite.lean`); `Lary`'s `RemoveAll` loop over a callee (`LaryRemove.lean`) |
| shared files touched | `Gen/Seq.lean` (the `Tary` namespace: new defs, `emit`), `Gen/Fuzz.lean` (a bad position is not drawn), `Statements.lean` (`taryRestOps`, `taryRestSpecs`, the `Tary` ops row, `tarySection`'s loop, `opFun`, a spec module's imports), `scripts/Statements.lean`, `scripts/randschema.py` (a row-owned `Tary`), `Core.lean` (imports), `docs/API.md`, `docs/DIVERGENCE.md` (new §4.16) |
| budget | S1–S2 1 h, S3 0.5 h, S4 5 h, S5 1 h |
| status | `proved` (2026-11-07; report `docs/port/reports/tary-rest.md`) |

## 1. Scope

- In (every `Tary` field, root- or row-owned): `EmptyQ`, `Max`, `Last`,
  `qLast`, `RemoveLast`, `Remove(i)`, `AllocN(k)`, `AllocNVal(k, val)`,
  `AllocNAt(k, at)`, `AllocAt(at)`; for a row-owned field also
  `Setary(rhs)` (copy another owner's array; `amc` emits it only when the
  owner is not the root).
- Excluded, with reasons:
  - `Init`: zero is the empty array (`elems = NULL`, `n = max = 0`;
    `Empty.Tary.rep_zero`), as for `Ptrary`, `Lary`, `Bheap`.
  - `Uninit`: AMCC runs no destructors (a row's `Delete` does not uninit its
    fields; as `Lary`'s `Uninit`), and under the root `amc` skips it.
  - `RowidFind`: only for reflected fields, returning C++'s
    `algo::ImrowPtr` (as `Lary`'s).
  - `AssignAryptr`, `CtorAryptr`: a C++ `operator=` and an `explicit`
    constructor of the owner (only when it has one field); no meaning in C.
  - `rowid_Get(elem)`: pointer subtraction (`&elem - elems`); CSubset has
    no pointer arithmetic, and a scan would make an O(1) function O(n).
- To other cards:
  - `elem-span`: `Getary`, `Addary(aryptr)`, `Insary(aryptr, at)`,
    `Setary2(aryptr)` take or return `algo::aryptr<E>` of a struct; CSubset's
    span (`amcc_span`) is of bytes only. As `Ptrary.Getary`.
  - `ccmp`: `Eq`, `Cmp` are emitted only with a `dmmeta.ccmp` on the owner
    and compare elements with the element's `==` / `<E>_Cmp`, which AMCC
    does not generate (catalog `Ctype.Eq`, `Ctype.Cmp`).
  - `tary-ssim`: `Print`, `ReadStrptrMaybe` print / parse elements through
    the element's own ssim functions (`Inlary_Print`; one element per call,
    or a `sep`-split list); the ssim printer and reader of card `ssim-read`
    handle scalar and string fields only.
  - `cursors`: `curs`.
- Accepted after this card: unchanged (`Tary` with `aliased:N`; `aliased:Y`
  still rejected: `tary <o>.<f>: aliased:Y (copying from an aryptr) is not
  generated this round` — it names the `elem-span` functions).

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/tary.cpp`. `n`, `max`, `elems` the owner's fields.

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `EmptyQ` | — | — | — | `n == 0` | `tfunc_Tary_EmptyQ` |
| `Max` | — | — | — | `max` (`i32`) | `tfunc_Tary_Max` |
| `Last` | — | — | — | `Find(n-1)`: `NULL` when empty | `tfunc_Tary_Last` |
| `qLast` | — | `n > 0` | — | `qFind(n-1)` (a reference) | `tfunc_Tary_qLast` |
| `RemoveLast` | — | — | `n > 0`: destroy the last, `n -= 1` | — | `tfunc_Tary_RemoveLast` |
| `Remove` | `i` (`u32`) | — | `i < n`: destroy element `i`, `memmove` the rest down one, `n -= 1`; else nothing | — | `tfunc_Tary_Remove` |
| `AllocN` | `n_elems` | — | `Reserve(n_elems)`; the new elements default-constructed; `n += n_elems` | `aryptr(elems + old_n, n_elems)` | `tfunc_Tary_AllocN` |
| `AllocNVal` | `n_elems`, `const E &val` | — | as `AllocN`, each new element copy-constructed from `val` | as `AllocN` | `tfunc_Tary_AllocNVal` |
| `AllocNAt` | `n_elems`, `at` | `at ≤ n` (else `FatalErrorExit`) | `Reserve(n_elems)`; `memmove` elements `at…n-1` up by `n_elems`; the gap default-constructed; `n += n_elems` | `aryptr(elems + at, n_elems)` | `tfunc_Tary_AllocNAt` |
| `AllocAt` | `at` | `at ≤ n` (else `FatalErrorExit`) | `Reserve(1)`; shift up one from `at`; element `at` default-constructed | `elems[at]` (a reference) | `tfunc_Tary_AllocAt` |
| `Setary` | `Parent &rhs` | owner not the root | `RemoveAll`; `Reserve(rhs.n)`; copy `rhs`'s elements in order | — | `tfunc_Tary_Setary` |

Unspecified by `amc`: `qLast` on an empty array (reads `elems[-1]`);
`AllocNVal` with `val` inside the array (the reallocation may free it);
`Setary(x, x)`: `RemoveAll` runs first, so `rhs.n` is then 0 and the array
ends empty.

Divergences (`docs/DIVERGENCE.md` §4.16):
1. **Pointers, not `aryptr`.** `AllocN`, `AllocNVal`, `AllocNAt` return
   `E *`, the first inserted element (`Find(old_n)`, resp. `Find(at)`), `NULL`
   when `n_elems = 0` and nothing follows it; the length is the argument.
   `qLast`, `AllocAt` return a pointer, not a reference; `val` is an `E *`.
   `Max` returns a `u32`.
2. **Built on the proved calls.** `AllocN` is `Reserve(k)` then `k` calls of
   `Alloc` (each has room, so none grows or traps), `AllocNVal` copies `*val`
   into each, `AllocNAt` is `AllocN` then the shift and the clearing,
   `AllocAt` is `AllocNAt(1, at)`, `Setary` is `RemoveAll`, `Reserve`,
   `Alloc` and a copy per element. Same end state as `amc`'s; growth (at most
   one, by allocate, copy, free, §4.6) happens in `Reserve`.
3. **The index check comes first.** `AllocNAt` / `AllocAt` trap (code 6,
   `trapBadIndex`) on `at > n` before reserving; `amc` reserves, then exits.
4. **Shifts are loops of element copies** (leaf by leaf, `copyAt`), backward
   for `AllocNAt`, forward for `Remove`; CSubset has no `memmove`.
5. **No destructors**: `Remove`, `RemoveLast` move / drop the elements (a
   `Tary` element has no xrefs, `amc` refuses them).

## 3. The abstract model

- The structure means the **list of its rows** `es` (a row is its leaves,
  `Tary.Row`), as for the `Tary` core; `RepB c structs m o B mx es`.
- `EmptyQ`: `es = []`. `Max`: `mx`. `Last`: `atV B (|es| - 1)` or `NULL`.
  `qLast`: `atV B (|es| - 1)`, `es ≠ []`. `RemoveLast`: `es.dropLast`.
  `Remove i`: `es.eraseIdx i` (unchanged when `i ≥ |es|`).
  `AllocN k`: `es ++ replicate k zrow`. `AllocNVal k val`:
  `es ++ replicate k (leaves m val)`. `AllocNAt k at`:
  `es.take at ++ replicate k zrow ++ es.drop at`. `AllocAt at`: the same with
  `k = 1`. `Setary rhs`: the rows of `rhs` (`[]` when `rhs` is the owner).
- `Rep` is the core's; no new representation.

## 4. The CSubset shape

New locals only (`_r : E *`, `u32` counters, `_a`, `_rb : E (*)[…]`); no new
CSubset features. Trap 6 (`trapBadIndex`) for `at > n`; trap 5 from
`Reserve` when growth is refused.

```c
bool EmptyQ(parent)  { return parent->f_n == 0u; }
u32  Max(parent)     { return parent->f_max; }
E *Last(parent)      { _r = Find(parent, parent->f_n - 1u); return _r; }   /* n-1 wraps when empty */
E *qLast(parent)     { _r = qFind(parent, parent->f_n - 1u); return _r; }
void RemoveLast(parent) { if (0u < parent->f_n) { parent->f_n = parent->f_n - 1u; } }
void Remove(parent, u32 i) {
  _n = parent->f_n;
  if (i < _n) { _a = parent->f_elems; _k = (_n - i) - 1u;
    for (_t = 0; _t < _k; ++_t) { _d = i + _t; _s = _d + 1u; copy (*_a)[_d] <- (*_a)[_s]; }
    parent->f_n = _n - 1u; } }
E *AllocN(parent, u32 k) {
  Reserve(parent, k); _old = parent->f_n;
  for (_i = 0; _i < k; ++_i) { _r = Alloc(parent); }
  _r = Find(parent, _old); return _r; }
E *AllocNVal(parent, u32 k, E *val) {    /* as AllocN, then copy *val into each */
  Reserve(parent, k); _old = parent->f_n;
  for (_i = 0; _i < k; ++_i) { _r = Alloc(parent); copy *_r <- *val; }
  _r = Find(parent, _old); return _r; }
E *AllocNAt(parent, u32 k, u32 at) {
  _n = parent->f_n; if (_n < at) trap(6);
  _r = AllocN(parent, k);
  if (0u < k) { _a = parent->f_elems; _cnt = _n - at;
    for (_t = 0; _t < _cnt; ++_t) { _s = (_n - _t) - 1u; _d = _s + k; copy (*_a)[_d] <- (*_a)[_s]; }
    for (_t = 0; _t < k; ++_t) { _d = at + _t; zero (*_a)[_d]; } }
  _r = Find(parent, at); return _r; }
E *AllocAt(parent, u32 at) { _r = AllocNAt(parent, 1u, at); return _r; }
void Setary(O *parent, O *rhs) {         /* row-owned fields only */
  RemoveAll(parent); _k = rhs->f_n; Reserve(parent, _k); _rb = rhs->f_elems;
  for (_i = 0; _i < _k; ++_i) { _r = Alloc(parent); copy *_r <- (*_rb)[_i]; } }
```

## 5. Theorems

### 5.1 Call specifications (`Amcc/Gen/TaryRest.lean`, `TaryAllocN.lean`, `TaryShift.lean`, `TaryCopy.lean`; namespace `Amcc.Gen.Tary`)

Common hypotheses: the lookups, `OwnerAt c o`, `RepB c structs m o B mx es`;
the allocating ones `ZOk`, `m.Fresh`, room below `2^29`. Writes are within
`opW c m o` (the owner's three fields and its old block; a new block is
fresh). The trap alternatives are those of `reserve_spec` (refused growth,
`mx < |es| + k`) and, for `AllocNAt`/`AllocAt`, `|es| < at`.

- `emptyQ_spec`: returns `.bool (decide (|es| = 0))`; memory unchanged.
- `max_spec`: returns `mx`; memory unchanged.
- `last_spec`: returns `NULL` when `|es| = 0`, else `atV B (|es|-1)`; unchanged.
- `qLast_spec`: `es ≠ []` → returns `atV B (|es|-1)`; unchanged.
- `removeLast_spec`: `RepB m' o B mx es.dropLast`, writes `n` only (via `RepB.wrN`).
- `remove_spec`: `RepB m' o B mx (es.eraseIdx i)` (unchanged when
  `i ≥ |es|`), writes in `opW c m o`.
- `allocN_spec`: trap or `RepB m' o B' mx' (es ++ replicate k zrow)`, returns
  `if k = 0 then NULL else atV B' |es|`, `mx ≤ mx'`, `m'.Fresh`, `B' = B` or fresh.
- `allocNVal_spec`: as `allocN_spec` with `replicate k (leaves m q)`, given
  `val = q`, `q` and its leaves readable, `q.root` neither the owner's root
  nor the block.
- `allocNAt_spec`: `|es| < at` → trap; else as `allocN_spec`'s trap, or
  `RepB m' o B' mx' (es.take at ++ replicate k zrow ++ es.drop at)`, returns
  `if k = 0 ∧ at = |es| then NULL else atV B' at`.
- `allocAt_spec`: trap (`|es| < at`, or refused growth with `mx ≤ |es|`) or
  `es.take at ++ [zrow] ++ es.drop at`, returning `atV B' at`.
- `setary_spec`: row-owned (`c.glob = none`); `RepB m r Br mxr esr`,
  `SepT o B r Br` (roots apart, `r` and its block not in the owner's block,
  the owner not in `r`'s): trap or `RepB m' o B' mx' esr` and
  `RepB m' r Br mxr esr`. `setary_self`: `Setary(o, o)` → `RepB m' o B mx []`,
  writes `n` only.
- Steps, proved once: `RepB.wrN`, `RepB.leafW`, `copy_row`, `zero_row`; the
  lists `shD` (`Remove`), `shU`, `clr` (`AllocNAt`) with their closed forms.

### 5.2 Index / xref: n/a (a `Tary`'s element has no xrefs; `amc` refuses them).
### 5.3 View: n/a this card (the view's `Tary` arrays are the core's; the new functions are called directly).
### 5.4 Laws: n/a (the model is a list; `List`'s lemmas).
### 5.5 Strengthenings: none planned.

## 6. Tests

- Schema `scripts/ssim/tary_rest.ssim`: a root `Hist` with a `Tary` of
  `Tick` (a struct-valued field inside: leaves unrolled) and a `Tpool` of
  `Series` rows each owning a `Tary` of `Point` (row-owned: `Setary`).
- Differential: `scripts/fuzz.sh scripts/ssim/tary_rest.ssim 4000 1 2 3`,
  and `FAULT=7` (`Reserve` allocates).
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5`; the checked-in
  schemas with a `Tary` (`round1`, `wide`, `library`) regenerated.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5.1, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates (`lake build`, `statements.sh`, `schema-proofs.sh --random 1 2 3 4 5`, `smoke.sh`, `fuzz.sh` with and without `FAULT=7`)
- [x] `docs/API.md` `Tary` rows; `docs/DIVERGENCE.md` §4.16
- [x] report `docs/port/reports/tary-rest.md`

## 8. Files to read

`~/openacr/cpp/amc/tary.cpp`; `Amcc/Gen/Seq.lean` (`Tary`);
`Amcc/Gen/TaryC.lean` (`RepB`, `find_spec`), `TaryGrow.lean` (`ex_copies`,
`ex_writesL`, `reserve_spec`, `alloc_room`, `opW`), `TaryWrite.lean`
(`RepB.row_frame`); `Amcc/Gen/LaryRemove.lean` (a loop of calls);
`Amcc/Logic/Ex.lean` (`ex_forN_inv`, `tp_*`); `Amcc/Gen/Statements.lean`
(`tarySpecs`, `tarySection`).

## 9. Open questions

- `AllocN`'s result when `k = 0`: `NULL` (default) or a pointer past the
  end? `NULL`: CSubset cannot form a pointer one past the last element.
- Should `Setary` be emitted for root-owned fields? No, as `amc`.
