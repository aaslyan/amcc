# Card: t5c — a ctype's comparison and hash; sorting a `Ptrary`

## 0. Header

| | |
|---|---|
| id | `t5c` (branch `port/t5c`) |
| reftype | `Ctype` (`dmmeta.ccmp`, `dmmeta.chash`), `Sort` on a `Ptrary` (`dmmeta.fsort`) |
| catalog rows | `Ctype.Cmp`, `Eq`, `Lt`, `Hash`, `Min`, `Max`, `Update`, `UpdateMin`, `UpdateMax`; `Sort.Swap`, `Rotleft`, `Lt`, `SortedQ`, `IntInsertionSort`, `InsertionSort`, `HeapSort`, `QuickSort` (proved); `Sort.IntHeapSort`, `IntQuickSort` (excluded); `Cmp.Cmp`, `Lt`, `Nextchar` (left `todo`, card `fcmp`) |
| tier | 5 |
| depends on | `ptrary` |
| reference template | `Bitset` (a per-schema section of instantiated specs), `Ptrary` (`Rep`, the block) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Statements.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.30) |
| budget | 8 h in all |
| status | `proved` (S6) |

## 1. Scope

- In: per `ccmp` ctype `Cmp`, `Eq`; `Lt`, `Update` (`order:Y`); `Min`,
  `Max`, `UpdateMin`, `UpdateMax` (`minmax:Y`); `Hash` (`chash
  hashtype:CRC32`). Per `fsort` on a `Ptrary`: `Lt`, `Swap`, `Rotleft`,
  `SortedQ`, and by sort type `InsertionSort` + `IntInsertionSort`,
  `HeapSort`, `QuickSort` (all three for `QuickSort`), as `amc` gates them.
- Excluded: `IntHeapSort`, `IntQuickSort` — `HeapSort`/`QuickSort` run the
  proved insertion sort (same result, quadratic time).
- Not this card: `Cmp.*` (`dmmeta.fcmp`, string fields); `Tary.Eq`/`Cmp`
  (the element comparison now exists, but a `Tary` row is a list of leaves,
  not typed scalars; still a follow-up); sort on `Tary`/`Inlary`/`Varlen`.
- Rejected, with the message: `dmmeta.ccmp X: extrn:Y …`; `dmmeta.ccmp X:
  field f is not a u8, u32, u64 or bool Val (not generated this round)`;
  `dmmeta.chash X: only hashtype:CRC32 is generated`; `dmmeta.chash X:
  generated only with a dmmeta.ccmp`; `fsort …: not a record for a Tary
  field`; `fsort …: sort field C.x is not a scalar field`, `… is an i64`;
  `fsort …: a heap-like Ptrary is not sorted`; a sort type other than
  `InsertionSort`, `HeapSort`, `QuickSort`.

## 2. `amc`'s behavior

| function | arguments | effect | returns | source |
|---|---|---|---|---|
| `C_Cmp` | `lhs, rhs` | — | first differing field's `-1`/`1`, else `0` | `ctype.cpp` `tfunc_Ctype_Cmp` |
| `C_Eq` | `lhs, rhs` | — | every field equal | `tfunc_Ctype_Eq` |
| `C_Lt` | `lhs, rhs` | — | `Cmp < 0` (one field: `<`) | `tfunc_Ctype_Lt` |
| `C_Update` | `&lhs, rhs` | `lhs = rhs` when not `Eq` | whether changed | `tfunc_Ctype_Update` |
| `C_Min`/`Max` | `lhs, rhs` | — | `lhs < rhs ? lhs : rhs` / `rhs < lhs ? lhs : rhs` | `tfunc_Ctype_Min`, `Max` |
| `C_UpdateMin`/`Max` | `&lhs, rhs` | `lhs = rhs` when `rhs < lhs` / `lhs < rhs` | whether | `tfunc_Ctype_UpdateMin`, `UpdateMax` |
| `C_Hash` | `prev, rhs` | — | CRC32C chained over the fields | `tfunc_Ctype_Hash` |
| `f_Lt` | two elements | — | key `<` | `sort.cpp` `tfunc_Sort_Lt` |
| `f_Swap`, `f_Rotleft` | element references | exchange / left rotate | — | `tfunc_Sort_Swap`, `Rotleft` |
| `f_SortedQ` | parent | — | no element below the one before | `tfunc_Sort_SortedQ` |
| `f_InsertionSort`, `IntInsertionSort` | parent / `elems, n` | insertion sort | — | `tfunc_Sort_InsertionSort`, `IntInsertionSort` |
| `f_HeapSort`, `f_QuickSort` | parent | heap / introspective quick sort | — | `tfunc_Sort_HeapSort`, `QuickSort` |

Divergences: `docs/DIVERGENCE.md` §4.30 (`u8` three-way result, pointers
for rows and for `Min`/`Max`, the hash mix, index-taking helpers, one sort
body).

## 3. The model

- A `ccmp` row is the list of its field values `xs` (`At m q fs xs`).
  `cmpL`, `ltL` (lexicographic), `hashL` (`mixN` folded), `wrAll` (the copy).
- A sorted `Ptrary` is `PtraryC.Pa.Rep m o A`; the keys are a function
  `κ : Path → Nat` (`Keys`). The sort is `sortL κ A = isortN κ A |A|`,
  `isortN` running `sift` (adjacent exchanges while below) at `0 … n-1`.

## 4. The CSubset shape

- `Gen/Ccmp.lean`: `Cmp`, `Eq`, `Lt`, `Min`, `Max` are one `return` of a
  pure expression (`cmpE`, `eqE`, `ltE`, a conditional); the writers set
  `_r`, then copy field by field under `when (_r)`; `Hash` updates `_h`
  once per field.
- `Gen/Sort.lean`: the sort is `forN _i < _n` around `forW _k < _i && _go`
  exchanging `(*_a)[_j1]`, `(*_a)[_j]`; `SortedQ` a `forN` with a flag;
  `Swap`/`Rotleft` index the block. No allocation, no trap.

## 5. Theorems

- 5.1 `Ccmp.cmp_spec`, `eq_spec`, `lt_spec`, `min_spec`, `max_spec`,
  `update_spec`, `updateMin_spec`, `updateMax_spec`, `hash_spec`;
  `Sort.lt_spec`, `swap_spec`, `rotleft_spec`, `sortedQ_spec`,
  `intInsertionSort_spec`, `sort_spec` (statements in `docs/API.md`).
- 5.2, 5.3 n/a (no index, no view rules; called directly).
- 5.4 `cmpL_one`, `cmpL_zero`, `cmpL_two`, `cmpL_le`, `ltL_irrefl`,
  `ltL_trans`, `ltL_total`, `ltL_asymm`; `at_wrAll`, `at_wrAll_sep`,
  `wrAll_frame`; `sortL_perm`, `sortL_sorted`.
- 5.6 none.

## 6. Tests

- `scripts/ssim/t5c.ssim`: `Key` (u32, u8, u64, bool; `order:Y minmax:Y`,
  `chash`), `Flag` (one bool, `Cmp`/`Eq` only); `Db.c_bya` (root-owned,
  `unique:Y`, InsertionSort by `a`), `Book.c_byc` (row-owned, `unique:N`,
  QuickSort by `c`), `Book.c_byb` (row-owned, `unique:Y`, HeapSort by `b`).
- `scripts/fuzz.sh scripts/ssim/t5c.ssim 2000 1`;
  `scripts/schema-proofs.sh scripts/ssim/t5c.ssim`. `randschema.py` does
  not draw these yet.
