# Card: tier4 — `Atree` as the proved `Rbtree`, its missing API, `Charset.Match`; `Lpool`, `Count` decided

## 0. Header

| | |
|---|---|
| id | `tier4` (branch `port/tier4`) |
| reftypes | `Atree` (`dmmeta.sortfld`, `dmmeta.cascdel`), `Rbtree`, `Charset` (`dmmeta.charset`), `Lpool`, `Count` |
| catalog rows | all 39 tier-4 rows: `Atree` (29), `Lpool` (6), `Count` (3), `Charset.Match` (1) |
| tier | 4 |
| depends on | `cursors` (the list cursor), `cascdel` (the `Cascdel` machinery) |
| reference templates | `Rbtree` (`Amcc/Gen/RbtreeProof.lean`), `Llist.rep_removeFirst`/`rep_removeAll`, `Curs.lReset_spec`/`lNext_spec`, `Cascdel.llist_after`, `Bitfld` (an attribute table read and checked) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Curs.lean`, `Statements.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.26); `Main.lean` (the normalisation at the entry points) |
| budget | 6 h in all |
| status | `proved` (2026-11-07; report `docs/port/reports/tier4.md`) |

## 1. Scope

### `Atree`: generated as AMCC's `Rbtree` (option (b))

`Amcc/Gen/Atree.lean` emitted `amc`'s AVL tree function by function, and none
of it was proved: `round1` listed 23 functions and `wide` 44 as "not covered"
(the tree's and the `XrefMaybe`/`Unxref` of an element with an `Atree`
index). Only `Gen/Schema.lean` (the dispatch) and `Gen/Statements.lean` (the
emitter term) used it. Proving the AVL code would be a second ordered-tree
proof next to the red-black one, for 3 corpus fields. Instead every pass
reads an `Atree` field as an `Rbtree` (`Gen.atreeAsRbtree`, applied by
`genSchema` and by `Main`'s entry points, so the statements and the fuzzer
see the same schema), and the AVL emitter is deleted.

`Rbtree` gains the `Atree` functions it lacked, for every `Rbtree`:
`ElemLt`, `RemoveFirst`, `LastLt`, `RemoveAll`, `curs`, and `Cascdel` (with
`dmmeta.cascdel`).

Rows:

- `proved` through `Rbtree`: `Insert`, `Remove`, `First`, `Last`, `Next`,
  `Prev`, `FirstGe`, `InTreeQ`, `EmptyQ` (existing theorems), `ElemLt`,
  `RemoveFirst`, `LastLt`, `RemoveAll`, `curs`, `Cascdel` (new).
- `excluded`, "internal to `amc`'s balancing; AMCC balances as a red-black
  tree": `Balance`, `Rebalance`, `Turn`, `TallerChild`, `UpdateDepth`,
  `Propagate`, `Connect`, `Disconnect`, `FirstImpl`, `LastImpl`,
  `InsertImpl`, `RemoveAllImpl`.
- `excluded`: `Init` (zero is the empty tree, `Empty.rbtreeZ`, as
  `Bheap.Init`); `Reinsert` (see §2).

### `Charset.Match`

`dmmeta.charset field expr charrange calc` read and checked; a `Charset`
field generates `bool <Owner>_<f>_Match(u32 ch)` as `amc`'s `calc:Y` form
(range tests), whatever `calc` says. Proved: the answer is whether `ch` is
in the set `expr` denotes (`Charset_ReadStrptrMaybe`'s reading with
`charrange:Y`, each character with `charrange:N`).

### `Lpool`: excluded (all 6)

`AllocMem`, `FreeMem`, `ReallocMem`, `ReserveBuffers` hand out and take back
untyped blocks (`void *`) of `2^k` bytes, split a block in halves by
pointer arithmetic, and copy bytes (`memcpy`). CSubset's memory is
structured: a block is a typed value and a pointer an access path; there is
no `void *`, no pointer arithmetic, no byte view of a block. `Init` sets the
free lists to `NULL` (zero); `N` counts what `AllocMem` handed out. AMCC's
pools are `Tpool` (a row per allocation, proved).

### `Count`: excluded (all 3)

No field of the corpus uses `Count` (0 fields). It is an xref reftype in
`amc` (`XrefMaybe` calls its `Insert`), so generating it means an `IxSpec`
for it and its place in every xref proof, for no corpus field. Recorded
for a later card if a schema needs it.

## 2. `amc`'s behavior (`cpp/amc/avl.cpp`, `charset.cpp`)

| function | arguments | effect | returns |
|---|---|---|---|
| `ElemLt` | parent, `a`, `b` | — | `a.key < b.key` |
| `RemoveFirst` | parent | `if (!EmptyQ) Remove(*First())` | `void` (AMCC: the row, as `Llist`'s) |
| `LastLt` | parent, `val` | walk down, then `Prev` while `!(key < val)` | the last row with `key < val`, or `NULL` |
| `RemoveAll` | parent | `RemoveAllImpl(root, false)`: every row's links cleared, `root = NULL`, `n = 0` | — |
| `Cascdel` | parent | `RemoveAllImpl(root, true)`: every row deleted | — |
| `Reinsert` | parent, `row` | `Remove(row); Insert(row)` | — |
| `curs` | — | `Reset: row = First()`, `ValidQ: row != NULL`, `Next: row = Next(row)`, `Access: *row` | |
| `Charset.Match` (`<f>Q`) | `u32 ch` | — | `calc:Y`: `ret |= ch == c` or `ret |= (ch - lo) < n` per run; else `ch_GetBit(table, ch)` |

Divergences (`docs/DIVERGENCE.md` §4.26):

- an `Atree` is an `Rbtree`: its element fields are the `Rbtree`'s
  (`_left`, `_right`, `_up`, `_is_red`, `_next`, `_prev`, `_in`; `amc`:
  `_left`, `_right`, `_up`, `_depth`), and the owner has `_head`, `_tail`;
- `RemoveFirst` returns the row; `RemoveAll` and `Cascdel` take the first
  row out `n` times (`amc` walks the tree recursively); `ElemLt` takes no
  parent (as `Bheap`'s);
- `Reinsert` is not generated: its use is after the row's key has changed,
  when the tree is out of order at the row; AMCC's `Rep` includes the order,
  so `Remove`'s specification does not apply there. The client calls
  `Remove`, changes the key, and calls `Insert`, each proved.
- `Charset.Match` is named `<Owner>_<f>_Match` (`amc`: `<f>Q`) and is
  always the range form; no table is kept and there is no `Init`.

## 3. The abstract model

The `Rbtree`'s: the ordered list `zs` (`Rep t m o zs`), keys
`keyOf (node t m)`.

- `RemoveFirst`: `zs.head?`, the list becomes `zs.tail`.
- `LastLt k`: `(zs.filter (key · < k)).getLast?`.
- `RemoveAll`: the list becomes `[]`, every row of `zs` reads as not in.
- `curs`: `Curs.LCur` (the rest of the walk is a suffix of `zs`).
- `Cascdel`: as `Cascdel.llist_after`, over the client's invariant.
- `Charset`: a set of characters, `Charset.denote expr charrange : List Nat`.

## 4. The CSubset shape

```c
bool O_f_ElemLt(E *a, E *b)        { return a->key < b->key; }
E   *O_f_RemoveFirst(O *parent)    { _r = parent->f_head; if (_r != NULL) O_f_Remove(parent, _r); return _r; }
E   *O_f_LastLt(O *parent, K key)  { _r = O_f_LowerBound(parent, key); if (_r == NULL) return parent->f_tail; return _r->f_prev; }
void O_f_RemoveAll(O *parent)      { _k = parent->f_n; for (_i < _k) O_f_RemoveFirst(parent); }
void O_f_Cascdel(O *parent)        { _k = parent->f_n; for (_i < _k) { _r = O_f_First(parent); del(_r); } }
/* curs: Curs.llistFuns "curs" (the Llist cursor) */
bool O_f_Match(u32 ch)              { return (lo1 <= ch && ch <= hi1) || (ch == c2) || ... || false; }
```

## 5. Theorems (namespace `Amcc.Gen.Rbtree`, `Amcc/Gen/RbtreeRest.lean`)

- `rep_elemLt`: listed `a`, `b` → `.bool (key a < key b)`, memory unchanged.
- `rep_removeFirst`: → returns `encPtr zs.head?`, `Rep m' o zs.tail`, the
  row's flag clear, `PWrites (sideFp o zs)`.
- `rep_lastLt`: → returns `encPtr ((zs.filter (key · < k)).getLast?)`, memory
  unchanged.
- `rep_removeAll`: → `Rep m' o []`, every row of `zs` reads as not in,
  `PWrites (sideFp o zs)`.
- `rReset_spec`, `rNext_spec` (`LCur`), with `Curs.lValidQ_spec`,
  `lAccess_spec` as they are.
- `Cascdel.rbtree_after`: as `llist_after`.
- `Charset.match_spec`: `Match(ch)` returns `.bool (decide (Has rs ch.toNat))`, `rs` the runs `charsetRuns` reads.

## 6. Tests

- `scripts/ssim/tier4.ssim`: an `Atree` under the root with an xref and
  `cascdel`, an `Atree` owned by a row, an `Rbtree`; `Charset` fields
  with ranges, single characters and escapes.
- `scripts/schema-proofs.sh` on `tier4`, `round1`, `wide`;
  `scripts/fuzz.sh scripts/ssim/tier4.ssim 2000 1`.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5 exists, no `sorry`/`admit`/new `axiom`
- [x] gates passed
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.26
- [x] report `docs/port/reports/tier4.md`
