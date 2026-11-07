# Card: tier3-small — the remaining tier-3 rows: `Bitfld`, `Ptr` as an index, and the rest decided

## 0. Header

| | |
|---|---|
| id | `tier3-small` (branch `port/tier3-small`) |
| reftypes | `Base`, `Bitfld`, `Ptr`, `Tpool`, `Upptr`, `Val` |
| catalog rows | `Bitfld.Get`, `Bitfld.Set`, `Ptr.InsertMaybe`, `Ptr.Remove`, `Ptr.Cascdel` → `proved`; `Ptr.Init`, `Upptr.Init`, `Tpool.Init`, `Tpool.AllocMem`, `Tpool.FreeMem`, `Tpool.ReserveMem`, `Val.N`, `Val.RowidFind`, `Base.Castbase`, `Base.Castdown`, `Base.CopyIn`, `Base.CopyOut` → `excluded`; `Val.Init`, `Bitfld.Init` → card `dflt` (`todo`) |
| tier | 3 (`Base` 398 corpus fields, `Upptr` 241, `Ptr` 214 of which 144 under an xref, `Bitfld` 75, `Tpool` 40) |
| depends on | `cascdel` (the `Cascdel` machinery), `ptrary-rest` (an xref over a reftype `isxref:N` marks) |
| reference templates | `Ptrary` under an xref (`Xref.ptraryIx`, `Amcc/Gen/XrefIx.lean`); `Ptr` (`Amcc/Gen/PtrProof.lean`); `Cascdel.ptrary_after` (`Amcc/Gen/CascdelProof.lean`) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Seq.lean` (the `Ptr` namespace), `Gen/XrefIx.lean`, `Gen/Cascdel.lean`, `Gen/CascdelProof.lean`, `Statements.lean`, `Gen/Fuzz.lean`, `scripts/randschema.py`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.24) |
| budget | 8 h in all |
| status | `proved` (2026-11-07; report `docs/port/reports/tier3-small.md`) |

## 1. Scope

### In

- **`Bitfld`** (`dmmeta.bitfld field offset width srcfield`): a named run of
  `width` bits at `offset` inside an integer `Val` field of the same ctype.
  No storage of its own. `Get(parent)` returns the bits, `Set(parent, rhs)`
  replaces them and leaves the other bits of the source field. New attribute
  table `bitfld`.
- **`Ptr` as an index** (a `Ptr` with a `dmmeta.xref`): `InsertMaybe(parent,
  row)`, `Remove(parent, row)`, the element's `XrefMaybe`/`Unxref` through
  them (`Xref.ptrIx`), and `Cascdel` with a `dmmeta.cascdel` record.
  `Get`/`Set` stay as they are.

### Excluded, with reasons

- `Ptr.Init`, `Upptr.Init`: `amc`'s `Init` sets the pointer to `NULL`, and a
  new row is zero (`amc` rejects a `dflt` on a `Ptr`, `amc.ptr_dflt`).
- `Tpool.Init`: `amc`'s sets `free = NULL` (zero) and `blocksize`, which AMCC
  does not keep (each row is its own block, `docs/DIVERGENCE.md` §4.7).
- `Tpool.AllocMem`, `Tpool.FreeMem`: the internals of `amc`'s pool functions
  (`tclass Pool`'s `AllocMaybe` is `AllocMem` and the constructor; `Delete`
  is `Unxref` and `FreeMem`). AMCC's `AllocMaybe` and `Delete` do both steps
  in one function and are proved. Exposing `AllocMem` hands out a row that
  is not cleared, and `FreeMem` puts a row that is still in its indexes on
  the free list; `amc`'s own clients call `Alloc`/`Delete`.
- `Tpool.ReserveMem(size)`: carves a block of `size` bytes from the base
  pool into rows. AMCC asks the allocator for each row (§4.7); `Reserve(n)`
  is the count form and is proved.
- `Val.N`, `Val.RowidFind`: emitted only for `field.reflect`, returning C++'s
  `algo::ImrowPtr` (as `Inlary.RowidFind`, excluded in `inlary-rest`).
- `Base.Castbase`, `Base.Castdown`: a `reinterpret_cast` between a ctype and
  its base (or, for `Castdown`, a message header and a message checked by its
  type and length fields). CSubset has no pointer casts, and AMCC has no
  `msgtype`/`typefld`/`lenfld`.
- `Base.CopyIn`, `Base.CopyOut`: `amc`'s `Base` clones the base's fields into
  the ctype (`CloneFields`, with their `bitfld`, `substr`, `fregx`, …
  records) and these copy the `Val` ones between the two. `Dmmeta` has the
  `Base` reftype and rejects two `Base` fields, but `Schema.generated .Base`
  is `false` and nothing clones fields. Adding `Base` is a schema transform
  of its own (field cloning, name collisions, the copied records), not a
  pair of functions. A card `base` can bring all four rows' context.

### To another card

- `Val.Init`, `Bitfld.Init`: `amc`'s `Init` writes `field.dflt` (a `Val`'s
  `dflt:` or a `Bitfld`'s, through `Set`). AMCC reads no `dflt`: every new or
  reused row is zero (`Tpool.AllocMaybe`'s clearing, §4.7a). Honouring
  `dflt` changes what every allocation writes (`Tpool.Zw`, `Tary`'s and
  `Lary`'s clearing, `Empty.*`) and so every allocation proof. That is card
  `dflt`, not this one. The rows stay `todo` under it.

## 2. `amc`'s behavior

### `Bitfld` (`cpp/amc/bitfld.cpp`)

`mask = 2^width - 1`; `$valtype` the source field's type; `$Fldtype` the
bitfield's.

| function | arguments | effect | returns | source |
|---|---|---|---|---|
| `Get` | parent | — | `$Fldtype((src >> offset) & mask)` | `tfunc_Bitfld_Get` |
| `Set` | parent, `rhs` | `t1 = mask << offset; t2 = ($valtype(rhs) & mask) << offset; src = (src & ~t1) \| t2` | — | `tfunc_Bitfld_Set` |
| `Init` | parent | `Set(dflt)` when `dflt` is not empty | — | `tfunc_Bitfld_Init` |

`amc` checks `width <= 64` (`amc.bitfield_width`).

### `Ptr` (`cpp/amc/ptr.cpp`)

| function | when | arguments | effect | returns |
|---|---|---|---|---|
| `InsertMaybe` | xref | parent, `row` | `ptr = f; ok = ptr == NULL \|\| ptr == &row; if (ok) f = &row` | `ok` |
| `Remove` | xref | parent, `row` | `if (f == &row) f = NULL` | — |
| `Cascdel` | cascdel | parent | `if (f) { Delete(*f); f = NULL; }` | — |
| `Init` | always | parent | `f = NULL` | — |

`amc`'s `XrefMaybe` calls a `Ptr`'s `InsertMaybe` (`ctype.cpp`, as a
`Thash`'s), and `Unxref` its `Remove`.

## 3. The abstract model

- `Bitfld`: on the source field's value `s` (a `Nat` below `2^bits`, `bits`
  the source type's width), `get s = (s / 2^off) % 2^w`, and `set s r` the
  value whose bits `[off, off + w)` are those of `r` and whose other bits are
  `s`'s (`Bitfld.setN`: `(s &&& keep) ||| (r % 2^w) * 2^off`, `keep` the
  complement of the run below `2^bits`). Laws: `get (set s r) = r % 2^w`;
  `set s (get s) = s`; a bitfield whose run is apart from this one's reads
  the same after `set`; `set s r < 2^bits`.
- `Ptr` as an index: the view is a list of at most one row, `[]` when the
  field is `NULL` and `[q]` when it points at `q`, whose flag `<xf>_in` is
  set. `ins [] q = [q]`, `del [q] q = []`.

## 4. The CSubset shape

```c
/* Bitfld, src of type V (u8, u32, u64), the field of type F (u8, u32, u64, bool) */
F    O_f_Get(O *parent)        { return (F)((parent->src / P) & M); }
void O_f_Set(O *parent, F rhs) { parent->src = (parent->src & K) | (((V)rhs & M) * P); }
/* P = 2^off, M = 2^w - 1, K = the complement of M * P: literals of type V */

/* Ptr under an xref; the row keeps <xf>_in */
bool O_f_InsertMaybe(O *parent, E *row) {
  _r = parent->f; _ok = _r == NULL || _r == row;
  if (_ok) { parent->f = row; row->xf_in = true; } return _ok; }
void O_f_Remove(O *parent, E *row) {
  _r = parent->f; if (_r == row) { parent->f = NULL; row->xf_in = false; } }
void O_f_Cascdel(O *parent) { _r = parent->f; if (_r != NULL) del(_r); }
```

No shifts: CSubset has none (`<<`/`>>` are undefined past the width in C);
the run is reached by `/ 2^off` and `* 2^off`, constants checked in range.

## 5. Theorems

### 5.1 `Bitfld` (`Amcc/Gen/BitfldProof.lean`, namespace `Amcc.Gen.Bitfld`)

- `getN_setN`, `setN_getN`, `getN_setN_apart`, `setN_lt`: the laws (§3).
- `get_spec`: the source field reads `s` (of its type) → `Get` returns
  `ofN F (getN s)`, memory unchanged.
- `set_spec`: → `Set(r)` returns with the source field `ofN V (setN s r)`,
  the one write `wrP m o src _` (`set_writes`: its footprint is that field).
- `get_set`: after `Set(r)`, `Get` returns `ofN F (r % 2^w)`.

### 5.2 `Ptr` (`Amcc/Gen/PtrIx.lean`, namespace `Amcc.Gen.Ptr`)

- `insertMaybe_ok`: the field is `NULL` or `row` (apart from the owner) →
  returns `true`, the field is `row`, the row's flag set;
  `insertMaybe_full`: the field holds another row → `false`, memory unchanged.
- `remove_hit`: the field is `row` → `NULL` and the flag clear;
  `remove_miss`: else memory unchanged.
- `Xref.ptrIx`: the `IxSpec`. `Ok o v q` is `v = []`: `XrefMaybe`'s
  specification takes the slot empty (§2 of `DIVERGENCE` §4.24).
- `Cascdel.ptr_after`: as `ptrary_after`, for the one row.

### 5.3 Index view, laws: n/a this card (`hasIxSpec` stays `false` for `Ptr`).

### 5.4 Strengthenings: none.

## 6. Tests

- `scripts/ssim/tier3_small.ssim`: a root with `Bitfld`s over a `u64`, a
  `u32` and a `u8` field (widths 1, 4, 8, 32, 63, offsets at both ends, a
  `bool` field), a row ctype with `Bitfld`s; a root `Ptr` and a row-owned
  `Ptr` under xrefs (with `via`), one with `cascdel`.
- `scripts/fuzz.sh scripts/ssim/tier3_small.ssim 4000 1 2 3`, also `FAULT=7`.
- `scripts/schema-proofs.sh --random 1 2 3 4 5`; `randschema.py` draws a
  `Bitfld` and a `Ptr` under an xref.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates passed
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.24
- [x] report `docs/port/reports/tier3-small.md`
