# Card: tier3-last — the last tier-3 rows: element spans, `Bheap.Cascdel`, and the rest decided

## 0. Header

| | |
|---|---|
| id | `tier3-last` (branch `port/tier3-last`, from `main` `dc12862`) |
| reftypes | `Tary`, `Bheap`, `Val`, `Bitfld` |
| catalog rows | `Tary.Getary`, `Addary`, `Insary`, `Setary2` (card `elem-span`), `Bheap.Cascdel` → `proved`; `Tary.Eq`, `Tary.Cmp` (card `ccmp`), `Bheap.Compact`, `Val.Init`, `Bitfld.Init` (card `dflt`) → `excluded` |
| tier | 3 (`Val` 2794 corpus fields, `Bitfld` 75, `Tary` 69, `Bheap` 23) |
| depends on | `tary-rest` (`AllocN`, `AllocNAt`, `copy_row`), `cascdel` (the `_after` form), `bheap-rest` (`first_top`) |
| reference templates | `Tary.setary_spec` (`TaryCopy.lean`: a copy from another block); `Tary.allocNAt_spec`'s clearing loop (`TaryShift.lean`); `Cascdel.llist_after` (`CascdelProof.lean`) |
| shared files touched | `Dmmeta.lean` (`fits .cascdel`), `Ssim/Schema.lean` (the `dflt` check), `Gen/Schema.lean` (`cascdelDef`), `Gen/Seq.lean` (`Tary`: span functions, `emit`), `Gen/Cascdel.lean` (`bheapDef`), `Gen/Statements.lean`, `Gen/Fuzz.lean`, `Core.lean`, `scripts/Statements.lean`, `scripts/schema-proofs.sh`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.25) |
| budget | 6 h in all |
| status | `proved` / `excluded` (2026-11-07; report `docs/port/reports/tier3-last.md`) |

## 1. Scope

### In

- **`elem-span`** — `Tary.Getary`, `Addary(rhs, n)`, `Insary(rhs, n, at)`,
  `Setary2(rhs, n)` (row-owned only, as `amc`). No new CSubset feature: the
  span is passed as two values, a pointer to an element array (`E (*)[…]`,
  already the type of `<f>_elems`) and a `u32` count.
- **`Bheap.Cascdel`** — emitted under `dmmeta.cascdel` (the record now fits
  a `Bheap`), with the checks card `cascdel` makes (a root `Tpool` of the
  element; an xref that `Unxref` reaches).

### Excluded, with reasons

- **`Tary.Eq`, `Tary.Cmp`** (`ccmp`). `amc` emits them only when the owner
  ctype has a `dmmeta.ccmp`, and compares elements with the element's
  `operator==` and `<E>_Cmp`. Bringing them needs, all at once:
  1. `dmmeta.ccmp`, a ctype-level record (not keyed by a field; the reader
     handles only `cfmt` that way);
  2. the element's comparison — `Ctype.Eq`/`Ctype.Cmp`, rows of tier 5 —
     generated first;
  3. a signed result: `Cmp` returns `int` (-1/0/1), CSubset has `u8`, `u32`,
     `u64`, `bool` only;
  4. typed rows in the proofs: `RepB` says a row's leaves are readable, not
     that each holds a scalar of its leaf's type, and `==` / `<` on a leaf of
     the wrong type is an evaluation error. Stating `Eq` needs that invariant
     (or a hypothesis every client must carry).
  The corpus has five such fields (`algo.Tuple.attrs`, `algo.U16Ary.ary`,
  `U32Ary.ary`, `U64Ary.ary`, `algo.cstring.ch`); four are a `Tary` of a
  scalar, which AMCC does not generate at all (`unknown struct u32`).
  Decision: no minimal version in this card. A tier-5 card that does
  `Ctype.Eq`/`Ctype.Cmp` (lexicographic over scalar fields, with the typed
  invariant) can then add `Tary`/`Inlary` `Eq`/`Cmp` on top as a loop over
  elements.
- **`Bheap.Compact`**. `amc` emits it only with `dmmeta.fcompact`, and no
  corpus field has one (`fcompact.ssim` is empty); it halves `max` with the
  pool's `ReallocMem`, which AMCC's allocator does not have. A schema with an
  `fcompact` record is rejected (unknown tuple head).
- **`Val.Init`, `Bitfld.Init`** (`dflt`). AMCC clears every new row to zero
  (`Tpool.ZOk`, `zrow`, `emptyRep`), and every allocation theorem states
  that. A non-zero default would change every pool's `Alloc` and its
  specification. Zero, the default `amc` uses when `dflt` is empty, is
  honoured. In the corpus, 2341 of 2794 `Val` fields have no `dflt`; of the
  rest, the scalar ones AMCC has are mostly `bool` (`false` 105, `true` 65),
  then `0` (31) and a few small numbers. **New check**: a field with a
  `dflt` other than `""`, `0`, `false` is rejected by the schema reader
  (`field <o>.<f>: dflt:<v> (a default other than zero) is not generated;
  new rows are cleared to zero`). Before this card the default was read
  past and silently ignored.

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/tary.cpp`, `bheap.cpp`, `val.cpp`, `bitfld.cpp`.

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Tary.Getary` | parent | — | — | `aryptr(elems, n)` | `tfunc_Tary_Getary` |
| `Tary.Addary` | `aryptr rhs` | element has no xrefs | overlap with `[elems, elems+max)` → `FatalErrorExit`; `Reserve(rhs.n)`; copy `rhs` to the end; `n += rhs.n` | `aryptr` of the new rows | `tfunc_Tary_Addary` |
| `Tary.Insary` | `aryptr rhs`, `at` | as `Addary` | overlap → exit; `at` check (compares with the `elems` pointer: a bug); `Reserve`; move `at…` up; copy `rhs` into the gap | — | `tfunc_Tary_Insary` |
| `Tary.Setary2` | `const aryptr &rhs` | owner not the root | `RemoveAll`, `Addary(rhs)` | — | `tfunc_Tary_Setary2` |
| `Bheap.Cascdel` | parent | `dmmeta.cascdel` | for slot `n-1 … 0`: mark the row out, `n = slot`, `Delete(row)` | — | `tfunc_Bheap_Cascdel` |

Divergences: `docs/DIVERGENCE.md` §4.25.

## 3. The abstract model

The `Tary` core's: `RepB c structs m o B mx es`, a list of rows (a row is
its leaves). A source is `Src m br esr` (block `br` holds `esr` at its first
positions, every leaf readable) or `SrcV m o rv esr` (`NULL` with no rows,
or such a block apart from the owner). `Addary`: `es ++ esr`; `Insary`:
`es.take at ++ esr ++ es.drop at`; `Setary2`: `esr`. The heap's model for
`Cascdel`: `BheapC.Bh.Rep m o rs`, a set; the cascade's invariant `I` is the
client's (card `cascdel`).

## 4. The CSubset shape

```c
E (*Getary(O *parent))[N] { return parent->f_elems; }
E *Addary(O *parent, E (*rhs)[N], u32 n_elems) {
  if (0u < n_elems) { if (rhs == parent->f_elems) me_trap(8); }
  _at = parent->f_n; _r = AllocN(parent, n_elems); _a = parent->f_elems;
  for (_t = 0; _t < n_elems; ++_t) { _d = _at + _t; copy (*_a)[_d] <- (*rhs)[_t]; }
  return _r; }
void Insary(O *parent, E (*rhs)[N], u32 n_elems, u32 at) {
  /* the alias check */ _at = at; AllocNAt(parent, n_elems, at); _a = parent->f_elems;
  /* the same copy loop */ }
void Setary2(O *parent, E (*rhs)[N], u32 n_elems) { RemoveAll(parent); Addary(parent, rhs, n_elems); }
void Cascdel(O *parent) { _k = parent->f_n; for (_i = 0; _i < _k; ++_i) { _r = First(parent); Delete(_r); } }
```

## 5. Theorems

### 5.1 Call specifications

`Amcc/Gen/TarySpan.lean` (namespace `Amcc.Gen.Tary`): `getary_spec`,
`addary_spec`, `addary_alias`, `insary_spec`, `insary_alias`,
`setary2_spec`, `setary2_alias`; the steps `fill_loop`, `fill_step`,
`Src.keep`, `Src.blk`, `Src.opW`, `RepB.srcV`, `x_alias`, `tp_alias`.
`Amcc/Gen/CascdelBheap.lean`: `Cascdel.bheap_after`.

### 5.2 Index / xref: n/a (`Bheap.Cascdel` uses the heap's existing `Unxref`).
### 5.3 View: n/a (called directly, as the rest of `Tary`).
### 5.4 Laws: n/a (`List` lemmas).
### 5.5 Requirement properties: the specifications state `amc`'s results (the rows appended, inserted, replaced; every row of the heap deleted).
### 5.6 Strengthenings: none.

## 6. Tests

- Schema `scripts/ssim/tier3_last.ssim`: a root `Bheap` of `Job` with an
  xref and a `cascdel`; two root `Tary`s of `Tick` (each a source for the
  other); a pool of `Series` rows each owning a `Tary` of `Point`
  (row-owned: `Setary2`); a zero `dflt`.
- `scripts/schema-proofs.sh scripts/ssim/tier3_last.ssim`; `scripts/fuzz.sh
  scripts/ssim/tier3_last.ssim 2000 1`. The fuzzer hands `Getary`'s result
  out as a handle of kind `[]E` and draws it for an `E (*)[N]` argument; a
  span call whose count exceeds the source's `n` is not drawn (the C would
  read uninitialised slots), nor one that traps on the alias or the position.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] every theorem in §5.1, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] gates (`lake build`, `schema-proofs.sh` on the test schema, `fuzz.sh … 2000 1`)
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.25
- [x] report `docs/port/reports/tier3-last.md`

## 8. Files to read

`~/openacr/cpp/amc/tary.cpp`, `bheap.cpp`, `val.cpp`, `bitfld.cpp`;
`Amcc/Gen/Seq.lean` (`Tary`), `TaryCopy.lean`, `TaryShift.lean`,
`TaryAllocN.lean`, `TaryRest.lean` (`copy_row`); `CascdelProof.lean`,
`BheapReheap.lean` (`first_top`).

## 9. Open questions

- A span into the middle of an array (`aryptr(elems + i, k)`) needs pointer
  arithmetic or an offset argument; deferred until a client needs it.
- `ccmp`: see §1; the decision is the tier-5 card's.
