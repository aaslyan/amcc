# Card: t6a — `Alias`, `Delptr`, `Ctype.Init` (`dflt`), `Bitset.bitcurs`

## 0. Header

| | |
|---|---|
| id | `t6a` (branch `port/t6a`, from `main` `72053ef`) |
| reftype | `Alias` (`dmmeta.falias`), `Delptr`, `Ctype.Init` (`dmmeta.field dflt:`), `Bitset` (`bitcurs`, `ExpandBits`, `AllocBit`) |
| catalog rows | `Alias.Get`, `Set`, `ReadStrptrMaybe`; `Delptr.Access`, `Delete`; `Ctype.Init` (and `Val.Init`); `Bitset.bitcurs`, `ExpandBits`, `AllocBit` |
| tier | 5 (`Val.Init`: 3) |
| depends on | `tier5-triage` (`Bitset`), `tier3-small` (`Bitfld`, the value-field shape), `cursors` (`CursA`), `ssim-read` (the field readers), `Tpool` (`encR`, row allocation) |
| reference template | `Bitfld` (`Alias`); `Tpool.allocMaybe_*` and `Thash`'s `freeM` (`Delptr`); `Ccmp.wrAll` (`Init`); `Bitset.sup_loop` and `CursA` (`bitcurs`) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Gen/Schema.lean`, `Gen/Statements.lean`, `Gen/Fuzz.lean`, `Core.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.31), `docs/port/catalog.tsv` |
| budget | 6 h |
| status | `proved` (8 rows); `ExpandBits`, `AllocBit` follow-up card `bitset-tary` |

## 1. Scope

- In: `Alias` `Get`, `Set`, `ReadStrptrMaybe`; `Delptr` `Access`,
  `Delete`; `Ctype.Init` as an explicit function the client calls after
  `Alloc`, and with it non-zero `dflt:` accepted for scalar `Val`s;
  `Bitset.bitcurs` for the one-word bit set.
- Follow-up (`bitset-tary`): `Bitset.ExpandBits`, `AllocBit`. `amc` emits
  them only for a `Tary` or counted `Inlary` of words; AMCC generates no
  `Tary` of an integer (its `Tary` template is over rows: `amcc --ssim` on a
  `Tary` of `u64` fails the checker, `unknown struct u64`) and no functions
  for an `Inlary` of scalars. That card makes the scalar `Tary` first, then
  the array forms of all `Bitset` functions, `ExpandBits` through
  `Tary.Alloc`.
- Not changed: `Delptr.Init`, `Uninit` (excluded by `tier5-triage`),
  `Bitfld.Init` (a `Bitfld`'s `dflt:` is still rejected).

## 2. `amc`'s behavior

| function | `amc` (`cpp/amc/*.cpp`) | here |
|---|---|---|
| `Alias.Get` | `return parent.src;` | the same |
| `Alias.Set` | `parent.src = rhs;` | the same |
| `Alias.ReadStrptrMaybe` | the source's reader on `in_str` | calls `<O>_<src>_ReadStrptrMaybe(row, s)`, when it exists |
| `Delptr.Access` | allocate from the base pool on first use, `new(ret) T(dflt)`, die on failure; `T&` | `amcc_alloc`, zero, trap 5; `T *` |
| `Delptr.Delete` | destroy, `FreeMem`, `NULL` | `amcc_free`, `NULL` |
| `Ctype.Init` | each field's `Init` (`Val`: `= dflt`), from the constructor | `<C>_Init(parent)`: the non-zero defaults, called by the client |
| `Bitset.bitcurs` | words pointer, count, bit; `Next` by `u64_BitScanForward`; `ValidQ` `bit < n*W`; `Access` `int&` | owner and bit; a loop over the `W` bits; `Access` the bit |
| `Bitset.ExpandBits`, `AllocBit` | `Alloc` words until `n_bits` fit (growable arrays only) | not generated (§1) |

## 3. The abstract model (L3)

- `Alias`: the source field's value itself.
- `Delptr`: the pointer, `Tpool.encR (Option Nat)`; the block's value.
- `Init`: `wrAll m o fs`, the defaults written in order; `litV t n`.
- `bitcurs`: `scanN s k W i` (the loop after `i` iterations), `nextB s k W`.

## 4. The CSubset shape (L2)

`Gen/Alias.lean` (`getDef`, `setDef`, `readDef`), `Gen/Delptr.lean`
(`accessDef`: read, `if NULL { alloc; if NULL trap; store }`, return;
`deleteDef`: read, `if not NULL { free; NULL }`), `Gen/Init.lean`
(`initDef`: one assignment per default), `Gen/Bitcurs.lean` (the struct,
`resetDef`, `validQDef`, `accessDef`, `nextDef`; the search `scan`). The
alias readers and the `Init`s are emitted last (after the ssim readers).

## 5. Theorems

### 5.1 Call specifications
`Alias.get_spec`, `set_spec`, `get_set`, `set_writes`,
`readStrptrMaybe_spec`; `Delptr.access_some`, `access_new`,
`access_refused`, `delete_none`, `delete_some`; `Init.init_spec`, `reads`,
`writes`; `Bitcurs.reset_spec`, `next_spec`, `validQ_spec`, `access_spec`.
### 5.2 Index / xref: n/a.
### 5.3 View: n/a (value fields; called directly).
### 5.4 Laws
`Init.init_reads`, `init_writes`; `Bitcurs.nextB_le`, `nextB_set`,
`nextB_least` (with `scanN_cases`).
### 5.5 Requirement properties
`Get` after `Set` (`get_set`); after `Init` each default reads back; the
cursor's next bit is the least set bit above the current.
### 5.6 Strengthenings: none; no existing statement changed.

## 6. Tests

- `scripts/ssim/t6a.ssim`: an alias under the root and two in a `cfmt`
  ctype (`u32`, `bool`; readers), a `Delptr` of a `u32` under the root and
  of a record in a row, defaults `u8`/`bool`/`u64` (and a zero one), a
  64-bit bit set under the root and an 8-bit one with a default in a row.
- `scripts/schema-proofs.sh scripts/ssim/t6a.ssim`;
  `scripts/fuzz.sh scripts/ssim/t6a.ssim 2000 1` (the fuzzer's cursor walk
  prints a `bitcurs`'s bit indexes).

## 7. Acceptance checklist

- [x] eight rows `proved`, two follow-up with a reason
- [x] theorems under their names; no `sorry`/axioms
- [x] light gates (the full suite is the batch's)
- [x] `docs/API.md`, `docs/DIVERGENCE.md` §4.31
- [x] report `docs/port/reports/t6a.md`

## 8. Files to read

`Amcc/Gen/Alias.lean`, `AliasProof.lean`, `Delptr.lean`, `DelptrProof.lean`,
`Init.lean`, `InitProof.lean`, `Bitcurs.lean`, `BitcursProof.lean`.

## 9. Open questions

- The scalar `Tary` (card `bitset-tary`): reuse the row `Tary`'s proofs
  with a scalar element, or a separate template.
- The ssim reader starting an absent attribute at its default instead of
  zero (`amc` reads into a constructed row).
- Freeing a `Delptr`'s value with its owner (needs the pools' `Delete` to
  run a field's cleanup).
