# Card: tier5-triage — every tier-5 row decided; `Bitset` over one word and `Pmask` ported

## 0. Header

| | |
|---|---|
| id | `tier5-triage` (branch `port/tier5-triage`) |
| reftypes | all of tier 5; ported: `Bitset` (`dmmeta.fbitset` on an integer `Val`), `Pmask` (`dmmeta.pmaskfld`) |
| catalog rows | the 188 tier-5 rows that were `todo`: 26 → `proved`, 97 → `excluded`, 65 → `todo` under 13 named follow-up cards (table in `docs/port/reports/tier5-triage.md`) |
| tier | 5 |
| depends on | `tier3-small` (`Bitfld`'s scalars `ofN`, `band_ofN`, …) |
| reference template | `Bitfld` (`Amcc/Gen/Bitfld.lean`, `BitfldProof.lean`) |
| shared files touched | `Dmmeta.lean`, `Ssim/Schema.lean`, `Ssim/Checks.lean`, `Gen/Schema.lean`, `Statements.lean`, `Core.lean`, `scripts/Statements.lean`, `docs/API.md`, `docs/DIVERGENCE.md` (§4.27), `docs/port/catalog.tsv` |
| budget | 8 h in all |
| status | `proved` (2026-11-07; report `docs/port/reports/tier5-triage.md`) |

## 1. Scope

### In

- **`Bitset`, one word**: a `Val` field of `u8`, `u32` or `u64` with a
  `dmmeta.fbitset` record (new attribute table `fbitset`). `amc`'s
  single-value form (`cpp/amc/bitset.cpp`, `singleval`): `N`, `Nbits`,
  `qGetBit`, `GetBit`, `qSetBit`, `SetBit`, `qClearBit`, `ClearBit`,
  `qSetBitVal`, `qOrBitVal`, `BitsEmptyQ`, `ClearBitsAll`, `OrBits`,
  `ClearBits` (both off the root only, as `amc`), `Sum1s`, `Sup`.
- **`Pmask`**: a `dmmeta.pmaskfld` record (new table `pmaskfld`) on such a
  word makes it a presence mask (and a bit set). Its members are `amc`'s
  default (`InPmaskQ`): every field of the ctype but a `Base` and the masks,
  in order, member `k` owning bit `k`. Each member gets `PresentQ`,
  `SetPresent`, `Present_GetBit`, `Present` being `amc`'s funcname (`Present`
  for a mask named `pmask`, else the mask's name in camel case).

### Excluded, with reasons

- `Bitset.qFind`: for one word, a C++ reference to the field itself.
- The 97 excluded tier-5 rows (report table): C++-only (operators,
  constructors, destructors, conversions), process control and I/O,
  allocator internals, threads, function pointers, floating point, the regex
  engine, user-written hooks, reflection, empty tfuncs.

### Attributes accepted, and rejected

- `fbitset` and `pmaskfld` on a `Val` only (`fits`); another reftype is
  `fbitset R.a: not a record for a Tary field` (the array forms: card
  `bitset-ary`).
- The word must be `u8`, `u32` or `u64`: `… a bit set's word must be an
  integer field (u8, u32, u64)`.
- A mask has a bit per member: `… out of bits: 9 members in a 8-bit mask`.
- `filter_print:Y`: `… filter_print:Y is not generated this round`.
- `dmmeta.pmaskfld_member` is not read (`unknown tuple head`).

## 2. `amc`'s behavior

For one word (`singleval`: `N` is `1`, `qFind` returns the field; `W` the
width, `$idxshift = log2 W`, `$shiftmask = W - 1`):

| function | arguments | effect | returns | `amc` source |
|---|---|---|---|---|
| `N` | parent | — | `1` | `tfunc_Bitset_N` |
| `NBits` (`Nbits` in C) | parent | — | `N * W` | `tfunc_Bitset_NBits` |
| `qGetBit` | `bit_idx` | — | `(w >> (bit_idx & W-1)) & 1` | `tfunc_Bitset_qGetBit` |
| `GetBit` | `bit_idx` | — | as `qGetBit` when `bit_idx >> log2 W < N`, else `false` | `tfunc_Bitset_GetBit` |
| `qSetBit`, `qClearBit` | `bit_idx` | `w \|= 1 << s`, `w &= ~(1 << s)` | — | |
| `SetBit`, `ClearBit` | `bit_idx` | as the `q` forms when in range, else nothing | — | |
| `qSetBitVal` | `bit_idx`, `val` | `w = (w & ~(1 << s)) \| (T(val) << s)` | — | |
| `qOrBitVal` | `bit_idx`, `val` | `w \|= T(val) << s` | — | |
| `BitsEmptyQ` | — | — | every word zero | |
| `ClearBitsAll` | — | every word zero | — | |
| `OrBits`, `ClearBits` | `rhs` (same ctype; not under a global) | `w \|= rhs.w`, `w &= ~rhs.w` | — | |
| `Sum1s` | — | — | `u64`, the bits set (`algo::u64_Count1s`) | |
| `Sup` | — | — | `i32`, highest set bit + 1, `0` for none | |
| `ExpandBits`, `AllocBit` | | only for a growable array | | |
| `bitcurs` | | cursor over set bits | | |

`Pmask` (`cpp/amc/pmask.cpp`): `PresentQ` is `$pmask_qGetBit(parent, bit)`,
`SetPresent` `$pmask_qSetBit(parent, bit)`, `Present_GetBit` returns `bit`.
`amc` also calls `SetPresent` from a member's `Set` and reader, and filters
printing on a `filter_print:Y` mask.

Divergences (`docs/DIVERGENCE.md` §4.27): the shift `1 << s` is
`2^(W-1) >> ((W-1)-s)`, `~x` is `(2^W-1) ^ x`; `Sum1s`/`Sup` loop over the
bits; `N`, `Nbits`, `Present_GetBit` take no parent and return `u32`; `Sup`
returns `u32`; no `qFind`; members' `Set`/reader do not mark the mask;
explicit `pmaskfld_member` and `filter_print:Y` rejected.

## 3. The abstract model

- The word `s < 2^W` (`Nat`). Bit `i` is `getN s i = s.testBit (i % W)`.
- `setN s i = s ||| 2^(i % W)`; `clrN s i = s &&& ((2^W-1) ^^^ 2^(i % W))`;
  `putN s i v = clrN s i ||| v.toNat * 2^(i % W)`;
  `orvN s i v = s ||| v.toNat * 2^(i % W)`; `cnt s k` the bits set below `k`;
  `supN s k` one past the highest bit set below `k`.
- No representation invariant beyond the word: `rdP m o f = some (ofN t s)`.

## 4. The CSubset shape

```c
uint32_t O_f_N(void)           { return 1; }
uint32_t O_f_Nbits(void)       { return W; }
bool O_f_qGetBit(O *parent, uint32_t bit_idx)
  { return (bool)((parent->f >> (T)(bit_idx & (W-1))) & 1); }
bool O_f_GetBit(O *parent, uint32_t bit_idx) { return bit_idx < W && <qGetBit's expression>; }
void O_f_qSetBit(O *parent, uint32_t bit_idx) { parent->f = parent->f | BIT; }
/* BIT = 2^(W-1) >> ((T)(W-1) - (T)(bit_idx & (W-1))) */
void O_f_SetBit(O *parent, uint32_t bit_idx) { if (bit_idx < W) { parent->f = parent->f | BIT; } }
/* qClearBit/ClearBit: f & ((2^W-1) ^ BIT); qSetBitVal: (f & ~BIT) | ((T)val * BIT); qOrBitVal: f | ((T)val * BIT) */
bool O_f_BitsEmptyQ(O *parent)  { return parent->f == 0; }
void O_f_ClearBitsAll(O *parent) { parent->f = 0; }
void O_f_OrBits(O *parent, O *rhs)    { parent->f = parent->f | rhs->f; }
void O_f_ClearBits(O *parent, O *rhs) { parent->f = parent->f & ((2^W-1) ^ rhs->f); }
uint64_t O_f_Sum1s(O *parent) { for (_i = 0; _i < W; ++_i) _sum = _sum + (uint64_t)((parent->f >> (T)_i) & 1); return _sum; }
uint32_t O_f_Sup(O *parent)   { for (_i = 0; _i < W; ++_i) if (((parent->f >> (T)_i) & 1) != 0) _r = _i + 1; return _r; }
bool O_m_PresentQ(O *parent)   /* qGetBit's expression at the literal bit */
void O_m_SetPresent(O *parent) /* qSetBit's at the literal bit */
uint32_t O_m_Present_GetBit(void) { return bit; }
```

Under the root the parent is `&g_Root`, as for every field. No allocation, no
traps; the only partial operation is `>>`, whose count is below `W` by the
mask or the loop bound.

## 5. Theorems

### 5.1 Call specifications (`Amcc.Gen.Bitset`, `Amcc.Gen.Pmask`)

`n_spec`, `nbits_spec`, `qGetBit_spec`, `getBit_spec`, `qSetBit_spec`,
`setBit_spec`, `qClearBit_spec`, `clearBit_spec`, `qSetBitVal_spec`,
`qOrBitVal_spec`, `bitsEmptyQ_spec`, `clearBitsAll_spec`, `orBits_spec`,
`clearBits_spec`, `sum1s_spec`, `sup_spec`, `word_writes`;
`Pmask.presentQ_spec`, `Pmask.setPresent_spec`, `Pmask.getBit_spec`.
Statements in `docs/API.md` (the `Bitset` section).

### 5.2 Index / xref: n/a (a value, not an index)
### 5.3 View: n/a (the database view models scalar fields; a bit set is one)
### 5.4 Laws

`getN_setN`, `getN_clrN`, `getN_putN`, `getN_orvN`, `cnt_le`, `supN_above`,
`supN_top`, `setN_lt`, `clrN_lt`, `putN_lt`, `orvN_lt`.

### 5.5 Requirement properties

`getBit_spec` states `amc`'s out-of-range answer (`false`) in `Nat`;
`supN_above`/`supN_top` are `Sup`'s documented meaning ("smallest N such that
the indexes of all 1 bits are below N"); `getN_*` state each write bit by bit.

### 5.6 Strengthenings: none

## 6. Tests

- `scripts/ssim/tier5_triage.ssim`: a `u64` bit set under the root (no
  `OrBits`), a `u8` and a `u32` bit set on a row, a `u32` mask named `pmask`
  over the row's other four fields (two of them bit sets), and a ctype with
  two masks (`nullable`, `pmask`) over its two other fields.
- `scripts/fuzz.sh scripts/ssim/tier5_triage.ssim 2000 1`: OK, 125/126
  functions called.
- `scripts/schema-proofs.sh` on the test schema alone: 126 functions
  covered, 0 not covered, standard axioms.
- Checker tests: `Amcc/Ssim/Checks.lean` (accept; non-integer word; out of
  bits; `filter_print:Y`; an array bit set).

## 7. Acceptance checklist

- [x] every tier-5 row is `proved`, `excluded` with a reason, or `todo` under a named card
- [x] every theorem in §5 exists, no `sorry`/`admit`/`native_decide`/new `axiom`
- [ ] S5 gate on the build server (the owner runs the full suite per batch)
- [x] `docs/API.md` section; `docs/DIVERGENCE.md` §4.27
- [x] report written (`docs/port/reports/tier5-triage.md`)

## 8. Files to read

`Amcc/Gen/Bitset.lean`, `Amcc/Gen/BitsetProof.lean`; `Amcc/Gen/BitfldProof.lean`
(the scalars); `Amcc/Gen/Calls.lean` (frames); `~/openacr/cpp/amc/bitset.cpp`,
`pmask.cpp`; `Statements.lean`'s `bitsetSection`.

## 9. Open questions

- Should `amc`'s member `Set` mark the mask once members have setters?
  Default: no until a `Val.Set` exists.
- Is `Global.Init` truly covered by the zero global once `dflt` lands?
  Default: `excluded` now; card `dflt` revisits it.
