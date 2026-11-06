# Card: thash-nonunique — the chained `Thash` with `unique:N`

## 0. Header

| | |
|---|---|
| id | `thash-nonunique` (branch `port/thash-nonunique`) |
| reftype | `Thash` with `dmmeta.thash unique:N` (chained, `open:N`) |
| catalog rows | `Thash.InsertMaybe`, `Thash.Find`, `Thash.Remove`, `Thash.Reserve`, `Thash.AbsReserve`, `Thash.N` — for `unique:N` (the `unique:Y` rows are already `proved`) |
| tier | 2 (3 of the corpus's 235 hashes are `unique:N`: rare, but every layer changes a little, which makes it a good pilot) |
| depends on | none |
| reference template | the chained `Thash` (`unique:Y`) itself: this card parameterizes it |
| shared files touched | `Dmmeta.lean` (lift the rejection), `Schema.lean` (pass `unique`), `Statements.lean` (`hasIxSpec`, the spec table for `unique:N`), `View/Ix.lean` (`thashV` for both), `View/Read.lean` (a relational find rule), `View/Laws.lean`, `docs/API.md` |
| budget | S1–S2 2 h, S3 1 h, S4 6 h, S5 1 h |
| status | `S6` (call specifications proved, 2026-11-05; §5.2–5.4 moved to card `thash-g-ixspec`; report `docs/port/reports/thash-nonunique.md`) |

## 1. Scope

- In: `InsertMaybe`, `Find`, `Remove`, `Reserve`, `AbsReserve`, `N`,
  `InHashQ`, `Hash` for `unique:N`; its `IxSpec`, `VIx`, read rule, laws.
- Excluded here, to card `thash-rest` (both uniquenesses): `FindX`,
  `FindRemove`, `GetOrCreate`, `EmptyQ`, `Cascdel`, `curs`, `Init`,
  `Uninit`. `GetOrCreate` has no meaning for `unique:N` in `amc` (it creates
  when no row has the key) and stays `unique:Y`-only.
- Excluded: the open-addressing hash (`open:Y`) with `unique:N`. Still
  rejected, message: `thash <owner>.<field>: open:Y requires unique:Y`.
- Accepted after this card: `dmmeta.thash … unique:N` with `open:N`. The
  message `only unique:Y is supported` (`Dmmeta.lean`) goes; its test at
  `Dmmeta.lean` (`a non-unique hash`) changes to expect acceptance.

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/thash.cpp`:

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `InsertMaybe` | row | row not in this hash (else no-op) | hash stored, `Reserve(1)`, row pushed on its bucket's chain head; **no duplicate check** when `unique:N` | `true` (also when already in) | `tfunc_Thash_InsertMaybe`, lines 332–373 (`if (thash.unique)` guards the scan) |
| `Find` | key | — | none | first row on the key's chain with that key, or NULL | `tfunc_Thash_Find`, 125 |
| `Remove` | row | — | unlinks row if in | — | `tfunc_Thash_Remove`, 394 |
| `Reserve`/`AbsReserve` | n | — | grows buckets, rehashes | — | 160, 171 |
| `N` | — | — | — | count | 314 |

Unspecified by `amc`: **which** of several rows with the key `Find` returns.
A chain is pushed at its head, so between rehashes it is the most recently
inserted. A rehash (`Reserve`) relinks rows bucket by bucket, which can
reorder a chain. AMCC states the relation, not an order (§3).

Divergences: none beyond the chained hash's existing ones (hash function,
zero state, membership flag; `docs/DIVERGENCE.md`).

## 3. The abstract model

- The structure means a **finite set of rows** (the view's list, up to
  permutation, as today). Keys may repeat.
- `InsertMaybe(q)`, `q` not in: the set becomes `q :: v`; returns `true`.
- `Find(k)`: returns `none` exactly when no row of `v` has key `k`; returns
  `some r` only for `r ∈ v` with key `k`. Which one is not stated.
- `Remove(q)`: `v.erase q`. `N`: `v.length`.
- `Rep m o v`: as `ThashC.Th.Rep` without the conjunct
  `rs.Pairwise (fun a b => t.keyN m a ≠ t.keyN m b)`. Parameterize: `Rep`
  takes `uniq : Bool` and keeps the conjunct when `uniq = true`, so every
  existing `unique:Y` theorem keeps its statement (instantiated at `true`).

## 4. The CSubset shape

- `insertMaybeDef` takes `uniq : Bool`. When `false`, the scan loop (`loopW
  "_it" …` and the `_e`, `_bd` locals) is not emitted, and the push is
  unconditional. Printed C for `unique:Y` must stay byte-identical (the
  exchange's witnesses depend on it).
- `findDef`, `removeDef`, `reserveDef`, `absReserveDef`, `nDef`: unchanged.
  The find loop's bound (`n + 1`) still holds with duplicates.
- No new CSubset features.

## 5. Theorems

### 5.1 Call specifications (`Amcc/Gen/Thash*.lean`, namespace `ThashC.Th`)

- `insertMaybe_spec_nu`: `Rep false m o rs`, `q ∉ rs` ready → `InsertMaybe`
  returns `true`, `Rep false m' o (q :: rs)`, footprint `opW m o (q :: rs)`;
  or a trap only when growth is refused and `buckets_n < |rs| + 1`.
- `insertMaybe_reserved_nu`: with `buckets_n ≥ |rs| + 1`, no trap, and
  `buckets_n` unchanged.
- `find_spec_nu`: `Rep false m o rs` → `Find(k)` returns `(m, some (encPtr x))`,
  where `x = none ↔ ∀ r ∈ rs, keyN m r ≠ some k`, and
  `x = some r → r ∈ rs ∧ keyN m r = some k`.
- `remove_spec`, `reserve_spec`, `absReserve_spec`, `n_spec`,
  `inHashQ_spec`: restated over `Rep uniq` for both values of `uniq`. Their
  proofs must not use the uniqueness conjunct; if one does, it is split into
  two cases.

### 5.2 Index / xref (`Amcc/Gen/XrefIx.lean`)

- `thashIx` takes `uniq`. With `uniq = false`, `ins v q = q :: v` with no
  `Dup` outcome; `XrefMaybe`'s `Dup` case never arises from this index.

### 5.3 View (`Amcc/View/Ix.lean`, `Amcc/View/Read.lean`)

- `thashV` takes `uniq`. The `okOf` side condition drops the key-freshness
  hypothesis when `uniq = false`.
- `thash_find_nu` (`Read.lean`): `vex_read` with the result `x` satisfying
  §5.1's relation over `s.ix k o`.
- `Statements.lean`: `hasIxSpec` accepts `unique:N` chained hashes;
  `ixSpecTerm` passes `uniq`.

### 5.4 Laws (`Amcc/View/Laws.lean`; per schema in `<Stem>Model.lean`)

- `findNU_none_iff`: `findNU v k = none ↔ ∀ r ∈ v, key r ≠ k` (with `findNU`
  the relation of §3).
- `findNU_ins_same`: after inserting `q` with key `k`, `findNU` on `k` is not
  `none`.
- `findNU_ins_other`: inserting `q` with key `≠ k` leaves whether `k` is found
  unchanged, and any row found was already there.
- `count_ins`, `count_erase`: the number of rows with key `k` rises by one,
  falls by one.

### 5.5 Strengthenings

None. `unique:Y` statements are unchanged, as instances at `uniq = true`.

## 6. Tests

- Schema `scripts/ssim/thash-nonunique.ssim`: a root owning a `unique:N`
  hash of `Order` by `status` (u8), and a `unique:Y` hash of `Order` by `id`
  on the same pool. A `Customer` row owning a `unique:N` hash of its orders by
  `day` (row-owned).
- Differential: `scripts/fuzz.sh scripts/ssim/thash-nonunique.ssim 4000 1 2 3`,
  then `FAULT=7` with the same seeds (the insert allocates). The fuzz driver
  compares `Find`'s answer as "some row with this key, or NULL". Teach the
  comparator to accept any member for a `unique:N` `Find` (a one-line rule in
  `Gen/Fuzz.lean`, keyed by the field's uniqueness).
- Acceptance: extend `scripts/randschema.py` to draw `unique:N` for chained
  hashes with probability 1/3; `scripts/schema-proofs.sh --random 1 2 3 4 5`.
- Checker: the `Dmmeta.lean` example `a non-unique hash` now expects
  acceptance; add one that rejects `unique:N` with `open:Y`.
- The exchange's `store.ssim` regenerates byte-identical C (it has no
  `unique:N`).

## 7. Acceptance checklist

- [ ] the six catalog rows for `unique:N` are `proved`
- [ ] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [ ] S5 gate passed on the build server
- [ ] `unique:Y` printed C byte-identical for every checked-in schema
- [ ] `docs/API.md`: the `Thash` section gains a `unique:N` paragraph
- [ ] report `docs/port/reports/thash-nonunique.md`

## 8. Files to read

- S1–S2: `Amcc/Gen/Thash.lean`, `Amcc/Dmmeta.lean` (the `thash` record and
  its check), `Amcc/Gen/Schema.lean` (where `openHash` is passed),
  `Amcc/Gen/Fuzz.lean`, `~/openacr/cpp/amc/thash.cpp` lines 120–420.
- S3–S4: `Amcc/Gen/ThashC.lean` (`Rep`), `ThashFind.lean`, `ThashInsert.lean`,
  `ThashRemove.lean`, `ThashGrow.lean`; `Amcc/Gen/XrefIx.lean` (`thashIx`).
- S5: `Amcc/View/Ix.lean` (`thashV`), `Amcc/View/Read.lean`,
  `Amcc/Gen/Statements.lean` (`thashSpecs`, `hasIxSpec`, `ixSpecTerm`).

## 9. Open questions

- Should `Find` on `unique:N` be specified as "the most recently inserted
  with the key, since the last rehash"? Default: no; the relation only. The
  order does not survive a rehash, and nothing in the corpus relies on it.
