# Card: thash-strkey — the chained `Thash` keyed by a `Smallstr` field

## 0. Header

| | |
|---|---|
| id | `thash-strkey` (branch `port/thash-strkey`) |
| reftype | `Thash` (`dmmeta.thash unique:Y open:N`) whose `hashfld` is an `rpascal` `Smallstr` field |
| catalog rows | `Thash.InsertMaybe`, `Thash.Find`, `Thash.Remove`, `Thash.Reserve`, `Thash.AbsReserve`, `Thash.N`, `Thash.Hash` — for a string key (the scalar-key rows stay `proved`) |
| tier | 2 (most of the corpus's 235 hashes are keyed by a string: `ind_ns`, `ind_ctype`, `ind_field`, …; the exchange's reference data needs it for symbols and users) |
| depends on | `smallstr`, `smallstr-strptr`, `csubset-bytespan`, `span-lib` (all `proved`) |
| reference template | the chained `Thash` (`Gen/Thash.lean`, `Gen/ThashC.lean`, `ThashFind/Insert/Remove/Grow`): this card parameterizes its key |
| shared files touched | `Gen/Schema.lean` (`keyOf` accepts a `Smallstr` key), `Gen/Statements.lean` (`hasIxSpec`, per-field rows), `Gen/Thash*.lean`, `docs/API.md`, `docs/DIVERGENCE.md` |
| budget | S1–S2 2 h, S3 1 h, S4 8 h, S5 1 h |
| status | `S2`: emitted and fuzz-tested (merged 2026-11-01); proofs (S3–S6) todo. S4 work in progress kept in `git stash` on `port/thash-strkey` (ThashC/ThashFind key generalization) |

## 1. Scope

- In: `Hash`, `InsertMaybe`, `Find`, `Remove`, `Reserve`, `AbsReserve`, `N`
  for a `Thash` whose key is an `rpascal` `Smallstr` field of the element.
  `Find` takes the key as an `amcc_span` (`amc`'s `const algo::strptr&`).
- Excluded, to card `thash-rest`: `FindX`, `FindRemove`, `GetOrCreate`,
  `EmptyQ`, `Cascdel`, `curs`, `Init`, `Uninit` (as for scalar keys).
- Excluded: `open:Y` with a string key. Rejected, message:
  `thash <owner>.<field>: open:Y requires a scalar key`.
- Excluded: `unique:N` (card `thash-nonunique`; whichever lands second
  covers the combination or rejects it explicitly).
- Excluded: padded `Smallstr` shapes (`rpad`, `lpad`) as keys: they have no
  operations (DIVERGENCE §3.7). Rejected, message:
  `thash <owner>.<field>: key <ct>.<x> is a padded Smallstr`.
- The view rule (`vcall_*` for these functions, `thashV` with a string
  key) is **not** here: it goes with string fields on the view, card
  `smallstr-view`, which should follow this one.

## 2. `amc`'s behavior

From `~/openacr/cpp/amc/thash.cpp` and `include/algo.inl.h`:

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `Find` | `const algo::strptr& key` | — | none | the row whose key bytes equal `key`, or NULL | `tfunc_Thash_Find` (`$Hashfldtype_Hash(0, key)`, then `ret->key == key`) |
| `InsertMaybe` | row | row not in (else no-op) | hash stored, `Reserve(1)`, refuse if a row with equal key bytes is in, else push on its chain | `true`/`false` | `tfunc_Thash_InsertMaybe` |
| `Remove`, `Reserve`, `AbsReserve`, `N` | as for scalar keys | | | | |

Equality is `algo::strptr ==`: same length and same bytes. The hash is
`algo::strptr_Hash` (CRC32C over the bytes).

Divergence (new, `docs/DIVERGENCE.md`): the string hash is FNV-1a 32
(`h = 2166136261; for b: h = (h ^ b) * 16777619`, `u32` wrapping), not
CRC32C — same reason as the scalar hash (no table in the subset). Any hash
is correct for the specification; only the distribution differs.

## 3. The abstract model

Unchanged from the scalar `Thash`: the index means a finite set of rows
(the view's list, up to permutation) with pairwise distinct keys. The key of
a row is now its `Smallstr` value `v : List UInt8` (`Gen.Smallstr.Rep`)
instead of a `Nat`.

- `Find(s)`: `some r` with `key r = s` if one exists, else `none`.
- `InsertMaybe(q)`, `q` not in: if some row has `key q`, `false` and nothing
  changes; else `q :: rs`, `true`.
- `Remove(q)`: `rs.erase q`. `N`: `rs.length`.

## 4. The CSubset shape

```c
uint32_t P_f_Hash(amcc_span key) {
  uint32_t h = 2166136261u;
  for (_i = 0; _i < key.n; ++_i) { h = (h ^ (uint32_t)key.p[_i]) * 16777619u; }
  return h;
}
E *P_f_Find(P *par, amcc_span key) {
  if (par->f_buckets_n == 0) return NULL;
  _idx = P_f_Hash(key) & (par->f_buckets_n - 1);
  _e = par->f_buckets_elems[_idx];
  loop (bounded by n + 1) while (_e && !span_eq(amcc_span_of(_e->k, 0, _e->n_k), key)) _e = _e->f_next;
  return _e;
}
```
`InsertMaybe` hashes `amcc_span_of(row->k, 0, row->n_k)` and compares with
`span_eq` on both rows' spans. `AbsReserve` and `Remove` are unchanged
(they use the stored `hashval`, never the key). `span_eq` comes from
`SpanLib.withLib`. No new allocation or trap.

## 5. Theorems

### 5.1 Generalize the key (S4, first)
`ThashC.Th` reads the key through `decKey kt`. Make the key abstract:
a key reader `keyOf : Mem → Path → Option K` with `[DecidableEq K]`, a
hash `hashK : K → UInt32`, and the three facts the proofs use — the key
depends only on the key field's paths (frame), the `Hash` call returns
`hashK` of it, the comparison in the loops decides key equality. Instantiate
twice: scalar (`decKey kt`, today's statements unchanged, by `rfl` or a
one-line restatement) and string (`Smallstr.Rep`'s value, FNV-1a,
`span_eq`). The existing scalar theorems must keep their names and
statements (`docs/STATEMENTS.txt` shows no removed or changed lines).

### 5.2 Call specifications (string key)
`find_spec`, `insertMaybe_spec`, `remove_spec`, `reserve_spec`,
`absReserve_spec`, `n_spec`, as for the scalar key, with `Rep` over string
keys; `find_spec` takes the key as `SpanRep m P off len s` and holds for any
`P` (a row's own key field included).

### 5.3 Index spec
`hasIxSpec` and the per-field rows in `Gen/Statements.lean` for a
string-keyed `Thash`, so `schema-proofs.sh` covers every emitted function.

### 5.4 Requirement properties (from §2, on lists)
- `find_some`: `Find(s)` returns `r` only if `r` is in and its key bytes
  are `s`; `find_none`: `NULL` only if no row's key bytes are `s`.
- `insert_refuses_dup`: `InsertMaybe` of a row whose key bytes equal an
  indexed row's returns `false` and leaves the index unchanged.
- `keys_distinct`: after any sequence of calls, indexed rows have pairwise
  different key bytes.
- `hash_irrelevant`: the specification does not mention the hash (stated as
  the model being independent of `hashK`).

## 6. Tests

- Schema `scripts/ssim/strkey.ssim`: a `Symbol` table (`Smallstr` key of
  length 16) and a `User` table (length 32), each with a `Tpool` and a
  string-keyed `Thash`, plus one scalar-keyed `Thash` in the same schema.
- Differential: `scripts/fuzz.sh scripts/ssim/strkey.ssim 4000 1 2 3`. The
  fuzzer draws keys from a small alphabet and short lengths so collisions
  and equal keys are frequent, and `Find` spans over live rows' own key
  fields as well as fresh arrays.
- Planted bugs, each caught on every seed: `Find` comparing lengths only;
  `InsertMaybe` skipping the duplicate check; the hash ignoring the last
  byte is NOT a bug (it must still pass — the spec does not depend on the
  hash) and is run as a positive control.
- `randschema.py` draws `Smallstr` keys for `Thash` (rpascal, `open:N`).
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3 4 5`.

## 7. Acceptance checklist

- [ ] every catalog row in §0 is `proved` or `excluded` with a reason
- [ ] every theorem in §5 exists under its name, no `sorry`/`admit`/`native_decide`/new `axiom`
- [ ] scalar `Thash` statements unchanged (`statements.sh --update` adds lines only)
- [ ] S5 gate passed (full build, `schema-proofs.sh --random 1 2 3 4 5`, `fuzz.sh`, `statements.sh`)
- [ ] `docs/API.md` section added; `docs/DIVERGENCE.md` entry for the string hash
- [ ] report written (`docs/port/reports/thash-strkey.md`)

## 8. Files to read

`docs/port/PORTING-GUIDE.md`, `Amcc/Gen/Thash.lean`, `Amcc/Gen/ThashC.lean`,
`Amcc/Gen/ThashFind.lean`, `Amcc/Gen/ThashInsert.lean`,
`Amcc/Gen/ThashRemove.lean`, `Amcc/Gen/ThashGrow.lean`,
`Amcc/Gen/Schema.lean` (`emitField`, `keyOf`), `Amcc/Templates/Smallstr.lean`,
`Amcc/Gen/SmallstrStrptr.lean`, `Amcc/View/Span.lean`, `Amcc/View/SpanLib.lean`
(`span_eq`'s specification), `Amcc/Gen/Statements.lean`,
`~/openacr/cpp/amc/thash.cpp`.

## 9. Open questions

- Generalizing `ThashC` (§5.1) versus a parallel string copy of the four
  proof files. Default: generalize; fall back to a copy only if the scalar
  statements cannot be kept unchanged, and say so in the report.
- Should the key's `Smallstr` carry a minimum length (e.g. non-empty)? `amc`
  allows the empty key. Default: allow it.
