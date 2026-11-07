# Card: thash-rest — the rest of the chained `Thash`

## 0. Header

| | |
|---|---|
| id | `thash-rest` (branch `port/thash-rest`) |
| reftype | `Thash` (chained; any key, either uniqueness: `ThashC.G`) |
| catalog rows | `EmptyQ`, `FindX`, `FindRemove` → `proved`; `Init` → `excluded`; `GetOrCreate`, `Cascdel`, `Uninit` → card `thash-pool`; `curs` → card `cursors` |
| tier | 2 |
| depends on | `thash-strkey`, `thash-nonunique`, `thash-g-ixspec` |
| reference template | `G.find_spec_nu`, `G.remove_spec`, `G.n_spec` |
| shared files touched | `Gen/Thash.lean` (three definitions, the emitters' function lists), `Gen/Statements.lean` (the three `Thash` sections, the generated module's imports) |
| budget | S4 3 h |
| status | `S6` (2026-11-07; report `docs/port/reports/thash-rest.md`) |

## 1. Scope

- `EmptyQ(o)`: `n == 0`.
- `FindX(o, key)`: `Find`, a trap (code 6) when no row has the key; `amc`'s
  `vrfy(ret, "key_error")` throws.
- `FindRemove(o, key)`: `Find`, then `Remove` of the row found; `amc` walks
  the chain once with a pointer to the previous link. The row taken out is
  the one `Find` answers (the first on its chain), so the effect is the same.
  `amc` emits it only with `dmmeta.findrem`; AMCC emits it for every chained
  hash (an unused function costs nothing in C).
- Both start with `if (n == 0)` (a trap, or `NULL`): an empty table answers
  without calling `Find`, as `amc`'s bucket arithmetic does, and the body
  names `parent` under the root too.
- Excluded: `Init` (AMCC's zero state is the empty table, `Empty.G.rep_zero`;
  `amc` allocates 4 buckets up front).
- Moved: `GetOrCreate` and `Cascdel` call the element's pool (`Alloc`,
  `XrefMaybe`, `Delete`) and `Uninit` frees the bucket block from a pool's
  `Delete`: card `thash-pool`. `curs`: card `cursors` (every reftype's).

## 2. Gate

`schema-proofs.sh` on every schema (each chained hash gets the three
functions; every one covered), `statements.sh` (existing lines unchanged),
fuzz on `strkey` and `nonunique` with and without `FAULT=7`, `smoke.sh`.
