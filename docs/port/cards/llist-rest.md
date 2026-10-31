# Card: llist-rest — the rest of the `zd` list: `RemoveAll`, `qLast`

## 0. Header

| | |
|---|---|
| id | `llist-rest` (branch `port/llist-rest`) |
| reftype | `Llist`, flavour `zd` (`dmmeta.llist havetail:Y havecount:Y`, the only flavour AMCC generates) |
| catalog rows | `Llist.RemoveAll`, `Llist.qLast` → `proved`; `Llist.RotateFirst`, `Llist.DestructiveFirst`, `Llist.Init` → `excluded` |
| tier | 2 |
| depends on | none |
| reference template | `Llist` itself |
| shared files touched | `Statements.lean` (`llistOps`, `llistSpecs`), `docs/API.md` |
| budget | S1–S2 1 h, S3 0.5 h, S4 3 h, S5 1 h |
| status | `proved` (2026-10-31) |

## 1. Scope

- In: `RemoveAll`, `qLast`.
- Excluded, with reasons:
  - `RotateFirst`: `amc` emits it only for circular lists (`llist.cpp`
    `tfunc_Llist_RotateFirst`, `if (circular)`); `zd` is not circular.
  - `DestructiveFirst`: `amc`'s generator is empty (`tfunc_Llist_DestructiveFirst`).
  - `Init`: AMCC's zero state is the empty list (`Gen/EmptyProof.lean`,
    `docs/API.md` "Zero is empty"); there is nothing to initialize.
- To other cards: `Cascdel` (`llist-cascdel`: needs the element's pool
  `Delete` with its `Unxref`), `curs`/`delcurs` (`cursors`, every reftype),
  the other flavours `cd`, `zs`, `zdl`, `zsl`, `cs`, `csl`, `cdl`
  (`llist-flavours`; the corpus has 74 `zd`, 18 `cd`, 16 `zs`, 4 `zdl`,
  2 `zsl`, one each of the others).

## 2. `amc`'s behavior

| function | arguments | precondition | effect | returns | source |
|---|---|---|---|---|---|
| `RemoveAll` | parent | — | head, tail := NULL; n := 0; every row that was in: `next := -1` (not in), `prev := NULL` | — | `llist.cpp` `tfunc_Llist_RemoveAll` (walks the list once) |
| `qLast` | parent | list not empty (else undefined: dereferences NULL) | none | the tail, by reference | `tfunc_Llist_qLast`, `havetail` case |

Divergences:
- `RemoveAll` runs `RemoveFirst` `n` times instead of walking the list. The
  end state is the same as `amc`'s under AMCC's existing representation of
  "not in" (the `in` flag, `docs/DIVERGENCE.md` §1.2): every row that was in
  has `next = prev = NULL`, `in = false`; the owner is empty. Cost is O(n)
  either way, with a few more writes per row (the successor's `prev`).
- `qLast` returns a pointer (CSubset has no references); on an empty list it
  returns NULL rather than being undefined. Its specification requires the
  list non-empty, as `amc`'s use does.

## 3. The abstract model

The list's model is unchanged (`Rep c m o qs`, a list in order).
- `RemoveAll`: `qs` becomes `[]`; every row of `qs` is no longer in the list
  (its element fields read `⟨none, none, false⟩`, as after `Remove`).
- `qLast`: returns `qs.getLast?`.

## 4. The CSubset shape

```c
void O_f_RemoveAll(O *parent) {
  uint32_t _k = parent->f_n;
  for (uint32_t _i = 0; _i < _k; ++_i) O_f_RemoveFirst(parent);
}
E *O_f_qLast(O *parent) { return parent->f_tail; }
```
`RemoveFirst`'s returned row is discarded (`Stmt.call none`). No new CSubset
features; no allocation; no traps.

## 5. Theorems (`Amcc/Gen/LlistProof.lean`)

### 5.1 Call specifications
- `rep_qLast`: `Rep c m o qs` → `qLast` returns `(m, some (encP qs.getLast?))`.
- `rep_removeAll`: `Valid c`, lookups for `Remove`, `RemoveFirst`,
  `RemoveAll`, `Rep c m o qs`, `qs.length < 2^32` (the count is a `u32`) → `∃ m'`, `RemoveAll` returns `(m', none)`,
  `Rep c m' o []`, every `q ∈ qs` has `EncE c m' q ⟨none, none, false⟩`, and
  `PWrites (fp c o (· ∈ qs)) m m'`.
### 5.2 Index / xref: n/a (no change to `llistIx`).
### 5.3 View: `vex_removeAll` deferred to card `llist-view-removeall` (the view's rule needs the rows' readiness after the walk; the call specification is what clients of the memory level cite).
### 5.4 Laws: n/a (the model is `[]`).
### 5.5 Strengthenings: `rep_removeFirst` also states that the old head reads `⟨none, none, false⟩` (what `rep_remove` already said of the row it unlinks).

## 6. Tests

- Schema: `scripts/ssim/many.ssim` already has root-owned and row-owned `zd`
  lists; no new schema.
- Differential: `scripts/fuzz.sh scripts/ssim/many.ssim 4000 1 2 3` (the
  fuzzer draws every public generated function, `RemoveAll` and `qLast`
  included; `qLast` on an empty list returns NULL in both).
- Acceptance: `scripts/schema-proofs.sh --random 1 2 3`.
- Every checked-in schema's generated C gains the two functions; nothing else
  in it changes.

## 7. Acceptance checklist

- [x] catalog rows set
- [x] `rep_qLast`, `rep_removeAll` exist, no `sorry`/`admit`/`native_decide`/new `axiom`
- [x] S5 gate passed
- [x] `docs/API.md` `Llist` table: two rows; `docs/DIVERGENCE.md`: the two lines of §2
- [x] report `docs/port/reports/llist-rest.md`

## 8. Files to read

`Amcc/Gen/Llist.lean`; `Amcc/Gen/LlistProof.lean` (`rep_removeFirst`,
`rep_last`, the `frame_fnP` pattern); `Amcc/Logic/Ex.lean` (`ex_forN_inv`);
`Amcc/Gen/Statements.lean` (`llistOps`, `llistSpecs`);
`~/openacr/cpp/amc/llist.cpp` (`RemoveAll`, `qLast`, `RotateFirst`,
`DestructiveFirst`).

## 9. Open questions

- Should `RemoveAll` walk the list in one pass, as `amc` does? Default: no.
  Reusing `RemoveFirst` makes the proof a short loop invariant over a proved
  call; a one-pass version is a later optimization card if it ever shows in a
  profile.
