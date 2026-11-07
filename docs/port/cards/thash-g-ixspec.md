# Card: thash-g-ixspec — an `IxSpec` (and the view) for the general `Thash`

## 0. Header

| | |
|---|---|
| id | `thash-g-ixspec` (branch `port/thash-g-ixspec`) |
| reftype | `Thash` stated through `ThashC.G`: a string key (`thash-strkey`) or `unique:N` (`thash-nonunique`) |
| catalog rows | `xref` (`XrefMaybe`, `Unxref`) of an element with such an index; the view rows of `Thash` for them |
| tier | 2 |
| depends on | `thash-strkey`, `thash-nonunique` (both `proved`) |
| reference template | `Xref.thashIx` (`Gen/XrefIx.lean`), `thashV` (`View/Ix.lean`), `thash_find*` / `thash_fit*` (`View/Laws.lean`) — all over `ThashC.Th` today |
| shared files touched | `Gen/XrefIx.lean`, `View/Ix.lean`, `View/Read.lean`, `View/Laws.lean`, `Gen/Statements.lean` (`hasIxSpec`, `ixSpecTerm`, the model section), `Dmmeta.lean` (lift "xref over a string key is not generated this round") |
| budget | S3 1 h, S4 6 h, S5 1 h |
| status | `S6` (2026-11-07; report `docs/port/reports/thash-g-ixspec.md`; the view of a string-keyed hash left to `smallstr-view`) |

## 1. Scope

- In: `G.thashIx` — an `IxSpec` for any `ThashC.G` (any key, either
  uniqueness): `ins v q = q :: v`, with the `Dup` outcome only when
  `uniq = true` (a row whose key is taken); `Th`'s `thashIx` becomes it at
  `Th.toG`, its statement unchanged.
- In: `XrefMaybe`'s unique pre-check (`x.uniq`, `Find` before insert) for a
  string key: the key goes to `Find` as the row's own key span.
- In: `thashV` for `G`, the read rule (`find_spec_nu`'s relation over the
  view's list), and the laws of `thash-nonunique` §5.4 (`findNU_none_iff`,
  `findNU_ins_same`, `findNU_ins_other`, `count_ins`, `count_erase`) and
  their string-key analogues.
- Accepted after this card: `dmmeta.xref` over a string-keyed hash.

## 2. Gate

`schema-proofs.sh --random 1 2 3 4 5 7 8 11 12` with `randschema.py`
drawing xrefs over string-keyed hashes; `nonunique.ssim` and `strkey.ssim`
with every function covered (no "not covered" line); `statements.sh`:
existing call specifications unchanged.
