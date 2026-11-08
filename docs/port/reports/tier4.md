# Report: tier4 (`Atree`, `Lpool`, `Count`, `Charset.Match`)

Card: `docs/port/cards/tier4.md`. Branch `port/tier4` (from `main`
`dc12862`). 2026-11-07.

## Outcome

All 39 tier-4 rows decided: 16 proved, 23 excluded, none left.

| catalog rows | status |
|---|---|
| `Atree.Insert`, `Remove`, `First`, `Last`, `Next`, `Prev`, `FirstGe`, `InTreeQ`, `EmptyQ` | proved: an `Atree` is generated as an `Rbtree`, whose theorems these are |
| `Atree.ElemLt`, `RemoveFirst`, `LastLt`, `RemoveAll`, `curs`, `Cascdel` | proved: new on every `Rbtree` (`Gen/RbtreeRest.lean`) |
| `Atree.Balance`, `Rebalance`, `Turn`, `TallerChild`, `UpdateDepth`, `Propagate`, `Connect`, `Disconnect`, `FirstImpl`, `LastImpl`, `InsertImpl`, `RemoveAllImpl` | excluded: internal to `amc`'s balancing; AMCC balances as a red-black tree |
| `Atree.Init` | excluded: zero is the empty tree (`Empty.rbtreeZ`), as `Bheap.Init` |
| `Atree.Reinsert` | excluded: used after the key changed, when the tree is out of order at the row, and `Rep` includes the order; the client calls `Remove`, changes the key, calls `Insert` |
| `Charset.Match` | proved (`dmmeta.charset` read and checked; `Gen/CharsetProof.lean`) |
| `Lpool.*` (6) | excluded: untyped blocks (`void *`) split by pointer arithmetic and copied by `memcpy`; CSubset memory is structured; AMCC's pool is `Tpool` |
| `Count.*` (3) | excluded: no corpus field uses it, and as an xref reftype it needs an `IxSpec` in every xref proof |

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `tier4 (S0): card` | the card |
| S1 | `tier4 (S1): an Atree field is generated as the proved Rbtree …` | `Gen.atreeAsRbtree` in `genSchema` and `Main`'s entry points; `Gen/Atree.lean` removed; `round1`, `wide` regenerated |
| S2–S4 rbtree | `tier4 (S2-S4 rbtree): the rest of Atree's API on every Rbtree …` | `Rbtree.elemLtDef`, `removeFirstDef`, `lastLtDef`, `removeAllDef`; `Curs.rbtreeEmit`; `Cascdel` over an `Rbtree`; `Gen/RbtreeRest.lean`; `scripts/ssim/tier4.ssim`; the checked-in schemas with an `Rbtree` regenerated |
| S1–S4 charset | `tier4 (S1-S4 charset): …` | `Dmmeta.charsetRuns`, the `dmmeta.charset` table; `Gen/Charset.lean`, `Gen/CharsetProof.lean`; the statement generator's `Charset` section |
| S5, S6 | last | API, DIVERGENCE §4.26, catalog, this report |

## Decisions

1. **Option (b) for `Atree`.** `Gen/Atree.lean` emitted the AVL tree and
   nothing proved it (`round1` 23 and `wide` 44 functions "not covered",
   the tree's and the `XrefMaybe`/`Unxref` of elements with an `Atree`
   index). Only `Gen/Schema.lean` and the statement generator used it. The
   schema is normalised (`Atree` → `Rbtree`) before every pass instead of
   teaching each pass a second name, so the xref, cursor, `Cascdel` and
   statement code needed no `Atree` case; `round1` and `wide` now list
   nothing as not covered.
2. **The new functions are the `Rbtree`'s**, for every `Rbtree` field, not
   only those that were `Atree`s: `library`, `many`, `shop` regenerated too.
3. **`RemoveAll` is `RemoveFirst` `n` times**, as `Llist`'s, so its proof is
   `rep_removeFirst` under a loop invariant; a removed row keeps its clear
   flag over later removals (`flag_keep`: it is off the side and apart from
   the owner).
4. **`LastLt` reuses `LowerBound`**: the row before the first of key `≥ k`
   (`prev`, threaded), or the tail; `prevB_lastLt` is the list fact.
5. **The cursor is `Llist`'s** (`Curs.llistFuns "curs"`): an `Rbtree`'s
   `First`/`Next` have the same names and the same meaning on the threaded
   list, so `LCur`, `lValidQ_spec`, `lAccess_spec` are reused and only
   `Reset`/`Next` are re-proved on `Rbtree.Rep`.
6. **`Charset` as runs written, not a bitmap.** `charsetRuns` is
   `Charset_ReadStrptrMaybe`'s reading of the expression; the C tests each
   run; `match_spec` says `Match(ch)` is membership in their union. The
   schema's file shows `charsetRuns "<expr>" r = some cs_<f>` by `decide`, so
   the statement reads from the expression.

## Gates

- `lake build`: passes.
- `scripts/schema-proofs.sh` restricted to `tier4`, `round1`, `wide`: all
  OK on the standard axioms, nothing listed as not covered — `tier4` 290
  theorems, 138 functions covered; `round1` 631, 262; `wide` 939, 385.
- `scripts/fuzz.sh scripts/ssim/tier4.ssim 2000 1`: OK, 3333 operations,
  75/75 functions called.
- Not run (the batch's): `--random`, `statements.sh`, `FAULT` fuzz, the
  other schemas' `schema-proofs` (`library`, `many`, `shop` were
  regenerated; `many`, `shop` are built by `lake build`, `library` only by
  `schema-proofs.sh`).

## Shared files

`Dmmeta.lean` (the `charset` tag, payload, `charsetRuns`, checks; `cascdel`
fits an `Atree`/`Rbtree`), `Ssim/Schema.lean` (`dmmeta.charset` head),
`Gen/Schema.lean` (`atreeAsRbtree`, `charsetOf`, the `Rbtree` cursor and
`Cascdel`), `Gen/Curs.lean` (`rbtreeEmit`), `Gen/Statements.lean` (the
`Rbtree` ops and specs, the cursor and `Cascdel` cases, the `Charset`
section; the dead `Atree` emitter term removed), `scripts/Statements.lean`
(`tier4Specs`), `docs/API.md`, `docs/DIVERGENCE.md` §4.26, `Main.lean`.

## Left open

- `docs/API.md`'s round-1 table still has the `Atree` row "not proved this
  round"; the appended `tier4` section supersedes it (shared-file rule:
  appends only). `DIVERGENCE` §4.4 likewise, superseded by §4.26.
- `scripts/schema-proofs.sh` still greps out `Atree` lines from its "not
  covered" summary; harmless, now never matched.
- `scripts/randschema.py` does not draw a `Charset`.
