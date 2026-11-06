# Report: thash-strkey (a chained `Thash` keyed by a `Smallstr` field)

Card: `docs/port/cards/thash-strkey.md`. Branch `port/thash-strkey`.
2026-11-05. Every function of the card proved for a string key; the scalar
statements unchanged.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 card | `2642ffe` | the card |
| S1 emit | `ec4ee31` | `Thash.emitStr`: FNV-1a `Hash` over a span, `span_eq` in the walks, rejections, `scripts/ssim/strkey.ssim` |
| S2 differential | `57a7f86` | the fuzzer's requirement oracle for a string-keyed `Thash` |
| S4a | `ae20a7d` | `ThashC.KeyR`, `ThashC.G` (a `Thash` over any key); `G.find_spec`, the scalar `Find` routed through it; `span_eq` on one memory (`SpanLibMem.eq_mspec`) |
| S4b | next | `Amcc/Gen/ThashStr.lean`: the string key (`strGet`, `strKey`, `fnv`), `hash_spec`, `find_spec` |
| S4c | next | `Remove`, `AbsReserve` over any key; `Th` wrappers |
| S4d | next | `InsertMaybe` over any key (`G.InsertCode`: the hashed argument and the duplicate search); the string key's parts (`ThashStr.insertCode`, `dup_scan`); the statement generator for string-keyed fields |
| S5, S6 | last | `libSpec` for `span_eq`, regenerated `Amcc/Generated/*.lean` (one import line), `docs/API.md`, `docs/DIVERGENCE.md`, this report |

## Decisions

1. **Generalize, not copy** (card §9). The four proof files (`Find`,
   `Insert`, `Remove`, `Grow`) are now stated over `t : ThashC.G`, a
   `FieldCtx` with a `KeyR`: the key's type, the fields it is read from, the
   read, the hash, and two facts — the key depends only on its fields
   (`frame`), and a key that reads has readable fields (`readable`). The
   scalar `Th` is `G` at `scalarKey` (`Th.toG`, `Th.rep_iff`); its public
   theorems keep their names and statements as one-line wrappers
   (`statements.sh`: 205 call specifications unchanged).
2. **The key-dependent code is a parameter of the proof.** `Find` and
   `InsertMaybe` differ between keys only in the `Hash` argument and the
   chain walk. `G.FindCode` and `G.InsertCode` say what those parts must do;
   `Th.findCode`/`Th.insertCode` and `ThashStr.findCode`/`ThashStr.insertCode`
   prove it for each key. `Remove` and `AbsReserve` use the stored hash and
   needed only the key's frame.
3. **A string key reads `k[0 .. n_k)`** (`strGet`): the array must hold
   bytes and the count byte be within it. No capacity appears: the
   `Smallstr` invariant is not needed by the hash.
4. **`Find` takes any span** (`KA`): a window of any byte array, a row's own
   key field included, as `amc`'s `const algo::strptr&`.
5. **The empty key is allowed** (card §9), as `amc` allows it.

## Found

- `span_eq` had only a database-level specification; the walks run on one
  memory, so `SpanLibMem.eq_mspec` was added (the `View` proof, step for
  step).
- Three borrowings across files had to be kept stable: `ex_single` and
  `double_loop` (used by `TaryGrow`, `OhashReserve`), and `Th.blkW`/`opW`/
  `repFp` must stay definitions over `Th`'s own fields, not abbreviations of
  `G`'s, or `rw` in `XrefIx` stops matching.

## Not done (follow-up cards)

- The view rule (`vcall_*`) for string keys: card `smallstr-view`.
- An `IxSpec` for a string-keyed hash, so `xref` over it is covered:
  `hasIxSpec` is false for string keys until then.
- `randschema.py` draws a string-keyed `Thash` on the root without an xref
  (an xref over a string key is refused by the checker until the `IxSpec`).

## Gate

- Full build: 240 modules.
- `statements.sh`: 5,557 theorems with standard axioms; 205 call
  specifications unchanged.
- `schema-proofs.sh --random 1 2 3 4 5` and `--random 1 7 8 9 12` (seeds that
  draw string-keyed hashes): every schema OK; `strkey` 178 theorems, 53
  functions covered, 0 not covered.
- `fuzz.sh scripts/ssim/strkey.ssim 4000 1 2 3`: OK, 54/54 functions called.

Size: about 1,500 lines added and 320 changed across the six `Thash` files,
`ThashStr.lean` and the generator.
