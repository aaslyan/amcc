# Report: smallstr-strptr

Card: `docs/port/cards/smallstr-strptr.md`. Branch `port/smallstr-strptr`.
2026-10-31. The first user of `csubset-bytespan`'s spans.

## Outcome

| catalog row | status |
|---|---|
| `Smallstr.Getary`, `.SetStrptr`, `.AddStrptr` (`rpascal`) | proved |
| `Smallstr.AssignStrptr`, `.CtorStrptr` | excluded: C++ `operator=` and constructor over `SetStrptr` |
| `Smallstr.ReadStrptrMaybe`, `.Print` | todo, card `ssim-read` |

Emitted (`Templates/Smallstr.lean`): `getaryDef` (`amcc_span_of(row->f, 0,
n_f)`), `setStrptrDef` and `addStrptrDef` (clip, then a `forN` over
`(s).p[_i]` writing `row->f[...]`, then the count). `defsFor` now gives seven
functions; `SmallstrWf`'s name-distinctness lemmas cover the three new names.

Proved (`Gen/SmallstrStrptr.lean`, namespace `Amcc.Gen.Smallstr`):
`getary_spec`, `getary_rep`, `getary_value`, `setStrptr_spec`,
`addStrptr_spec`; requirement properties `setStrptr_value`,
`addStrptr_value`, `setStrptr_src`, `addStrptr_src`,
`addStrptr_keeps_prefix`; aliasing `setStrptr_self`, `setStrptr_getary`,
`addStrptr_self`. Internal: `setStrptr_core`, `addStrptr_core` (the loops,
`ex_forN_inv`, invariant "the array is `cpy bs sb j i`"), `src_cases`,
`src_read`, `src_spanAt`, list lemmas on `cpy`. Registered per field in
`Gen/Statements.lean` (three lookups and thirteen theorems more per `rpascal`
field) and by name in `scripts/Statements.lean` (`smallstrStrptrSpecs`).

## Statement decisions

1. **The source as `SpanRep m P off len s`**: the `u8` array at `P` holds
   `src`, the span is inside it, `len < 2^32`, and `s` is its bytes.
   No hypothesis on where `P` is: `src_cases` proves that a `u8` array path
   overlapping the row's string is that string's array, and never overlaps
   the count byte.
2. **`SetStrptr` holds for any source**, its own field included (the
   forward loop reads byte `off + i ≥ i` before writing it), so it has
   snapshot semantics: the value is `s.take N` where `s` is read before the
   call.
3. **`AddStrptr` with its own array as source is specified when the source
   lies within the value or past it** (`off + len ≤ |v| ∨ |v| ≤ off`). A
   source straddling the count would read bytes the loop already wrote; in
   `amc` it is `memcpy` with overlap (undefined). No copy direction is right
   for both cases and a span cannot be compared with the array, so the
   case is left unspecified (DIVERGENCE §3.9). Self-append through
   `Getary` is covered (`addStrptr_self`).
4. **"The source is not modified"**: `addStrptr_src` (any specified source
   that is not past the value reads the same bytes after the call, the row's
   own value included) and `setStrptr_src` (a source apart from the row).
   For `SetStrptr` from its own field the source is the destination, so the
   stated aliasing facts are `setStrptr_self` and `setStrptr_getary`.
5. **Requirement properties in `Nat`**: prefixes and `min` lengths
   (`setStrptr_value`, `addStrptr_value`), stated without the model
   functions.
6. **`AddStrptr`'s clip subtracts** (`_n < N - _k`), so a long span cannot
   wrap the comparison; `_k ≤ N` comes from `Rep`.
7. Memory-level specifications like `smallstr`'s; the client tactic is not
   used, since there is no view rule for string fields yet (`smallstr-view`).

No existing theorem changed or weakened.

## Tests

- `Gen/Fuzz.lean`: span arguments `@h.f.off.len` over live rows' byte arrays,
  always in bounds (one in five the row's string, one in five the whole
  array, so the clip is hit); one copy in three reads the row's own array;
  a span result prints as its bytes, on both sides. **Requirement oracle**:
  after every `SetStrptr`/`AddStrptr` the semantics' new value is compared
  with `s.take N` / `(v ++ s).take N` on Lean lists (the source read before
  the call); a mismatch answers `requirement`, which the C never prints.
- `Gen/SmallstrStrptrChecks.lean`: the same oracle by `#guard` on fixed
  sequences at `N = 16` and `N = 255` (span longer than `N`, full string,
  one byte short, self-append twice, `SetStrptr` from itself and from part
  of itself, from its whole array). Two planted bugs fail it: `AddStrptr`
  storing the unclipped count, `SetStrptr` clipping at `N + 1`. Both stay
  in bounds, so only the requirement catches them.
- The count bug, planted in the emitter, also made `fuzz.sh` report
  `DIFFERS` (`requirement` against `ok`) on seed 1; with the checks module
  in the build, a planted emitter now fails `lake build` itself.
- The first fuzz run with self-aliasing found the straddling `AddStrptr`
  case (decision 3); the oracle now skips exactly that case.
- `smallstr_ops.ssim` gained `Instr.note`, `rpascal` 64. 255 was planned:
  a 256-byte inline array in a pooled row makes `Tpool.ZOk`'s `decide` in
  the generated spec file time out (40 s with no heartbeat limit). That is a
  `Tpool` scaling limit (quadratic over the zeroing writes), not this
  card's; it would hit any real schema with a long string in a pool.

## Gates

| gate | result |
|---|---|
| `lake build` (full) | pass, 225 jobs (after adding `Gen.SmallstrStrptr` to `Core.lean`, see below) |
| `schema-proofs.sh --random 1 2 3 4 5` | pass: library 537, many 97, pool 7, round1 308 (23 not covered, as before), shop 212, smallstr_ops 103 theorems with 30/30 covered (was 55, 20/20), wide 443 (44, as before), rnd1–5 136/109/263/185/212; standard axioms; `smallstr`, `upptr` not accepted (no root), as before |
| `fuzz.sh smallstr_ops.ssim 4000 1 2 3` | pass: 5887, 5915, 5825 operations, 30/30 functions; about 780 copies per seed, about 265 of them from the row's own array |
| `statements.sh --update` | pass, 9.5 min: 5130 theorems checked, 0 non-standard axioms; `docs/STATEMENTS.txt` gains 15 statements (the 13 registered, and `rep_bound`, `rep_spanRep` through the `rep_` prefix), none removed or changed |

## Commits

`3f83b85` S0 card; `b7efab1` S1 emitter; `2df09ce` S2 fuzzer, oracle,
planted bugs; `7c702e3` S3/S4 statements and proofs; `8cb9217` S5
registration; the last commit: docs, catalog, `STATEMENTS.txt`, and the
`Core.lean` import of `Gen.SmallstrStrptr`.

A slip worth recording: `7c702e3` meant to import the proof module in
`Core.lean` after `Gen.SmallstrProof`, which `Core.lean` does not import
directly, so the edit did nothing and the full build skipped the module
(it was built by name, and by every generated spec file). The first
`statements.sh` run then recorded nothing new. Fixed in the last commit;
the guide's S5 checklist could say "grep `Core.lean` for the new module".

## What remains

- `ReadStrptrMaybe`, `Print`: card `ssim-read`.
- A view rule for string fields (card `smallstr-view`), after which client
  code can use `vcall_*` on these calls.
- `Tpool.ZOk` for long inline arrays (above).
- `AddStrptr` from a source straddling its own count: unspecified.
