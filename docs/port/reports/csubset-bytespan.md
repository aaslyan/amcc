# Report: csubset-bytespan (read-only byte spans)

Card: `docs/port/cards/csubset-bytespan.md`. Branch `port/csubset-bytespan`.
2026-10-31. A language card: the five phases of the brief, each committed
after a full `lake build`. §7 took its defaults: out of bounds is a proof
obligation only (assertions under `-DAMCC_SPAN_CHECK`), `u32` lengths, no
`spanOfStr`.

## Phases and commits

| phase | commit | what |
|---|---|---|
| 1 syntax, semantics, Wf, ripple | `4bb26c8` | `ValTy.span`, `Ty.span`, `Value.span P off len`, `Err.span`, `Expr.spanOf/spanLen/spanAt/spanSub`; `spanOfLoc`, `spanLenV`, `spanAtV`, `spanSubV`; typing in `Wf.inferExpr`, obligation 7 reused in `addrChecks`; `CSubset/SpanChecks.lean` (program checked and run by `rfl`, seven negative controls) |
| 2 printer, parser, parse-back | `590af5d` | the fixed header once per program using spans; parse-back `#guard`s in `ParseChecks` |
| 3 frame, agreement with C | `7e97eb2` | `CSubset/Span.lean`, `Codegen/SpanC.lean` |
| 4 view rules, tactic, example | `cba22dc` | `View/Span.lean`, `veval_tac`, `View/SpanCount.lean` |
| 5 differential test | `ac1319f` | `Gen/SpanFuzz.lean`, `amcc --span-fuzz`, `scripts/span-fuzz.sh` |
| docs, statements | last commit | this report, `CSUBSET-CAPABILITIES.md`, card status, `DIVERGENCE.md` §3.8 wording, `scripts/Statements.lean` (`spanSpecs`), `docs/STATEMENTS.txt` |

## Decisions not fixed by the card

1. **`Ty.span` exists**, as well as `ValTy.span`. The typing judgement
   (`Wf.inferExpr`, the parser's `exTy`) is over `Ty`, and `ValTy.toTy` must
   stay total; a separate type language would have rewritten the checker and
   every `GenWellFormed` proof. `Ty.span` is a typing type only:
   `Wf.Ty.sizesOk .span = false`, so a span in a struct field, a global, an
   array element, a pointee of an allocation is refused (the message is the
   existing "bad array size"), and `zeroOfTy .span = none`. A local of type
   `ptr span` is accepted but uninhabited except by `NULL` (no lvalue of
   span type can have its address taken).
2. **A span reads memory when read.** `spanAtV` reads the array at the
   span's path at that moment: a freed block is `useAfterFree`, an index at
   or past the length `Err.span`.
3. **Printed forms.** `spanAt s i` prints `(s).p[i]` and `spanLen s` prints
   `(s).n`: the note's `s.p[i]` and `s.n` with the operand parenthesised, as
   every operand is, which is also what lets the parser tell them from a
   struct field `g.n` without types (it then refuses a non-span operand).
   The parser reads a lone `(e)` as `e`.
4. **The header** is the note's three definitions plus, under
   `#ifdef AMCC_SPAN_CHECK`, an asserting `amcc_span_sub` and a macro
   `amcc_span_of` asserting `off + len <= sizeof(a)` (the array is printed
   undecayed, so `sizeof` is `N`). `spanAt` is not checked (it prints no
   call). The parser accepts the header only verbatim, as one token, and
   only when the program uses spans.
5. **Agreement with C.** `CReading` lives in the exchange, so the argument is
   here as a small C17 model of a pointer into a byte array
   (`Codegen/SpanC.lean`: `CPtr.add` is 6.5.6p8, `CPtr.load` 6.5.3.2p4,
   decay 6.3.2.1p3, `s.p[i]` 6.5.2.1p2, by-value struct 6.5.2.2p4) with the
   helpers' bodies read in it; the model is the trusted part. Theorems:
   `spanOf_agrees`, `spanSub_agrees`, `spanAt_agrees`, `spanLen_agrees`
   (a span the semantics makes, narrows or reads is made, narrowed or read
   by C with defined pointer arithmetic and the same result), and
   `spanOf_check_agrees` (the `AMCC_SPAN_CHECK` assertion holds exactly when
   the semantics makes the span). Not done: tying this model to the
   exchange's `CReading` (do there, once the exchange takes the card).
6. **View.** The database view has no byte arrays, so the bytes come in as
   `VBytes s P bs` (the array at `P` holds `bs` in every memory holding `s`).
   `rep_spanAt` bridges a `Smallstr` field (`Gen.Smallstr.Rep`) at the
   memory level; a view-level `VBytes` for string fields and `Tary` of `u8`
   is for the first users (cards `smallstr-strptr`, `span-lib`).

## New theorems

- `CSubset/Span.lean`: `evalExpr_spanOf_ok`, `_spanLen_ok`, `_spanAt_ok`,
  `_spanSub_ok`; `spanOfLoc_ok/_oob/_inv`, `spanAtV_ok/_oob/_inv`,
  `spanSubV_ok/_oob/_inv`, `spanLenV_span`, `SpanIn` with
  `spanIn_of_spanOfLoc`, `spanIn_of_spanSubV`; frame: `spanAtV_frame`,
  `spanOfLoc_frame`, `spanAtV_congr`, `spanAtV_writePath_disjoint`,
  `Store.rootVal_isSome_writePath`; read-when-read: `spanAtV_write_elem`,
  `spanAtV_write_elem_ne` (with `Value.getPath_setPath_snoc`,
  `Store.readPath_writePath_snoc`); writes nothing: `assign_local_toMem`.
- `Logic/Frame.lean`: `StR.spanOfLoc`, `StR.spanAtV`.
- `Codegen/SpanC.lean`: as in decision 5.
- `View/Span.lean`: `veval_spanOf` (`_glob`, `_deref`, `_fld`),
  `veval_spanLen`, `veval_spanSub`, `veval_spanAt`, `rep_spanAt`.
- `View/SpanCount.lean`: `count_spec` (stepped with `vstep`/`veval_tac` and
  `vexr_forN`), `count_call`.

All on `propext`, `Classical.choice`, `Quot.sound` only; recorded by name
in `scripts/Statements.lean` (`spanSpecs`) so `statements.sh` checks their
axioms and fingerprints their statements.

## Existing theorems changed

None weakened; no statement changed. Each change is a new case in a proof
over an inductive that gained a constructor:

| theorem | change |
|---|---|
| `Amcc.Logic.Frame.StR.evalExpr` | four new cases (the span forms), via `StR.spanOfLoc`, `StR.spanAtV`; statement unchanged, so it now covers more programs |
| `CSubset.execAt_sound` (`SmallStep`) | `Value.span` arm in the `cond` case |
| `occupied_of_rowOk`, `toValue_ofValue`, `strct_of_rowOk` (`ArrayTableFind`) | `Value.span` arm |
| `zw_eval`, `zeroAtF_chain` (`ZeroProof`), `copyAtF_chain` (`TaryC`), `zeroAtF_chainFrom` (`TaryGrow`) | `.ptr .span` and `.span` arms (`zw`, `zeroAtF`, `copyAtF` gained a `.span => []` case) |
| `toNat_decU64` (`View/Laws`) | `span` in the trivial arm |
| `ty_eq_of_beq`, `ty_beq_rfl`, `LawfulBEq ValTy` (`Wf`) | `span` cases |

Definitions that gained a case: `Wf.Ty.allStructs/layoutDeps/sizesOk/hasPtr`,
`Wf.isValTy`, `Wf.inferExpr`, `Wf.addrChecks`, `zeroOfTy`, `Gen.exprMentions`,
`Print.declare/expr/usesUn/usesBin`, and the parser. Programs without spans
print byte for byte as before (`#guard` in `ParseChecks`).

## Gates

| gate | result |
|---|---|
| `lake build` (full) | pass, 223 jobs (+ `lake build amcc`, 249) |
| `schema-proofs.sh --random 1 2 3` | pass, 1 min 36 s: library 537 theorems, many 97, pool 7, round1 308, shop 212, smallstr_ops 55, wide 443, rnd1 120, rnd2 93, rnd3 231, standard axioms; covered counts as before (round1 23, wide 44 not covered; `smallstr.ssim`, `upptr.ssim` not accepted, "no root ctype", as before) |
| `fuzz.sh scripts/ssim/many.ssim 2000 1 2` | pass: 3098 and 3072 operations, 28/28 functions |
| `span-fuzz.sh 2000 1 2 3` | pass, with and without `-DAMCC_SPAN_CHECK`: 1276/1279/1248 calls agree, 724/721/752 out of bounds (`Err.span`) counted and not run |
| `statements.sh --update` | pass, 15 min: 5076 theorems checked, 0 non-standard axioms; `docs/STATEMENTS.txt` gains the 26 span statements (`spanSpecs`), no existing statement changed |

## What remains

- Tie `Codegen/SpanC.lean`'s model to the exchange's `CReading` (exchange
  side, not touched here).
- View-level `VBytes` for a `Smallstr` field and a `Tary` of `u8` from the
  view's own state (the first users' cards).
- A better `Wf` message for a span in a storage position (today the
  existing "bad array size").
- `scripts/fuzz.sh` itself draws no span operations: generated schemas emit
  no spans yet; `span-fuzz.sh` covers the forms until `smallstr-strptr`
  emits them.
