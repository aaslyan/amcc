# Report: tier5-triage (every tier-5 row decided; `Bitset` and `Pmask` ported)

Card: `docs/port/cards/tier5-triage.md`. Branch `port/tier5-triage` (from
`main` `dc12862`). 2026-11-07.

## Outcome

The 188 tier-5 rows that were `todo`:

| decision | rows | what |
|---|---|---|
| proved, ported here | 19 | `Bitset` over one integer word (16: every function `amc` emits for a `Val` bit set but `qFind`), `Pmask` (3) |
| proved, by an existing AMCC function | 7 | `Ctype.Read`, `Field2.ReadStrptrMaybe` (`ssim-read`); `Ctype.XrefMaybe` (`Xref.xrefMaybe_spec`); `Field.Cascdel` (`cascdel`); `Pool.Alloc`, `AllocMaybe`, `Delete` (`Tpool`, `Lary`, `Delete.delete_spec`) |
| excluded | 97 | reason per row below |
| follow-up card (`todo`) | 65 | 13 cards, below |

(The two tier-5 rows already `proved`, `Ctype.Print` and
`Ctype.ReadFieldMaybe`, are unchanged.)

Theorems (`Amcc/Gen/BitsetProof.lean`): `Bitset.n_spec`, `nbits_spec`,
`qGetBit_spec`, `getBit_spec`, `qSetBit_spec`, `setBit_spec`,
`qClearBit_spec`, `clearBit_spec`, `qSetBitVal_spec`, `qOrBitVal_spec`,
`bitsEmptyQ_spec`, `clearBitsAll_spec`, `orBits_spec`, `clearBits_spec`,
`sum1s_spec`, `sup_spec`, `word_writes`; laws `getN_setN`, `getN_clrN`,
`getN_putN`, `getN_orvN`, `cnt_le`, `supN_above`, `supN_top`, `setN_lt`,
`clrN_lt`, `putN_lt`, `orvN_lt`; `Pmask.presentQ_spec`, `setPresent_spec`,
`getBit_spec`. All in `scripts/Statements.lean`'s `tier5TriageSpecs`.

## Stages and commits

| stage | commit | what |
|---|---|---|
| S1, S2 | `tier5-triage (S1): …` | `Dmmeta` (tags `fbitset`, `pmaskfld`, payloads, `fits`, `checkRecord`, `bitsetQ`, `pmaskMembers`), `Ssim/Schema` heads, `Gen/Bitset.lean`, `Gen/Schema.lean` (`indexedFields` takes a bit-set `Val`; `bitsetOf`, `pmaskName`, `emitField .Val`), `scripts/ssim/tier5_triage.ssim` |
| S3–S5 | `tier5-triage (S4-S5): …` | `Gen/BitsetProof.lean`; `Statements.lean` (`bitsetOps`, `bitsetSpecs`, `bitsetSection`, the member lookups, `pmaskFns` in the coverage list, the decls `bs_`/`pm_`/`pms_`); `Core.lean`; `scripts/Statements.lean` |
| S6 | `tier5-triage (S6): …` and the last | catalog, `docs/API.md`, `docs/DIVERGENCE.md` §4.27, checker tests in `Ssim/Checks.lean` (and `filter_print:Y` moved into `checkRecord`, where it is reached), `scripts/randschema.py`, card, this report |

Gates run (the light ones the batch asked for): `lake build` (full, after
each `Dmmeta` change); `scripts/schema-proofs.sh` on
`scripts/ssim/tier5_triage.ssim` alone (a copy of the script with the loop
restricted): 282 theorems, standard axioms, 126 functions covered, 0 not
covered; `scripts/fuzz.sh scripts/ssim/tier5_triage.ssim 2000 1`: OK, 4179
operations kept, 125/126 functions called. `scripts/randschema.py` now
draws a one-word bit set (half the seeds) and a `u64` presence mask (two
in five): checked here only as far as acceptance and a `-Werror` compile of
the C for seeds 1–12 (four of them draw the records); the Lean of random
schemas is the batch's `--random` run. Not run, as asked: `--random`,
the other schemas, `statements.sh`, `FAULT`. `docs/STATEMENTS.txt` is not
edited; the new statements are additions only.

## Decisions

1. **One word first.** `amc`'s `Bitset` is a set of functions over a
   field's words (`qFind`, `N`); the single-value form (`Val` of `u8`,
   `u32`, `u64`) is the one that needs no array reasoning, so it is the one
   ported. The array forms (`algo_lib.Bitset` is a `Tary`, `algo.Charset` an
   `Inlary`) are card `bitset-ary`. The catalog's 16 `Bitset` rows are
   `proved` for the word form, with the comment saying so.
2. **A bit-set `Val` is an indexed field.** `indexedFields` admits a `Val`
   with `fbitset` or `pmaskfld`, and every dispatch on `.Val` (emitter,
   `proved`, `sectionOf`, `emitTerm`, the decls, the imports) means a bit
   set, since no other `Val` reaches them. Schemas without the records are
   untouched (the five checked-in schemas generate the same files).
3. **No `<<` and no `~`.** `1 << s` is `2^(W-1) >> ((W-1) - s)`, the shift
   count below `W` because `s` is masked; `~x` is `(2^W - 1) ^ x`. The model
   is on `Nat` (`testBit`); the evaluation goes through `toNat` per width,
   new lemmas `bxor_ofN`, `sub_ofN`, `shr_ofN`, `eq_ofN`, `ne_ofN` beside
   `Bitfld`'s.
4. **`Sum1s` and `Sup` loop over the bits** (`forN _i < W`), proved by
   induction over `forLoop` with the frame as an invariant (`sum_loop`,
   `sup_loop`), not by `algo::u64_Count1s`/`BitScanReverse`, which are
   library calls.
5. **Presence-mask members are named after the member**, as `amc`'s
   (`<O>_<m>_PresentQ`), so they do not match the mask's `ctx.fn`; their
   lookups use the member's context `Pm.c`, and the coverage list finds them
   through `pmaskFns`. Members are `amc`'s default rule; the explicit
   `pmaskfld_member` table is not read.
6. **Exclusions are only what C cannot or should not hold**: C++ syntax
   (operators, constructors, conversions, references), the process (`Exec`,
   `main`, the main loop, `Step`'s clock), I/O, allocator internals (AMCC's
   rows come from the verified runtime, §4.7), threads, function pointers,
   floating point, the regex engine (a library), user-written hooks,
   reflection, and `Ctype.Unref` (an empty tfunc). Everything else that is
   ordinary C is a follow-up card, even where it is large (`ctype-codec`).

## Divergences (`docs/DIVERGENCE.md` §4.27)

- Shifts and complements as above; `Sum1s`/`Sup` as loops.
- `N`, `Nbits`, `Present_GetBit` take no parent and return `u32`; `Sup`
  returns `u32` (`amc`: `int`, `int`, `int`, `i32`).
- No `Bitset.qFind`; no array forms; no `u16`/`u128` word.
- `Pmask`: no `pmaskfld_member`; `filter_print:Y` rejected; a member's
  `Set` and reader do not mark the mask (AMCC's `Val` has no `Set`).

## Follow-up cards

| card | rows | what it needs |
|---|---|---|
| `bitset-ary` | `Bitset.ExpandBits`, `AllocBit`, `bitcurs` (and the 16 for arrays) | the bit set over a fixed `Inlary` of scalars and a `Tary` of words: reading and writing `parent->f[i]` at a computed index (an element-path read/write lemma for scalar arrays, which AMCC lacks), loops over `N` words for `BitsEmptyQ`/`ClearBitsAll`/`OrBits`/`ClearBits`/`Sum1s`/`Sup`, `ExpandBits` through `Tary.Alloc`, and a cursor (card `cursors`'s shape) over the set bits |
| `ctype-cmp` | `Ctype.Cmp`, `Eq`, `Lt`, `Hash`, `Min`, `Max`, `Update`, `UpdateMax`, `UpdateMin`; `Cmp.Cmp`, `Lt`, `Nextchar` | `dmmeta.ccmp`/`chash`: field-by-field comparison and hash of a ctype (composite keys, the guide's tier-2 note), a lexicographic order law, and `Nextchar`'s version-string order |
| `sort` | `Sort.*` (10) | `dmmeta.fsort` on a `Tary`/`Inlary`: in-place insertion, heap and quick sort by a key, `SortedQ`; the model is a permutation that is sorted (needs a `Perm` on lists, no Mathlib) |
| `fconst` | `Fconst.*` (7) | `dmmeta.fconst`: constants printed as C (`#define` or `static const`, a printer addition), `GetEnum`/`SetEnum` as the field, `ToCstr` into a span, `SetStrptrMaybe` by span compares (`span_eq` exists), `Print` via the ssim printer |
| `fdec` | `Dec.GetInt`, `GetScale`, `Print`, `ReadStrptrMaybe` | `dmmeta.fdec`: `10^nplace` as a constant, signed integer part (CSubset's two's-complement words, `slt`), decimal text read and printed (`SsimLib`'s digit loops are the base) |
| `numstr` | `Numstr.*` (5) | `dmmeta.numstr`: a number kept as a `Smallstr` in base `b`; parse with overflow flag (`Getnum`), print (`SetnumMaybe`); depends on `smallstr` |
| `substr` | `Substr.Get`, `Get2`, `Field.Concat` | `dmmeta.substr`: `algo::Pathcomp` (split a string at a separator from the left/right) over spans, read into the field's type; `Concat` builds the source from the parts |
| `ssim-load` | `Global.InsertStrptrMaybe`, `Io.LoadStatic`, `Pool.InsertMaybe`, `UpdateMaybe` | a ssim line dispatched by its type tag to the table's `InsertMaybe` (after `ssim-read`): `Alloc`, copy the parsed row, `XrefMaybe`; `UpdateMaybe` finds by key first; static tuples are a list of lines |
| `msgs` | `Opt.*` (4), `Ctype.GetMsgLength`, `GetMsgMemptr` | `lenfld`/`typefld` (length-framed messages): the length field, a message as a span, the optional tail reached by the length |
| `ctype-codec` | `Ctype.FixEncode`, `FastEncode`, `FastDecode`, `KafkaEncode`, `KafkaDecode` | wire encoders over byte spans: FIX tag=value first (the FIX gateway's need), FAST and Kafka varints after |
| `alias` | `Alias.Get`, `Set`, `ReadStrptrMaybe` | `dmmeta.falias`: a second name for a field; `Get`/`Set` read and write the source (as `Bitfld` over the whole width), the reader is the source's |
| `delptr` | `Delptr.Access`, `Delete` | a row owned through a pointer: `Access` allocates on first use (`Tpool.AllocMaybe`'s shape), `Delete` frees and clears |
| `dflt` | `Ctype.Init` | (existing card, from `tier3-small`) every field's `dflt` written by `Init` |

## Every tier-5 row

| reftype | function | corpus | decision | card | reason / what |
|---|---|---|---|---|---|
| `Global` | `Init` | 59 | excluded | `tier5-triage` | the root is a zero-initialised global; every generated field's Init is its zero (Tpool.Init, Ptr.Init: tier3-small) |
| `Global` | `InitReflection` | 59 | excluded | `tier5-triage` | reflection (registering tables with algo_lib by name) |
| `Global` | `InsertStrptrMaybe` | 59 | follow-up | `ssim-load` | one ssim tuple dispatched by its type tag to its table's InsertMaybe (pure; after ssim-read) |
| `Global` | `LoadSsimfileMaybe` | 59 | excluded | `tier5-triage` | file and directory I/O |
| `Global` | `LoadTuplesFd` | 59 | excluded | `tier5-triage` | file and directory I/O |
| `Global` | `LoadTuplesFile` | 59 | excluded | `tier5-triage` | file and directory I/O |
| `Global` | `LoadTuplesMaybe` | 59 | excluded | `tier5-triage` | file and directory I/O |
| `Global` | `Main` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `MainLoop` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `ReadArgv` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `SaveTuples` | 59 | excluded | `tier5-triage` | file and directory I/O |
| `Global` | `Step` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `Steps` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `WinMain` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `Global` | `main` | 59 | excluded | `tier5-triage` | process entry, algo_lib main loop, argv |
| `RegxSql` | `Init` | 52 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `RegxSql` | `Print` | 52 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `RegxSql` | `ReadStrptrMaybe` | 52 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `Hook` | `Call` | 21 | excluded | `tier5-triage` | function pointers; CSubset has none |
| `Hook` | `Set0` | 21 | excluded | `tier5-triage` | function pointers; CSubset has none |
| `Hook` | `Set1` | 21 | excluded | `tier5-triage` | function pointers; CSubset has none |
| `Hook` | `Set2` | 21 | excluded | `tier5-triage` | function pointers; CSubset has none |
| `Exec` | `Exec` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `ExecX` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Execv` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Init` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Kill` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Start` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `StartRead` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `ToArgv` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `ToCmdline` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Uninit` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Exec` | `Wait` | 6 | excluded | `tier5-triage` | subprocess control (fork/exec/wait), exceptions |
| `Opt` | `Get` | 6 | follow-up | `msgs` | optional tail of a length-framed message: needs lenfld |
| `Opt` | `Getary` | 6 | follow-up | `msgs` | optional tail of a length-framed message: needs lenfld |
| `Opt` | `Print` | 6 | follow-up | `msgs` | optional tail of a length-framed message: needs lenfld |
| `Opt` | `ReadStrptrMaybe` | 6 | follow-up | `msgs` | optional tail of a length-framed message: needs lenfld |
| `Alias` | `Get` | 4 | follow-up | `alias` | a second name for a field: Get/Set read and write the source (a Bitfld of the whole width) |
| `Alias` | `ReadStrptrMaybe` | 4 | follow-up | `alias` | the source field's reader under the alias's name |
| `Alias` | `Set` | 4 | follow-up | `alias` | a second name for a field: Get/Set read and write the source (a Bitfld of the whole width) |
| `Delptr` | `Access` | 3 | follow-up | `delptr` | a row owned through a pointer, allocated on first Access |
| `Delptr` | `Delete` | 3 | follow-up | `delptr` | a row owned through a pointer, allocated on first Access |
| `Delptr` | `Init` | 3 | excluded | `tier5-triage` | sets the pointer to NULL: a new row is zero |
| `Delptr` | `Uninit` | 3 | excluded | `tier5-triage` | C++ destructor chain (the owner's Uninit) |
| `Regx` | `Init` | 3 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `Regx` | `Print` | 3 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `Regx` | `ReadStrptrMaybe` | 3 | excluded | `tier5-triage` | regular-expression engine (algo_lib Regx): a library, not generated code |
| `Malloc` | `AllocMem` | 2 | excluded | `tier5-triage` | allocator internals; AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `Malloc` | `FreeMem` | 2 | excluded | `tier5-triage` | allocator internals; AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `Malloc` | `ReallocMem` | 2 | excluded | `tier5-triage` | allocator internals; AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `Sbrk` | `AllocMem` | 1 | excluded | `tier5-triage` | allocator internals (sbrk); AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `Sbrk` | `FreeMem` | 1 | excluded | `tier5-triage` | allocator internals (sbrk); AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `Sbrk` | `Init` | 1 | excluded | `tier5-triage` | allocator internals (sbrk); AMCC allocates from the verified runtime (DIVERGENCE 4.7) |
| `ZSListMT` | `DestructiveFirst` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `ZSListMT` | `InLlistQ` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `ZSListMT` | `Init` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `ZSListMT` | `Insert` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `ZSListMT` | `Remove` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `ZSListMT` | `RemoveFirst` | 1 | excluded | `tier5-triage` | multi-threaded list (atomics); CSubset has no threads or atomics |
| `Bitset` | `AllocBit` | 0 | follow-up | `bitset-ary` | emitted only for a growable (Tary, counted Inlary) bit set |
| `Bitset` | `BitsEmptyQ` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `ClearBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `ClearBits` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `ClearBitsAll` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `ExpandBits` | 0 | follow-up | `bitset-ary` | emitted only for a growable (Tary, counted Inlary) bit set |
| `Bitset` | `GetBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `N` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `NBits` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `OrBits` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `SetBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `Sum1s` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `Sup` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `bitcurs` | 0 | follow-up | `bitset-ary` | cursor over the set bits (u64_BitScanForward) |
| `Bitset` | `qClearBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `qFind` | 0 | excluded | `tier5-triage` | Val form: a C++ reference to the word, which is the field itself; array forms use the array's qFind |
| `Bitset` | `qGetBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `qOrBitVal` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `qSetBit` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Bitset` | `qSetBitVal` | 0 | proved | `tier5-triage` | one integer word (Val u8/u32/u64, dmmeta.fbitset); Tary/Inlary words: card bitset-ary |
| `Blkpool` | `AllocMem` | 0 | excluded | `tier5-triage` | allocator internals; AMCC allocates each row from the verified runtime (DIVERGENCE 4.7) |
| `Blkpool` | `FreeMem` | 0 | excluded | `tier5-triage` | allocator internals; AMCC allocates each row from the verified runtime (DIVERGENCE 4.7) |
| `Blkpool` | `Init` | 0 | excluded | `tier5-triage` | allocator internals; AMCC allocates each row from the verified runtime (DIVERGENCE 4.7) |
| `Blkpool` | `ReserveBuffers` | 0 | excluded | `tier5-triage` | allocator internals; AMCC allocates each row from the verified runtime (DIVERGENCE 4.7) |
| `Blkpool` | `SetBufferSize` | 0 | excluded | `tier5-triage` | allocator internals; AMCC allocates each row from the verified runtime (DIVERGENCE 4.7) |
| `Cmp` | `Cmp` | 0 | follow-up | `ctype-cmp` | field comparison for dmmeta.ccmp (Nextchar: version-string order) |
| `Cmp` | `Lt` | 0 | follow-up | `ctype-cmp` | field comparison for dmmeta.ccmp (Nextchar: version-string order) |
| `Cmp` | `Nextchar` | 0 | follow-up | `ctype-cmp` | field comparison for dmmeta.ccmp (Nextchar: version-string order) |
| `Cppfunc` | `Get` | 0 | excluded | `tier5-triage` | the field is a C++ expression (dmmeta.cppfunc) |
| `Cppfunc` | `Init` | 0 | excluded | `tier5-triage` | the field is a C++ expression (dmmeta.cppfunc) |
| `Cppfunc` | `Set` | 0 | excluded | `tier5-triage` | the field is a C++ expression (dmmeta.cppfunc) |
| `Ctype` | `AssignOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `Cmp` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `Eq` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `EqEnum` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `EqOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `EqOpAryptr` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `FastDecode` | 0 | follow-up | `ctype-codec` | wire encoders and decoders (FAST, FIX tag=value, Kafka) over byte spans |
| `Ctype` | `FastEncode` | 0 | follow-up | `ctype-codec` | wire encoders and decoders (FAST, FIX tag=value, Kafka) over byte spans |
| `Ctype` | `FixEncode` | 0 | follow-up | `ctype-codec` | wire encoders and decoders (FAST, FIX tag=value, Kafka) over byte spans |
| `Ctype` | `GeOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `GetAnon` | 0 | excluded | `tier5-triage` | command lines (argv positional fields, subprocess command lines) |
| `Ctype` | `GetMsgLength` | 0 | follow-up | `msgs` | length-framed messages: needs lenfld |
| `Ctype` | `GetMsgMemptr` | 0 | follow-up | `msgs` | length-framed messages: needs lenfld |
| `Ctype` | `GtOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `Hash` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `Init` | 0 | follow-up | `dflt` | writes each field's dflt; AMCC reads no dflt yet (as Val.Init, Bitfld.Init) |
| `Ctype` | `KafkaDecode` | 0 | follow-up | `ctype-codec` | wire encoders and decoders (FAST, FIX tag=value, Kafka) over byte spans |
| `Ctype` | `KafkaEncode` | 0 | follow-up | `ctype-codec` | wire encoders and decoders (FAST, FIX tag=value, Kafka) over byte spans |
| `Ctype` | `LeOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `Lt` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `LtOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `Max` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `Min` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `NArgs` | 0 | excluded | `tier5-triage` | command lines (argv positional fields, subprocess command lines) |
| `Ctype` | `NeOp` | 0 | excluded | `tier5-triage` | C++ operator; C has none (the comparisons are card ctype-cmp) |
| `Ctype` | `Read` | 0 | proved | `ssim-read` | GenRead for cfmt read:Y is C_ReadStrptrMaybe: SsimProof.readStrptr_spec (printfmt:Tuple) |
| `Ctype` | `ToCmdline` | 0 | excluded | `tier5-triage` | command lines (argv positional fields, subprocess command lines) |
| `Ctype` | `Uninit` | 0 | excluded | `tier5-triage` | C++ destructor |
| `Ctype` | `Unref` | 0 | excluded | `tier5-triage` | amc's tfunc is empty: emits nothing |
| `Ctype` | `Update` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `UpdateMax` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `UpdateMin` | 0 | follow-up | `ctype-cmp` | field-by-field comparison and hash of a ctype (dmmeta.ccmp, chash): composite keys |
| `Ctype` | `XrefMaybe` | 0 | proved | `Xref.xrefMaybe_spec` | <elem>_XrefMaybe over every index of the element (XrefProof); Unxref: Xref.unxref_spec |
| `Ctype2` | `CopyCtor` | 0 | excluded | `tier5-triage` | C++ constructors and destructor |
| `Ctype2` | `Ctor` | 0 | excluded | `tier5-triage` | C++ constructors and destructor |
| `Ctype2` | `Dtor` | 0 | excluded | `tier5-triage` | C++ constructors and destructor |
| `Ctype2` | `EnumCtor` | 0 | excluded | `tier5-triage` | C++ constructors and destructor |
| `Ctype2` | `FieldwiseCtor` | 0 | excluded | `tier5-triage` | C++ constructors and destructor |
| `Dec` | `GetDouble` | 0 | excluded | `tier5-triage` | floating point (double); CSubset has none |
| `Dec` | `GetInt` | 0 | follow-up | `fdec` | fixed-point decimal: the scale, the integer part, decimal text in and out (signed: i32/i64) |
| `Dec` | `GetScale` | 0 | follow-up | `fdec` | fixed-point decimal: the scale, the integer part, decimal text in and out (signed: i32/i64) |
| `Dec` | `Print` | 0 | follow-up | `fdec` | fixed-point decimal: the scale, the integer part, decimal text in and out (signed: i32/i64) |
| `Dec` | `ReadStrptrMaybe` | 0 | follow-up | `fdec` | fixed-point decimal: the scale, the integer part, decimal text in and out (signed: i32/i64) |
| `Dec` | `SetDoubleMaybe` | 0 | excluded | `tier5-triage` | floating point (double); CSubset has none |
| `Dec` | `qSetDouble` | 0 | excluded | `tier5-triage` | floating point (double); CSubset has none |
| `Fcast` | `Cast` | 0 | excluded | `tier5-triage` | C++ conversion operator |
| `Fconst` | `GetEnum` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `Print` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `ReadStrptrMaybe` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `SetEnum` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `SetStrptr` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `SetStrptrMaybe` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Fconst` | `ToCstr` | 0 | follow-up | `fconst` | named constants of a field: C constants, the name of a value, a value from its name |
| `Field` | `Cascdel` | 0 | proved | `cascdel` | declares the field's Cascdel; its body is the reftype's: Cascdel.llist_after, ptrary_after, thash_after, ptr_after |
| `Field` | `Cleanup` | 0 | excluded | `tier5-triage` | declaration of a user-written hook |
| `Field` | `Concat` | 0 | follow-up | `substr` | the source field built from its substr parts |
| `Field` | `Userinit` | 0 | excluded | `tier5-triage` | declaration of a user-written hook |
| `Field2` | `ReadStrptrMaybe` | 0 | proved | `ssim-read` | C_f_ReadStrptrMaybe per readable field: SsimProof.readField_spec |
| `Io` | `Input` | 0 | excluded | `tier5-triage` | user-written per-record hook, called under try/catch |
| `Io` | `InputMaybe` | 0 | excluded | `tier5-triage` | user-written per-record hook, called under try/catch |
| `Io` | `LoadStatic` | 0 | follow-up | `ssim-load` | static tuples inserted at start-up through InsertStrptrMaybe |
| `Io` | `SaveSsimfile` | 0 | excluded | `tier5-triage` | file I/O |
| `Ns` | `StaticCheck` | 0 | excluded | `tier5-triage` | C++ static_assert of sizes and offsets; AMCC's layout is checked in Lean |
| `Numstr` | `ForAllStrings` | 0 | follow-up | `numstr` | a number held as a Smallstr in base b (after smallstr) |
| `Numstr` | `Geti64` | 0 | follow-up | `numstr` | a number held as a Smallstr in base b (after smallstr) |
| `Numstr` | `Getnum` | 0 | follow-up | `numstr` | a number held as a Smallstr in base b (after smallstr) |
| `Numstr` | `GetnumDflt` | 0 | follow-up | `numstr` | a number held as a Smallstr in base b (after smallstr) |
| `Numstr` | `SetnumMaybe` | 0 | follow-up | `numstr` | a number held as a Smallstr in base b (after smallstr) |
| `Pmask` | `GetBit` | 0 | proved | `tier5-triage` | dmmeta.pmaskfld on an integer Val; members by amc's default rule; filter_print:Y rejected |
| `Pmask` | `PresentQ` | 0 | proved | `tier5-triage` | dmmeta.pmaskfld on an integer Val; members by amc's default rule; filter_print:Y rejected |
| `Pmask` | `SetPresent` | 0 | proved | `tier5-triage` | dmmeta.pmaskfld on an integer Val; members by amc's default rule; filter_print:Y rejected |
| `Pool` | `Alloc` | 0 | proved | `Tpool.allocMaybe_*, Lary.allocMaybe_spec, Delete.delete_spec` | the pool tclass's functions, proved per pool (Tpool, Lary, counted Inlary) |
| `Pool` | `AllocExtra` | 0 | excluded | `tier5-triage` | extra bytes past the row for a Varlen tail; AMCC's tail is inline with a fixed capacity (card varlen) |
| `Pool` | `AllocExtraMaybe` | 0 | excluded | `tier5-triage` | extra bytes past the row for a Varlen tail; AMCC's tail is inline with a fixed capacity (card varlen) |
| `Pool` | `AllocMaybe` | 0 | proved | `Tpool.allocMaybe_*, Lary.allocMaybe_spec, Delete.delete_spec` | the pool tclass's functions, proved per pool (Tpool, Lary, counted Inlary) |
| `Pool` | `AllocVarlen` | 0 | excluded | `tier5-triage` | extra bytes past the row for a Varlen tail; AMCC's tail is inline with a fixed capacity (card varlen) |
| `Pool` | `AllocVarlenMaybe` | 0 | excluded | `tier5-triage` | extra bytes past the row for a Varlen tail; AMCC's tail is inline with a fixed capacity (card varlen) |
| `Pool` | `Delete` | 0 | proved | `Tpool.allocMaybe_*, Lary.allocMaybe_spec, Delete.delete_spec` | the pool tclass's functions, proved per pool (Tpool, Lary, counted Inlary) |
| `Pool` | `InsertMaybe` | 0 | follow-up | `ssim-load` | a row from a value struct: Alloc, copy, XrefMaybe (UpdateMaybe: find by key first) |
| `Pool` | `UpdateMaybe` | 0 | follow-up | `ssim-load` | a row from a value struct: Alloc, copy, XrefMaybe (UpdateMaybe: find by key first) |
| `Sort` | `HeapSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `InsertionSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `IntHeapSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `IntInsertionSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `IntQuickSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `Lt` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `QuickSort` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `Rotleft` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `SortedQ` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Sort` | `Swap` | 0 | follow-up | `sort` | in-place sort of an array by dmmeta.fsort (Lt, Swap, Rotleft: its helpers) |
| `Step` | `Call` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Step` | `FirstChanged` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Step` | `Init` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Step` | `SetDelay` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Step` | `Step` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Step` | `UpdateCycles` | 0 | excluded | `tier5-triage` | scheduler steps on algo_lib's main loop and clock (cpu cycles) |
| `Substr` | `Get` | 0 | follow-up | `substr` | a part of a string field split at a separator (algo::Pathcomp) |
| `Substr` | `Get2` | 0 | follow-up | `substr` | a part of a string field split at a separator (algo::Pathcomp) |
