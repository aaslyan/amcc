# Report: cursors (`Reset`, `ValidQ`, `Next`, `Access` for every index)

Card: `docs/port/cards/cursors.md`. Branch `port/cursors` (from `main`
`99912ff`). 2026-11-07.

## Outcome

| catalog row | status |
|---|---|
| `Llist.curs`, `Llist.delcurs` | proved (`CursL`) |
| `Thash.curs` (chained, any key, either uniqueness) | proved (`CursT`, over `ThashC.G`) |
| `Ptrary.curs` (both forms), `Lary.curs`, `Tary.curs`, `Inlary.curs` (fixed and counted), `Bheap.unordcurs` | proved (`CursA` once, `CursAI` per reftype) |
| `Ptrary.oncecurs` | excluded: `Reset` empties the array while the unvisited rows keep their flags; no `Rep` holds during the walk, and an insert in the body overwrites slots the walk still reads |
| `Bheap.curs` (sorted) | excluded: the cursor owns a copy of the heap freed by its destructor; AMCC runs none. Key order is `First`/`RemoveFirst` |

Nothing is left `todo` on this card. Not in the catalog: no cursor for the
open hash (`Ohash`).

## The specification

A cursor stands for the rest of its walk, a list: `Reset` makes it the whole
view (`Thash`: `chs.flatten`, a permutation of the set), `ValidQ` returns
whether it is non-empty, `Access` its head, `Next` drops the head. Each
writing function states its writes as `CW cp fs m m'` (only the cursor's
fields changed); `…keeps` give the structure back after them when the
cursor is apart from what the structure reads. So a client's loop
`for (Reset; ValidQ; Next) Access` visits each element of the view once, in
order.

- arrays: `ACur m cp o v rest` (owner, index `i ≤ |v|`, `rest = v.drop i`);
  the generic theorems take `N`'s and `qFind`'s answers as hypotheses, and the
  instances plug in each reftype's existing `n_spec`/`qFind_spec`.
- `Llist.curs`: `LCur` (`rest` a suffix of the list, `row` its head), from
  `rep_first` and `rep_next`.
- `Llist.delcurs`: `DCur` (`rest = x :: r`, `r` a suffix of the list now,
  `x ∉ r`, `next = r`'s head). `dcur_erase`: after the body removes `x`, the
  cursor stands for the same rest on `v.erase x`, and `dNext_spec` goes on
  from `next`. That is `amc`'s promise.
- `Thash.curs`: `TCur` (the chains, a bucket, a non-empty suffix of its chain
  then the later chains); `Scan(i)` is proved by a `forW` invariant
  (`FirstFrom`: the first non-empty bucket from `i`, or `nb`).

## Stages and commits

| stage | commit | what |
|---|---|---|
| S0 | `011d624` | card |
| S1–S2 | `bb1943e` | `Gen/Curs.lean` (emitter), `Schema.cursEmit`, `Statements.cursTerm`, the fuzzer's `walk`, `scripts/ssim/cursors.ssim` |
| S3–S4 arrays, `Llist` | `ca5a5f4` | `CursA`, `CursAI`, `CursL`; the list cursor reads before it writes |
| S3–S4 `Thash` | `6a532f9` | `CursT`; the hash cursor keeps its bucket, `Scan` reads only |
| S5–S6 | this commit | statement sections per field, regenerated schemas, `scripts/Statements.lean`, API, DIVERGENCE §4.22, catalog, report |

## Decisions

1. **Read before write.** Every cursor function reads the structure first
   and writes the cursor last (the emitter was reordered for `delcurs` and
   `Thash` after a first draft read a row's link after writing the cursor).
   Then no call's result depends on where the cursor lives; only the frame
   between calls does, which `CW` and `…keeps` state.
2. **Arrays call `N` and `qFind`**, keeping the owner, instead of copying
   `elems` and `n` at `Reset` (`amc`'s `Ptrary`, `Tary`, `Bheap`): one generic
   proof over the readers' specifications, five instances. `Bheap` gets
   `qFind` (`Ptrary.qFindDef`), internal.
3. **`Thash`: current bucket and row**, and an internal `Scan(i)` returning
   the bucket index; `amc`'s `T **prow` has no CSubset form.
4. **`delcurs` for every `Llist`** (an unused function costs nothing).

## Divergences

`docs/DIVERGENCE.md` §4.22.

## Shared files touched (each a small append, tagged `cursors`)

- `Amcc/Gen/Schema.lean`: import; `cursEmit`; the cursor structs appended to
  the program's structs and their functions after `GetOrCreate`.
- `Amcc/Gen/Statements.lean`: `cursFuns`, `cursOps`, `withCurs`,
  `cursSection`, `cursTerm`; `sectionOf` appends the cursor section; the
  program text and the coverage take the cursor functions; two imports.
- `Amcc/Gen/Fuzz.lean`: `Op.walk`, `walkLoop`, `cursorsOf`, `cursFun`, the
  driver's `walk` case and `ptr_h`.
- `scripts/Statements.lean`: `cursorsSpecs`, one `isSpec` arm.
- `Amcc.lean`: three imports. `docs/API.md` (a section), `docs/DIVERGENCE.md`
  (§4.22), `docs/port/catalog.tsv`.
- `scripts/randschema.py`: unchanged (every drawn index gets cursors).

## Gates

Run locally on the final tree, 2026-11-07.

| gate | result |
|---|---|
| `lake build` | pass (282 jobs) |
| `scripts/statements.sh` | additions only: 697 lines added to `docs/STATEMENTS.txt`, 0 removed or changed (51 new call specifications, all from this card); 6788 theorems, standard axioms |
| `scripts/schema-proofs.sh --random 1 2 3 4 5` | every accepted schema OK; `cursors`: 547 theorems, 212 functions covered, 0 not covered; random seeds 1–5 OK, 0 not covered; `round1` (23) and `wide` (44) not covered, the same counts as on `main` (`Atree`) |
| `scripts/smoke.sh` | pass |
| `scripts/fuzz.sh scripts/ssim/cursors.ssim 4000 1 2 3` | OK, about 4800 operations per seed, about 125 walks per seed, up to 119 rows long, every walk agreeing with the semantics |
| same with `FAULT=7` | OK (seeds 2 and 3 end in an allowed trap) |
| `fuzz.sh round1 3000 1 2` | OK (the regenerated schema) |
