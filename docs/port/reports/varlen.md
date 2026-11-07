# Report: varlen (the variable-length tail, `Varlen`)

Card: `docs/port/cards/varlen.md`. Branch `port/varlen`. 2026-11-07.

## Outcome

| catalog row | status |
|---|---|
| `Varlen.Init`, `.N`, `.Addr`, `.Getary`, `.ReadStrptrMaybe` (`u8`/`char` tails) | proved |
| `Varlen.curs` | excluded: a loop over `Getary`'s span does the walk; CSubset has no reference results or pointer arithmetic |
| `Varlen.Print` | todo, card `varlen-ssim` (the row printer's proof covers a closed set of field kinds) |

Emitted (`Templates/Varlen.lean`): the owner gains `uint8_t f[K]` and
`uint32_t n_f`; `initDef`, `sizeDef`, `addrDef` (`&row->f[0]`), `getaryDef`
(`amcc_span_of(row->f, 0, n_f)`), `readStrptrDef` (refuse past `K`, else a
forward `forN` copy from `spanAt`, then the count). `K` is the field's
`dmmeta.inlary` `max`, else 1024. Rejected: other element types, an illegal
capacity, a non-`Varlen` field after a `Varlen` (`amc.varlen_last`).

Proved (`Gen/VarlenProof.lean`, namespace `Amcc.Gen.Varlen`): `init_spec`,
`init_rep`, `init_writes`, `n_spec`, `addr_spec`, `getary_spec`,
`getary_rep`, `readStrptr_spec`; laws `n_init`, `readStrptr_getary`,
`rep_length_le`; requirement properties `readStrptr_ok`, `readStrptr_long`,
`readStrptr_src`, `readStrptr_self`. Internal: `readStrptr_core` (the loop,
`ex_forN_inv`, invariant "the array is `cpy bs sb 0 i`", `Smallstr`'s
lemmas reused), `src_cases`/`src_read`/`src_spanAt` for a `u32` count,
`rep_bound`, `rep_spanRep`. Registered per field in `Gen/Statements.lean`
(section "card `varlen`": five lookups, fifteen theorems per field) and by
name in `scripts/Statements.lean` (`varlenSpecs`).

## Decisions

1. **Inline storage.** AMCC's memory has nothing past a struct, so the tail
   is an inline array and a stored count (DIVERGENCE §3.11). The count is
   `n_<f>`, covered by the existing `n_` collision check.
2. **The capacity is an optional `dmmeta.inlary`** (one `AttrTag.fits` arm
   added before the existing one): no new table; corpus schemas without one
   are accepted at 1024.
3. **`ReadStrptrMaybe` is the setter**: `amc`'s appends the string to the
   message being built; here it sets the tail and refuses `|s| > K`.
   Specified for any source, the row's own tail included (the forward copy
   reads each byte before writing it).
4. **The fuzzer gained** a `u32` count for span draws, a weight for
   `ReadStrptrMaybe`, a requirement oracle (`varlenOracle`: result
   `|s| ≤ K`, new tail `s` or the old), and `Addr`'s `uint8_t *` result as
   a handle (both sides already printed one through `put_ptr`).
5. **Planted bugs**: the guard `K < n` as `K + 1 < n` is not caught by the
   oracle — the extra byte is an out-of-bounds write the semantics rejects,
   so the operation is dropped (the C writes past the array). The guard as
   `K ≤ n` (refusing exactly `K` bytes, in bounds) gives `DIFFERS`
   (`requirement`) on seed 1. Recorded; the proof is what excludes the
   first.

## Tests and gates

| gate | result |
|---|---|
| `lake build` (full) | pass, 243 jobs |
| `fuzz.sh varlen.ssim 4000 1 2 3` | OK: 5436, 5388, 5328 operations; 26/31 functions (the root's `Log_scratch_*` are never called: the fuzzer has no handle for the root global) |
| `FAULT=7 fuzz.sh varlen.ssim 4000 1 2 3` | OK: 5336, 5333, 5434 operations agree |
| `schema-proofs.sh --random 1 2 3 4 5` | pass: varlen 99 theorems, 31/31 covered; library 537, many 97, nonunique 81, pool 7, round1 308, shop 212, smallstr_ops 103, ssim_read 230, strkey 178, wide 443, rnd1–5 175/109/263/185/252 (rnd1 draws one tail, rnd5 two); standard axioms |
| `smoke.sh` | pass |
| `statements.sh` | no non-standard axioms; the diff adds 17 statements (`Varlen.*`, `rep_*` by prefix), removes and changes none; recorded in `docs/STATEMENTS.txt` |

## What remains

- `Print` (card `varlen-ssim`); tails of `u32` and of message structs, with
  `dmmeta.lenfld` (card `varlen-elem`).
- (Done in card `fbuf`: the fuzzer's root handle; `varlen.ssim` now calls 31/31 functions.)
