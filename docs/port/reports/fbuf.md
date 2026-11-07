# Report: fbuf (the byte buffer, `Fbuf`)

Card: `docs/port/cards/fbuf.md`. Branch `port/varlen` (after card `varlen`).
2026-11-07.

## Outcome

| catalog row | status |
|---|---|
| `Fbuf.Init`, `.Max`, `.N`, `.RemoveAll`, `.Shift`, `.SkipBytes`, `.SkipMsg`, `.WriteAll`, `.ScanMsg`, `.GetMsg` (`Bytebuf`, `Linebuf`) | proved |
| `Fbuf.Msg` (new row: AMCC's, the message as a span) | proved |
| `Fbuf.BeginRead`, `.BeginWrite`, `.EndRead`, `.EndWrite`, `.Refill`, `.Outflow` | excluded: file-descriptor I/O |
| `Fbuf.Realloc`, `.Uninit`, `.WriteReserve` | excluded: the buffer is inline, of fixed capacity |
| `Fbuf.WriteMsg` | excluded: `Msgbuf` only |

Accepted: an `Fbuf` of `u8`/`char` with a `dmmeta.fbuf` record (a new
attribute table: `AttrTag.fbuf`, `AttrData.fbuf`, its reader head, its check,
`Reftype.needsAttr`), `fbuftype:Bytebuf` or `Linebuf`. Rejected: `Msgbuf`,
`BytebufExtern`, other element types, an illegal `max`, a declared field
named like the buffer's state.

Emitted (`Templates/Fbuf.lean`): six fields on the owner and eight
functions, three more for an input buffer (`fbufdir`: the field name up to
its first `_` is `in`). `Shift` copies forward reading through a span over
the valid bytes; `WriteAll` calls `Shift` when the source does not fit at
the end, then copies with a `forN`; a `Linebuf`'s `ScanMsg` calls
`span_find_byte`.

Proved (`Gen/FbufProof.lean`, namespace `Amcc.Gen.Fbuf`): a call
specification for each of the eleven functions (`init_spec`, `max_spec`,
`n_spec`, `removeAll_spec`, `shift_spec`, `skipBytes_spec`, `skipMsg_spec`,
`writeAll_spec`, `scanMsg_spec`, `getMsg_spec`, `msg_spec`), each writing
only the six fields; laws `n_le_max`, `rep_msgOk`, `writeAll_n`,
`getMsg_msg`; requirement properties `writeAll_fits`, `getMsg_line`,
`getMsg_none_line`, `skipMsg_line`. Callee specifications are reused:
`writeAll_spec` uses `shift_spec`, `getMsg_spec` uses `scanMsg_spec`, which
uses `SpanLibMem.findByte_mspec`; the requirement properties compose the
call specifications. Registered per field in `Gen/Statements.lean`
(section "card `fbuf`") and by name in `scripts/Statements.lean`
(`fbufSpecs`).

## Decisions

1. **The model** `FB = {bytes, eof, msg}` with `MsgOk` in `Rep`: a
   `Linebuf`'s message is `findByte 10 bytes`, so a valid message survives
   `WriteAll` (`findByte_append`) and `Shift`, and `getMsg_line` follows
   from the invariant even when the message was found by an earlier scan.
2. **`GetMsg` returns `bool`, `Msg` the span** (no null span in CSubset).
3. **`ScanMsg` scans from the start of the valid bytes** (amc resumes from
   `msglen`): no invariant on a stale `msglen`, same result.
4. **`WriteAll` from the buffer's own array is not specified** (amc's
   `memcpy` may overlap after `Shift`); the fuzzer runs it (both sides are
   the same forward loop) and the oracle skips it.
5. **The fuzzer gained a root handle**: when a drawn function takes a
   pointer to the root struct (a root-owned `Varlen` or `Fbuf`), handle 0 is
   the root global on both sides. `varlen`'s root tail is now fuzzed too.
6. **A `span_find_byte` lookup only for a `Linebuf`**: `scanMsg_spec` takes
   it as `k = .linebuf → …`, so a `Bytebuf`-only program (no library
   function) instantiates the theorems.

## Tests and gates

| gate | result |
|---|---|
| `lake build` (full) | pass, 245 jobs |
| `fuzz.sh fbuf.ssim 4000 1 2 3` | OK: 4843, 4839, 4821 operations; 47/47 functions (the root's buffer included, through the new root handle) |
| `FAULT=7 fuzz.sh fbuf.ssim 4000 1 2 3` | OK: 4851, 4855, 4814 operations agree (46/47: the trapping `Alloc` is not drawn under faults, as for every pool) |
| `schema-proofs.sh --random 1 2 3 4 5` | pass: fbuf 117 theorems, 46/46 covered; varlen 99; library 537, many 97, nonunique 81, pool 7, round1 308, shop 212, smallstr_ops 103, ssim_read 230, strkey 178, wide 443 (as before); rnd1–5 215/109/263/243/272 (rnd1, rnd4, rnd5 draw buffers); standard axioms |
| `smoke.sh` | pass |
| `statements.sh` | no non-standard axioms; the diff adds 19 statements (`Fbuf.*`), removes and changes none; recorded in `docs/STATEMENTS.txt` |

Planted bug: the second fit test as `≤` (refusing a source that exactly
fills the buffer) gives `DIFFERS` (`requirement`) on seed 1.

## What remains

- `Msgbuf` (length-framed messages, with `dmmeta.lenfld`) and
  `BytebufExtern`; the file-descriptor functions need a host-call model of
  `read`/`write` (CSubset's `host` statement) and are a card of their own.
