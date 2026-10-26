import Amcc.Gen.OhashFind
import Amcc.Gen.OhashInsertSpec
import Amcc.Gen.OhashRemove
import Amcc.Gen.OhashReserve

/-!
# The open-addressing `Thash`: every call specification

The modules that prove the open table's functions, imported together (what a
schema's Lean files import for an `open:Y` field):

* `OhashModel`: the algorithm, ported from the exchange's proved order index;
* `OhashC`: the table in memory (`Oh.Rep`), the slot array's shape, the `u32`
  arithmetic, and the probe loop rule `ex_forW_sim`;
* `OhashProbe`: the probe of `Find` and `InsertMaybe`;
* `OhashFind`: `find_spec`, `n_spec`, `inHashQ_spec`, `rep_frame`;
* `OhashRehash`, `OhashGrow`, `OhashReserve`: `absReserve_spec`, `reserve_spec`;
* `OhashIns1`, `OhashInsert`, `OhashInsCore`, `OhashInsertSpec`:
  `insertMaybe_spec`, `insertMaybe_reserved`;
* `OhashShift`, `OhashRemove`: `remove_spec`.
-/
