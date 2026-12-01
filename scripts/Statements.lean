import Amcc

/-!
`scripts/statements.sh`'s check (`docs/METHODOLOGY.md` §7): every call
specification's statement text, and every theorem's axioms.

* The call specifications are the theorems `rep_*` and `valid` in
  `Amcc.Gen.<Reftype>`, `Tpool`'s (`tpoolSpecs`), `Xref`'s (`xrefSpecs`), `Thash`'s
  (`thashSpecs`), `Bheap`'s (`bheapSpecs`), `Ptr`'s, `Inlary`'s, `Tary`'s, the open `Thash`'s (`ohashSpecs`), `Delete.delete_spec`, zero-is-empty (`Empty`), `Smallstr`'s (`smallstrSpecs`) and the byte-span theorems (`spanSpecs`): one per reftype
  operation, proved once for every field. Their statements, pretty-printed, one per entry, go to stdout; the
  script diffs them against `docs/STATEMENTS.txt`.
* Every theorem in `Amcc.Gen.*`, `Amcc.Logic.*` and `Generated.*` (the
  schemas' instantiations) must depend on the standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`); a theorem using `sorryAx`,
  `Lean.ofReduceBool` (`native_decide`) or any other axiom is printed as
  `AXIOM` and fails the script.
-/

open Lean Elab Command Meta

/-- `Tpool`'s call specifications (its operations' results are not one view,
so they are not named `rep_*`). -/
def tpoolSpecs : List String :=
  ["allocMaybe_pop", "allocMaybe_new", "allocMaybe_refused", "alloc_ok", "alloc_trap", "delete_spec",
   "delete_after", "reserve_spec"]

/-- `xref`'s: the two functions of every element, over its indexes' specs. -/
def xrefSpecs : List String := ["xrefMaybe_spec", "unxref_spec"]

/-- `Thash`'s, in `ThashC.Th` (and the hash in `ThashC`). -/
def thashSpecs : List String :=
  ["find_spec", "remove_spec", "absReserve_spec", "reserve_spec", "absReserveMaybe_spec", "release_spec",
   "insertMaybe_spec", "insertMaybe_reserved", "n_spec", "inHashQ_spec"]

/-- `Ptr`'s, `Inlary`'s (with the frame law between elements), `Tary`'s, and
the `Delete` composition. -/
def ptrSpecs : List String := ["get_spec", "set_spec", "set_writes", "get_set"]
def inlarySpecs : List String :=
  ["n_spec", "find_spec", "qFind_spec", "elem_disj", "frame_elems", "insert_keeps", "remove_keeps"]
def tarySpecs : List String :=
  ["n_spec", "find_spec", "qFind_spec", "removeAll_spec", "absReserve_spec", "reserve_spec", "alloc_spec",
   "alloc_room", "wrP_row"]
/-- The rest of `Tary`'s (card `tary-rest`). -/
def taryRestSpecs : List String :=
  ["emptyQ_spec", "max_spec", "last_spec", "qLast_spec", "removeLast_spec", "remove_spec", "allocN_spec",
   "allocNVal_spec", "allocNAt_spec", "allocAt_spec", "setary_spec", "setary_self"]
/-- `Lary`'s (card `lary`); `rep_reads` is caught by its prefix. -/
def larySpecs : List String :=
  ["n_spec", "emptyQ_spec", "qFind_spec", "find_spec", "last_spec", "allocMem_spec", "allocMaybe_spec",
   "alloc_spec", "alloc_ok", "removeLast_spec", "removeLast_empty", "removeLast_after", "removeAll_spec",
   "removeAll_after"]
/-- The open `Thash`'s, in `OhashC.Oh`. -/
def ohashSpecs : List String :=
  ["find_spec", "remove_spec", "absReserve_spec", "reserve_spec", "absReserveMaybe_spec", "release_spec",
   "insertMaybe_spec", "insertMaybe_reserved", "n_spec", "inHashQ_spec", "rep_frame"]
/-- `Bheap`'s, in `BheapC.Bh`. -/
def bheapSpecs : List String :=
  ["reserve_spec", "absReserveMaybe_spec", "release_spec", "insert_spec", "insert_reserved", "remove_spec", "first_spec",
   "removeFirst_spec", "n_spec", "inBheapQ_spec", "rep_frame"]
  -- card `bheap-rest`
  ++ ["upheap_spec", "downheap_spec", "emptyQ_spec", "elemLt_spec", "elemLtval_spec", "removeAll_spec", "reheap_in",
      "reheap_new", "first_top", "reheapFirst_spec", "reheapFirst_empty", "set_in", "set_new", "setIfBetter_in",
      "setIfBetter_new", "dealloc_spec"]

/-- `Ptrary`'s, in `PtraryC.Pa` (card `ptrary`). -/
def ptrarySpecs : List String :=
  ["reserve_spec", "insert_spec", "insert_reserved", "insert_in", "insertMaybe_spec", "insertMaybe_in",
   "scanInsertMaybe_spec", "scanInsertMaybe_in", "remove_spec", "remove_erase", "remove_out", "removeAll_spec",
   "find_spec", "qFind_spec", "qLast_spec", "n_spec", "emptyQ_spec", "inAryQ_spec", "rep_zero", "rep_frame"]

/-- A heap-like `Ptrary`'s, in `PtraryC.Ph` (card `ptrary-rest`). -/
def ptraryHSpecs : List String :=
  ["reserve_spec", "insert_spec", "insert_in", "insertMaybe_spec", "insertMaybe_in", "remove_spec", "remove_out",
   "removeAll_spec", "first_spec", "last_spec", "removeEnd_spec", "removeFirst_spec", "removeLast_spec", "rep_zero",
   "rep_frame"]

/-- `Smallstr`'s (`rpascal`): the calls, the laws and the requirement properties. -/
def smallstrSpecs : List String :=
  ["init_spec", "init_rep", "init_writes", "n_spec", "max_spec", "add_room", "add_full", "add_spec",
   "n_init", "n_add", "n_le_max", "add_keeps_prefix"]

/-- `Smallstr`'s span functions (card `smallstr-strptr`, `Gen/SmallstrStrptr.lean`). -/
def smallstrStrptrSpecs : List String :=
  ["getary_spec", "getary_rep", "getary_value", "setStrptr_spec", "addStrptr_spec",
   "setStrptr_value", "addStrptr_value", "setStrptr_src", "addStrptr_src",
   "addStrptr_keeps_prefix", "setStrptr_self", "setStrptr_getary", "addStrptr_self"]

/-- The byte-span theorems (card `csubset-bytespan`), outside `Amcc.Gen`: what a
span reads and writes, the helpers read as C, the view rules and the
`count` example. Recorded, and their axioms checked, by name. -/
def spanSpecs : List Name :=
  [``CSubset.spanOfLoc_inv, ``CSubset.spanAtV_inv, ``CSubset.spanSubV_inv,
   ``CSubset.spanIn_of_spanOfLoc, ``CSubset.spanIn_of_spanSubV,
   ``CSubset.spanAtV_frame, ``CSubset.spanOfLoc_frame, ``CSubset.spanAtV_writePath_disjoint,
   ``CSubset.spanAtV_write_elem, ``CSubset.spanAtV_write_elem_ne, ``CSubset.assign_local_toMem,
   ``Codegen.SpanC.spanOf_agrees, ``Codegen.SpanC.spanOf_check_agrees,
   ``Codegen.SpanC.spanSub_agrees, ``Codegen.SpanC.spanAt_agrees, ``Codegen.SpanC.spanLen_agrees,
   ``Codegen.IntC.bin_agrees, ``Codegen.IntC.un_agrees, ``Codegen.IntC.cast_agrees,
   ``Codegen.IntC.old_sub_lt, ``Codegen.IntC.old_add_shr,
   ``Amcc.View.veval_spanOf, ``Amcc.View.veval_spanOf_glob, ``Amcc.View.veval_spanOf_deref,
   ``Amcc.View.veval_spanOf_fld, ``Amcc.View.veval_spanLen, ``Amcc.View.veval_spanSub,
   ``Amcc.View.veval_spanAt, ``Amcc.View.rep_spanAt,
   ``Amcc.View.SpanCount.count_spec, ``Amcc.View.SpanCount.count_call]

/-- The span library (card `span-lib`): the call specifications, outside
`Amcc.Gen`, and the requirement properties of its models. -/
def spanLibSpecs : List Name :=
  [``Amcc.View.SpanLib.eq_spec, ``Amcc.View.SpanLib.findByte_spec,
   ``Amcc.View.SpanLib.parseU64Ok_spec, ``Amcc.View.SpanLib.parseU64_spec,
   ``Amcc.View.SpanLib.parseI64Ok_spec, ``Amcc.View.SpanLib.parseI64_spec,
   ``Amcc.View.SpanLib.eq_body, ``Amcc.View.SpanLib.findByte_body,
   ``Amcc.View.SpanLib.digitsLoop_body, ``Amcc.View.SpanLib.signDigits_body,
   ``Amcc.Gen.SpanLib.eq_iff, ``Amcc.Gen.SpanLib.findByte_le,
   ``Amcc.Gen.SpanLib.findByte_getElem, ``Amcc.Gen.SpanLib.findByte_first,
   ``Amcc.Gen.SpanLib.findByte_eq_length, ``Amcc.Gen.SpanLib.digits_eq,
   ``Amcc.Gen.SpanLib.parseU64_eq, ``Amcc.Gen.SpanLib.parseU64_some,
   ``Amcc.Gen.SpanLib.parseU64_none, ``Amcc.Gen.SpanLib.parseI64_eq]

/-- The ssim readers and printers (card `ssim-read`): the library's
memory-level call specifications, the generated functions', and the
requirement properties of the model. -/
def ssimSpecs : List Name :=
  [``Amcc.Gen.SpanLibMem.findByte_mspec, ``Amcc.Gen.SpanLibMem.parseU64Ok_mspec,
   ``Amcc.Gen.SpanLibMem.parseU64_mspec, ``Amcc.Gen.SpanLibMem.parseI64Ok_mspec,
   ``Amcc.Gen.SpanLibMem.parseI64_mspec,
   ``Amcc.Gen.SsimLibProof.findP_mspec, ``Amcc.Gen.SsimLibProof.skipWs_mspec,
   ``Amcc.Gen.SsimLibProof.findWs_mspec, ``Amcc.Gen.SsimLibProof.findUnsafe_mspec,
   ``Amcc.Gen.SsimPrint.putU64_spec, ``Amcc.Gen.SsimPrint.putI64_spec, ``Amcc.Gen.SsimPrint.putStr_spec,
   ``Amcc.Gen.SsimProof.readField_spec, ``Amcc.Gen.SsimProof.readFieldMaybe_spec,
   ``Amcc.Gen.SsimProof.readStrptr_spec,
   ``Amcc.Gen.SsimPrint.print_spec, ``Amcc.Gen.SsimPrint.print_spec', ``Amcc.Gen.SsimPrint.printLine_len,
   ``Amcc.Gen.SsimModel.readVal_num, ``Amcc.Gen.SsimModel.readVal_i64, ``Amcc.Gen.SsimModel.readVal_bool,
   ``Amcc.Gen.SsimModel.readVal_str, ``Amcc.Gen.SsimModel.printVal_read, ``Amcc.Gen.SsimModel.tokF_eq,
   ``Amcc.Gen.SsimModel.readLine_eq, ``Amcc.Gen.SsimModel.printLine_tokens,
   ``Amcc.Gen.SsimModel.read_print, ``Amcc.Gen.SsimModel.read_badtag, ``Amcc.Gen.SsimModel.read_reject,
   ``Amcc.Gen.SsimModel.attrOf_none, ``Amcc.Gen.SsimModel.readAttrs_fail, ``Amcc.Gen.SsimModel.readAttrs_true,
   ``Amcc.Gen.SsimModel.read_perm, ``Amcc.Gen.SsimModel.read_missing, ``Amcc.Gen.SsimModel.print_none_iff]

/-- `Varlen`'s theorems (card `varlen`, `Gen/VarlenProof.lean`); its `rep_*`
are caught by the prefix. -/
def varlenSpecs : List Name :=
  [``Amcc.Gen.Varlen.init_spec, ``Amcc.Gen.Varlen.init_rep, ``Amcc.Gen.Varlen.init_writes, ``Amcc.Gen.Varlen.n_spec,
   ``Amcc.Gen.Varlen.addr_spec, ``Amcc.Gen.Varlen.getary_spec, ``Amcc.Gen.Varlen.getary_rep,
   ``Amcc.Gen.Varlen.readStrptr_spec, ``Amcc.Gen.Varlen.n_init, ``Amcc.Gen.Varlen.readStrptr_getary,
   ``Amcc.Gen.Varlen.readStrptr_ok, ``Amcc.Gen.Varlen.readStrptr_long,
   ``Amcc.Gen.Varlen.readStrptr_src, ``Amcc.Gen.Varlen.readStrptr_self]

/-- `Fbuf`'s theorems (card `fbuf`, `Gen/FbufProof.lean`). -/
def fbufSpecs : List Name :=
  [``Amcc.Gen.Fbuf.init_spec, ``Amcc.Gen.Fbuf.max_spec, ``Amcc.Gen.Fbuf.n_spec,
   ``Amcc.Gen.Fbuf.removeAll_spec, ``Amcc.Gen.Fbuf.shift_spec, ``Amcc.Gen.Fbuf.skipBytes_spec,
   ``Amcc.Gen.Fbuf.skipMsg_spec, ``Amcc.Gen.Fbuf.msg_spec, ``Amcc.Gen.Fbuf.writeAll_spec,
   ``Amcc.Gen.Fbuf.scanMsg_spec, ``Amcc.Gen.Fbuf.getMsg_spec, ``Amcc.Gen.Fbuf.n_le_max, ``Amcc.Gen.Fbuf.rep_msgOk,
   ``Amcc.Gen.Fbuf.writeAll_n, ``Amcc.Gen.Fbuf.getMsg_msg, ``Amcc.Gen.Fbuf.writeAll_fits,
   ``Amcc.Gen.Fbuf.getMsg_line, ``Amcc.Gen.Fbuf.getMsg_none_line, ``Amcc.Gen.Fbuf.skipMsg_line]

/-- card `inlary-rest`: `Max`, and the counted `Inlary` (`Gen/InlaryVarProof.lean`). -/
def inlaryRestSpecs : List Name :=
  [``Amcc.Gen.Inlary.max_spec, ``Amcc.Gen.Inlary.nV_spec, ``Amcc.Gen.Inlary.emptyQ_spec,
   ``Amcc.Gen.Inlary.findV_spec, ``Amcc.Gen.Inlary.rowidGet_spec, ``Amcc.Gen.Inlary.allocMem_spec,
   ``Amcc.Gen.Inlary.allocMaybe_spec, ``Amcc.Gen.Inlary.alloc_spec, ``Amcc.Gen.Inlary.removeLast_spec,
   ``Amcc.Gen.Inlary.removeLast_empty, ``Amcc.Gen.Inlary.removeLast_after, ``Amcc.Gen.Inlary.removeAll_spec,
   ``Amcc.Gen.Inlary.removeAll_after, ``Amcc.Gen.Inlary.repN_reads]

/-- card `cascdel`: `Cascdel` of a `Llist`, a `Ptrary`, a chained `Thash`, and
`Thash.GetOrCreate`'s four cases (`Gen/CascdelProof.lean`; `rep_stable` is caught by its prefix). -/
def cascdelSpecs : List Name :=
  [``Amcc.Gen.Cascdel.llist_after, ``Amcc.Gen.Cascdel.ptrary_after, ``Amcc.Gen.Cascdel.thash_after,
   ``Amcc.Gen.Cascdel.getOrCreate_found, ``Amcc.Gen.Cascdel.getOrCreate_created,
   ``Amcc.Gen.Cascdel.getOrCreate_refused, ``Amcc.Gen.Cascdel.getOrCreate_noMem]

/-- card `ssim-arrays`: the tail and byte-array fields of the ssim line. -/
def ssimArraysSpecs : List Name :=
  [``Amcc.Gen.SsimModel.readVal_tail, ``Amcc.Gen.SsimModel.readVal_fixed]

/-- card `tier3-small`: `Bitfld`'s laws and call specifications (`Gen/BitfldProof.lean`), a `Ptr`
index's (`Gen/PtrIx.lean`) and its `Cascdel`. -/
def tier3SmallSpecs : List Name :=
  [``Amcc.Gen.Bitfld.getN_setN, ``Amcc.Gen.Bitfld.setN_getN, ``Amcc.Gen.Bitfld.setN_lt,
   ``Amcc.Gen.Bitfld.getN_setN_apart, ``Amcc.Gen.Bitfld.get_spec, ``Amcc.Gen.Bitfld.set_spec,
   ``Amcc.Gen.Bitfld.get_set, ``Amcc.Gen.Bitfld.set_writes,
   ``Amcc.Gen.Ptr.insertMaybe_ok, ``Amcc.Gen.Ptr.insertMaybe_full, ``Amcc.Gen.Ptr.remove_hit,
   ``Amcc.Gen.Ptr.remove_miss, ``Amcc.Gen.Cascdel.ptr_after]

/-- card `cursors`: the cursors' four functions over each index
(`Gen/CursA.lean`, `CursAI.lean`, `CursL.lean`, `CursT.lean`). -/
def cursorsSpecs : List Name :=
  [``Amcc.Gen.Curs.aReset_spec, ``Amcc.Gen.Curs.aValidQ_spec, ``Amcc.Gen.Curs.aValidQ0_spec,
   ``Amcc.Gen.Curs.aAccess_spec, ``Amcc.Gen.Curs.aNext_spec,
   ``Amcc.Gen.Curs.Ptr.reset, ``Amcc.Gen.Curs.Ptr.validQ, ``Amcc.Gen.Curs.Ptr.access, ``Amcc.Gen.Curs.Ptr.next,
   ``Amcc.Gen.Curs.Ptr.keeps, ``Amcc.Gen.Curs.PtrH.reset, ``Amcc.Gen.Curs.PtrH.validQ, ``Amcc.Gen.Curs.PtrH.access,
   ``Amcc.Gen.Curs.PtrH.next, ``Amcc.Gen.Curs.PtrH.keeps, ``Amcc.Gen.Curs.Bh.bheap_arr, ``Amcc.Gen.Curs.Bh.reset,
   ``Amcc.Gen.Curs.Bh.validQ, ``Amcc.Gen.Curs.Bh.access, ``Amcc.Gen.Curs.Bh.next, ``Amcc.Gen.Curs.Bh.keeps,
   ``Amcc.Gen.Curs.La.reset, ``Amcc.Gen.Curs.La.validQ, ``Amcc.Gen.Curs.La.access, ``Amcc.Gen.Curs.La.next,
   ``Amcc.Gen.Curs.Ta.reset, ``Amcc.Gen.Curs.Ta.validQ, ``Amcc.Gen.Curs.Ta.access, ``Amcc.Gen.Curs.Ta.next,
   ``Amcc.Gen.Curs.In.reset, ``Amcc.Gen.Curs.In.validQ, ``Amcc.Gen.Curs.In.validQV, ``Amcc.Gen.Curs.In.access,
   ``Amcc.Gen.Curs.In.next,
   ``Amcc.Gen.Curs.lReset_spec, ``Amcc.Gen.Curs.lValidQ_spec, ``Amcc.Gen.Curs.lAccess_spec, ``Amcc.Gen.Curs.lNext_spec,
   ``Amcc.Gen.Curs.dReset_spec, ``Amcc.Gen.Curs.dValidQ_spec, ``Amcc.Gen.Curs.dAccess_spec, ``Amcc.Gen.Curs.dNext_spec,
   ``Amcc.Gen.Curs.dcur_erase, ``Amcc.Gen.Curs.lkeeps,
   ``Amcc.Gen.ThashC.G.tScan_spec, ``Amcc.Gen.ThashC.G.tReset_spec, ``Amcc.Gen.ThashC.G.tValidQ_spec,
   ``Amcc.Gen.ThashC.G.tAccess_spec, ``Amcc.Gen.ThashC.G.tNext_spec, ``Amcc.Gen.ThashC.G.tkeeps]

/-- card `tier4`: the `Rbtree`'s (an `Atree`'s) cursor and `Cascdel`
(`Gen/RbtreeRest.lean`; its `rep_*` are caught by their prefix), and
`Charset.Match` (`Gen/CharsetProof.lean`). -/
def tier4Specs : List Name :=
  [``Amcc.Gen.Rbtree.rReset_spec, ``Amcc.Gen.Rbtree.rNext_spec, ``Amcc.Gen.Rbtree.rkeeps,
   ``Amcc.Gen.Cascdel.rbtree_after, ``Amcc.Gen.Charset.match_spec]

/-- card `tier3-last`: `Bheap`'s `Cascdel` (`Gen/CascdelBheap.lean`) and `Tary`'s element-span
functions (`Gen/TarySpan.lean`). -/
def tier3LastSpecs : List Name :=
  [``Amcc.Gen.Cascdel.bheap_after, ``Amcc.Gen.Tary.getary_spec, ``Amcc.Gen.Tary.addary_alias,
   ``Amcc.Gen.Tary.addary_spec, ``Amcc.Gen.Tary.insary_alias, ``Amcc.Gen.Tary.insary_spec,
   ``Amcc.Gen.Tary.setary2_alias, ``Amcc.Gen.Tary.setary2_spec]

/-- card `tier5-triage`: a single-word `Bitset`'s laws and call specifications,
and a presence mask member's (`Gen/BitsetProof.lean`). -/
def tier5TriageSpecs : List Name :=
  [``Amcc.Gen.Bitset.getN_setN, ``Amcc.Gen.Bitset.getN_clrN, ``Amcc.Gen.Bitset.getN_putN,
   ``Amcc.Gen.Bitset.getN_orvN, ``Amcc.Gen.Bitset.cnt_le, ``Amcc.Gen.Bitset.supN_above,
   ``Amcc.Gen.Bitset.supN_top, ``Amcc.Gen.Bitset.setN_lt, ``Amcc.Gen.Bitset.clrN_lt,
   ``Amcc.Gen.Bitset.putN_lt, ``Amcc.Gen.Bitset.orvN_lt,
   ``Amcc.Gen.Bitset.n_spec, ``Amcc.Gen.Bitset.nbits_spec, ``Amcc.Gen.Bitset.qGetBit_spec,
   ``Amcc.Gen.Bitset.getBit_spec, ``Amcc.Gen.Bitset.qSetBit_spec, ``Amcc.Gen.Bitset.setBit_spec,
   ``Amcc.Gen.Bitset.qClearBit_spec, ``Amcc.Gen.Bitset.clearBit_spec, ``Amcc.Gen.Bitset.qSetBitVal_spec,
   ``Amcc.Gen.Bitset.qOrBitVal_spec, ``Amcc.Gen.Bitset.bitsEmptyQ_spec, ``Amcc.Gen.Bitset.clearBitsAll_spec,
   ``Amcc.Gen.Bitset.orBits_spec, ``Amcc.Gen.Bitset.clearBits_spec, ``Amcc.Gen.Bitset.sum1s_spec,
   ``Amcc.Gen.Bitset.sup_spec, ``Amcc.Gen.Bitset.word_writes,
   ``Amcc.Gen.Pmask.presentQ_spec, ``Amcc.Gen.Pmask.setPresent_spec, ``Amcc.Gen.Pmask.getBit_spec]

/-- card `t5c`: a `ccmp` ctype's order laws and call specifications
(`Gen/CcmpProof.lean`), and a sorted `Ptrary`'s (`Gen/SortModel.lean`,
`Gen/SortProof.lean`). -/
def t5cSpecs : List Name :=
  [``Amcc.Gen.Ccmp.cmpL_one, ``Amcc.Gen.Ccmp.cmpL_zero, ``Amcc.Gen.Ccmp.cmpL_two, ``Amcc.Gen.Ccmp.cmpL_le,
   ``Amcc.Gen.Ccmp.ltL_irrefl, ``Amcc.Gen.Ccmp.ltL_trans, ``Amcc.Gen.Ccmp.ltL_total, ``Amcc.Gen.Ccmp.ltL_asymm,
   ``Amcc.Gen.Ccmp.at_wrAll, ``Amcc.Gen.Ccmp.wrAll_frame, ``Amcc.Gen.Ccmp.at_wrAll_sep,
   ``Amcc.Gen.Ccmp.cmp_spec, ``Amcc.Gen.Ccmp.eq_spec, ``Amcc.Gen.Ccmp.lt_spec, ``Amcc.Gen.Ccmp.min_spec,
   ``Amcc.Gen.Ccmp.max_spec, ``Amcc.Gen.Ccmp.update_spec, ``Amcc.Gen.Ccmp.updateMin_spec,
   ``Amcc.Gen.Ccmp.updateMax_spec, ``Amcc.Gen.Ccmp.hash_spec,
   ``Amcc.Gen.Sort.sortL_perm, ``Amcc.Gen.Sort.sortL_sorted,
   ``Amcc.Gen.Sort.lt_spec, ``Amcc.Gen.Sort.swap_spec, ``Amcc.Gen.Sort.rotleft_spec, ``Amcc.Gen.Sort.sortedQ_spec,
   ``Amcc.Gen.Sort.intInsertionSort_spec, ``Amcc.Gen.Sort.sort_spec]

/-- card `t5a`: `Fconst`'s call specifications (`Gen/FconstProof.lean`). -/
def t5aSpecs : List Name :=
  [``Amcc.Gen.Fconst.getEnum_spec, ``Amcc.Gen.Fconst.setEnum_spec, ``Amcc.Gen.Fconst.setStrptrMaybe_spec,
   ``Amcc.Gen.Fconst.setStrptr_spec, ``Amcc.Gen.Fconst.readStrptrMaybe_spec, ``Amcc.Gen.Fconst.toCstr_spec,
   ``Amcc.Gen.Fconst.print_spec]

/-- card `t5b`: `fdec`, `numstr`, `substr` (`Gen/T5bProof.lean`). -/
def t5bSpecs : List Name :=
  [``Amcc.Gen.T5b.getScale_spec, ``Amcc.Gen.T5b.getInt_spec, ``Amcc.Gen.T5b.print_spec,
   ``Amcc.Gen.T5b.readOk_spec, ``Amcc.Gen.T5b.readVal_spec, ``Amcc.Gen.T5b.readStrptr_spec,
   ``Amcc.Gen.T5b.getnum_spec, ``Amcc.Gen.T5b.getnumOk_spec, ``Amcc.Gen.T5b.geti64_spec,
   ``Amcc.Gen.T5b.getnumDflt_spec, ``Amcc.Gen.T5b.get2_spec, ``Amcc.Gen.T5b.get_spec,
   ``Amcc.Gen.T5b.decStr_pow_add, ``Amcc.Gen.T5b.pcomp_le]

/-- card `t6a`: `Alias`, `Delptr`, `Ctype.Init`, `Bitset.bitcurs` (`Gen/AliasProof.lean`,
`DelptrProof.lean`, `InitProof.lean`, `BitcursProof.lean`). -/
def t6aSpecs : List Name :=
  [``Amcc.Gen.Alias.get_spec, ``Amcc.Gen.Alias.set_spec, ``Amcc.Gen.Alias.set_writes, ``Amcc.Gen.Alias.get_set,
   ``Amcc.Gen.Alias.readStrptrMaybe_spec,
   ``Amcc.Gen.Delptr.access_some, ``Amcc.Gen.Delptr.access_new, ``Amcc.Gen.Delptr.access_refused,
   ``Amcc.Gen.Delptr.delete_none, ``Amcc.Gen.Delptr.delete_some,
   ``Amcc.Gen.Init.init_spec, ``Amcc.Gen.Init.init_reads, ``Amcc.Gen.Init.init_writes,
   ``Amcc.Gen.Init.reads, ``Amcc.Gen.Init.writes,
   ``Amcc.Gen.Bitcurs.nextB_le, ``Amcc.Gen.Bitcurs.nextB_set, ``Amcc.Gen.Bitcurs.nextB_least,
   ``Amcc.Gen.Bitcurs.reset_spec, ``Amcc.Gen.Bitcurs.next_spec, ``Amcc.Gen.Bitcurs.validQ_spec,
   ``Amcc.Gen.Bitcurs.access_spec]

/-- card `t6c`: length-framed messages (`Gen/MsgsProof.lean`) and the Kafka
codec (`Gen/KafkaProof.lean`), with its round trip. -/
def t6cSpecs : List Name :=
  [``Amcc.Gen.Msgs.len_spec, ``Amcc.Gen.Msgs.get_spec, ``Amcc.Gen.Msgs.print_spec, ``Amcc.Gen.Msgs.read_spec,
   ``Amcc.Gen.Msgs.read_present, ``Amcc.Gen.Msgs.ev_present,
   ``Amcc.Gen.Kafka.encode_spec, ``Amcc.Gen.Kafka.decode_spec, ``Amcc.Gen.Kafka.roundtrip,
   ``Amcc.Gen.Kafka.decM_encM, ``Amcc.Gen.Kafka.decM_encM2]

/-- card `t6b`: the load path (`Gen/SsimLoadProof.lean`); string fields
compared (`Gen/FcmpProof.lean`, `Gen/CcmpSProof.lean`). -/
def t6bSpecs : List Name :=
  [``Amcc.Gen.SsimLoad.insertStrptr_kept, ``Amcc.Gen.SsimLoad.insertStrptr_unread,
   ``Amcc.Gen.SsimLoad.insertStrptr_refused, ``Amcc.Gen.SsimLoad.insertStrptr_noMem,
   ``Amcc.Gen.SsimLoad.insertMaybe_kept, ``Amcc.Gen.SsimLoad.insertMaybe_refused,
   ``Amcc.Gen.SsimLoad.insertMaybe_noMem, ``Amcc.Gen.SsimLoad.dispatch_hit, ``Amcc.Gen.SsimLoad.dispatch_miss,
   ``Amcc.Gen.Fcmp.cmpW_le, ``Amcc.Gen.Fcmp.cmpW_one, ``Amcc.Gen.Fcmp.cmpW_two, ``Amcc.Gen.Fcmp.cmpW_irrefl,
   ``Amcc.Gen.Fcmp.cmpW_trans, ``Amcc.Gen.Fcmp.cmpW_total, ``Amcc.Gen.Fcmp.cmp_mspec,
   ``Amcc.Gen.Fcmp.fcmp_spec, ``Amcc.Gen.Fcmp.flt_spec,
   ``Amcc.Gen.CcmpS.cmpK_le, ``Amcc.Gen.CcmpS.cmpK_refl, ``Amcc.Gen.CcmpS.cmpK_swap,
   ``Amcc.Gen.CcmpS.cmpK_trans, ``Amcc.Gen.CcmpS.At.typed,
   ``Amcc.Gen.CcmpS.cmp_spec, ``Amcc.Gen.CcmpS.eq_spec, ``Amcc.Gen.CcmpS.lt_spec,
   ``Amcc.Gen.CcmpS.min_spec, ``Amcc.Gen.CcmpS.max_spec]

/-- card `csubset-shl`: `<<` value laws and the 64-bit bit-scan / mask library. -/
def bitLibSpecs : List Name :=
  [``CSubset.evalShl_toNat_u8, ``CSubset.evalShl_toNat_u32, ``CSubset.evalShl_toNat_u64,
   ``Codegen.IntC.old_shl_shr,
   ``Amcc.Gen.BitLib.ctzN_zero, ``Amcc.Gen.BitLib.ctzN_lt, ``Amcc.Gen.BitLib.testBit_ctzN,
   ``Amcc.Gen.BitLib.ctzN_least, ``Amcc.Gen.BitLib.testBit_maskHiN,
   ``Amcc.Gen.BitLib.ctz64_spec, ``Amcc.Gen.BitLib.fls64_spec,
   ``Amcc.Gen.BitLib.pow2_spec, ``Amcc.Gen.BitLib.maskHi_spec]

/-- cards `lru`, `winmm`, `wheel`: call specifications, frame laws, and algebraic laws. -/
def extContainerSpecs : List Name :=
  [``Amcc.Gen.Lru.touch_aged, ``Amcc.Gen.Lru.expire_exact, ``Amcc.Gen.Lru.makeRoom_len,
   ``Amcc.Gen.Lru.runOps_aged, ``Amcc.Gen.Lru.first_oldest,
   ``Amcc.Gen.Lru.touch_spec, ``Amcc.Gen.Lru.touch_age_spec, ``Amcc.Gen.Lru.touch_age_aged,
   ``Amcc.Gen.Lru.makeRoom_after, ``Amcc.Gen.Lru.expire_after,
   ``Amcc.Gen.Winmm.mono_append, ``Amcc.Gen.Winmm.mono_tail,
   ``Amcc.Gen.Winmm.best_none_iff, ``Amcc.Gen.Winmm.best_max, ``Amcc.Gen.Winmm.best_min,
   ``Amcc.Gen.Winmm.wrep_reads, ``Amcc.Gen.Winmm.best_spec, ``Amcc.Gen.Winmm.pop_spec,
   ``Amcc.Gen.Winmm.push_spec,
   ``Amcc.Gen.Wheel.minDue_le, ``Amcc.Gen.Wheel.minDue_mem, ``Amcc.Gen.Wheel.mod_eq_window,
   ``Amcc.Gen.Wheel.stepWheel_winInv, ``Amcc.Gen.Wheel.none_early,
   ``Amcc.Gen.Wheel.fires_in_order, ``Amcc.Gen.Wheel.fires_at_due,
   ``Amcc.Gen.Wheel.wrep_reads, ``Amcc.Gen.Wheel.n_spec,
   ``Amcc.Gen.Wheel.add_ok, ``Amcc.Gen.Wheel.add_refused, ``Amcc.Gen.Wheel.cancel_spec,
   ``Amcc.Gen.Wheel.popDue_some, ``Amcc.Gen.Wheel.popDue_none,
   ``Amcc.Gen.Wheel.tick_ok, ``Amcc.Gen.Wheel.tick_refused, ``Amcc.Gen.Wheel.nextDue_spec,
   ``Amcc.Gen.Rangemap.cover_unique, ``Amcc.Gen.Rangemap.cover_insert, ``Amcc.Gen.Rangemap.disj_insert,
   ``Amcc.Gen.Rangemap.cover_merge, ``Amcc.Gen.Rangemap.disj_merge, ``Amcc.Gen.Rangemap.maximal_merge,
   ``Amcc.Gen.Rangemap.findCover_spec, ``Amcc.Gen.Rangemap.firstOverlap_spec,
   ``Amcc.Gen.Rangemap.insertMaybe_ok, ``Amcc.Gen.Rangemap.insertMaybe_refused,
   ``Amcc.Gen.Rangemap.insertMerge_after,
   ``Amcc.Gen.Ufind.sum_sizes_eq_members, ``Amcc.Gen.Ufind.partOk_class_unique,
   ``Amcc.Gen.Ufind.same_refl, ``Amcc.Gen.Ufind.same_symm, ``Amcc.Gen.Ufind.same_trans,
   ``Amcc.Gen.Ufind.same_equiv, ``Amcc.Gen.Ufind.partOk_insert, ``Amcc.Gen.Ufind.partOk_merge,
   ``Amcc.Gen.Ufind.same_union, ``Amcc.Gen.Ufind.nclass_union, ``Amcc.Gen.Ufind.n_union,
   ``Amcc.Gen.Ufind.root_iff, ``Amcc.Gen.Ufind.rep_reads,
   ``Amcc.Gen.Ufind.n_spec, ``Amcc.Gen.Ufind.nclass_spec, ``Amcc.Gen.Ufind.insert_spec,
   ``Amcc.Gen.Ufind.root_spec, ``Amcc.Gen.Ufind.find_spec,
   ``Amcc.Gen.Ufind.union_same, ``Amcc.Gen.Ufind.union_merged,
   ``Amcc.Gen.Ufind.sameQ_spec, ``Amcc.Gen.Ufind.classN_spec,
   ``Amcc.View.winmm_best, ``Amcc.View.wheel_nextDue, ``Amcc.View.wheel_pendingN,
   ``Amcc.View.range_findCover, ``Amcc.View.range_firstOverlap,
   ``Amcc.View.ufind_root, ``Amcc.View.ufind_n, ``Amcc.View.ufind_nclass,
   ``Amcc.Gen.ThashC.G.absReserveMaybe_spec, ``Amcc.Gen.ThashC.G.release_spec,
   ``Amcc.View.thash_absReserveMaybe_callAt, ``Amcc.View.ohash_absReserveMaybe_callAt,
   ``Amcc.View.bheap_absReserveMaybe_callAt,
   ``Amcc.View.thash_release_callAt, ``Amcc.View.ohash_release_callAt,
   ``Amcc.View.bheap_release_callAt,
   ``Amcc.View.GStore.poolDelete_pre_no_ix_leak,
   ``Amcc.Alloc.vmachine_free_alloc_heap,
   ``Amcc.Gen.Manifest.manifest_unique, ``Amcc.Gen.Manifest.manifest_complete,
   ``Amcc.Gen.Manifest.manifest_specs_exist]

def isSpec (n : Name) : Bool :=
  extContainerSpecs.contains n ||   -- cards `lru`, `winmm`, `wheel`
  bitLibSpecs.contains n ||   -- card `csubset-shl`
  t6aSpecs.contains n ||   -- card `t6a`
  t6cSpecs.contains n ||   -- card `t6c`
  t6bSpecs.contains n ||   -- card `t6b`
  t5cSpecs.contains n ||   -- card `t5c`
  t5aSpecs.contains n ||   -- card `t5a`
  t5bSpecs.contains n ||   -- card `t5b`
  tier4Specs.contains n ||   -- card `tier4`
  tier3LastSpecs.contains n ||   -- card `tier3-last`
  tier5TriageSpecs.contains n ||   -- card `tier5-triage`
  ssimArraysSpecs.contains n ||   -- card `ssim-arrays`
  tier3SmallSpecs.contains n ||   -- card `tier3-small`
  cursorsSpecs.contains n ||   -- card `cursors`
  cascdelSpecs.contains n ||   -- card `cascdel`
  inlaryRestSpecs.contains n ||   -- card `inlary-rest`
  fbufSpecs.contains n ||
  varlenSpecs.contains n ||
  spanSpecs.contains n ||
  spanLibSpecs.contains n ||
  ssimSpecs.contains n ||
  match n with
  | .str (.str (.str (.str .anonymous "Amcc") "Gen") r) s =>
    s.startsWith "rep_" || s == "valid" || (r == "Tpool" && tpoolSpecs.contains s) ||
      (r == "Xref" && xrefSpecs.contains s) || (r == "ThashC" && s == "hash_call") ||
      (r == "Ptr" && ptrSpecs.contains s) || (r == "Inlary" && inlarySpecs.contains s) ||
      (r == "Tary" && tarySpecs.contains s) || (r == "Delete" && s == "delete_spec") ||
      (r == "Empty" && s == "cleared_zeroOn") || (r == "Smallstr" && (smallstrSpecs ++ smallstrStrptrSpecs).contains s) ||
      (r == "Lary" && larySpecs.contains s) || (r == "Tary" && taryRestSpecs.contains s)
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "ThashC") "Th") s => thashSpecs.contains s
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "BheapC") "Bh") s => bheapSpecs.contains s
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "OhashC") "Oh") s => ohashSpecs.contains s
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "PtraryC") "Pa") s => ptrarySpecs.contains s
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "PtraryC") "Ph") s => ptraryHSpecs.contains s
  | .str (.str (.str (.str (.str .anonymous "Amcc") "Gen") "Empty") _) s => s == "rep_zero"
  | _ => false

def checked (n : Name) : Bool :=
  (`Amcc.Gen).isPrefixOf n || (`Amcc.Logic).isPrefixOf n || (`Generated).isPrefixOf n
    || spanSpecs.contains n || spanLibSpecs.contains n || bitLibSpecs.contains n
    || extContainerSpecs.contains n

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#statements" : command => do
  let env ← getEnv
  let thms := env.constants.toList.filterMap (fun (n, ci) =>
    match ci with
    | .thmInfo _ => if checked n && !n.isInternal then some n else none
    | _ => none)
  let thms := thms.toArray.qsort (fun a b => a.toString < b.toString)
  let mut bad := 0
  for n in thms do
    let axs ← collectAxioms n
    for a in axs do
      unless stdAxioms.contains a do
        IO.println s!"AXIOM {a} in {n}"
        bad := bad + 1
  for n in thms do
    if isSpec n then
      let some ci := env.find? n | continue
      let fmt ← liftTermElabM <| withOptions (fun o => o.setNat `format.width 100) (ppExpr ci.type)
      IO.println s!"{n} :\n  {fmt.pretty 100 2}\n"
  IO.eprintln s!"statements: {thms.size} theorems checked for axioms, {bad} bad"

#statements
