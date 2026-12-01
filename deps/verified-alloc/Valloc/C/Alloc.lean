import Valloc.C.Syntax

/-!
# `alloc.h`'s functions, as terms

The generated section of `alloc.h` is printed from `allocSections`
(`Valloc.C.Print`). The refinement proofs are about these terms.
-/

namespace Valloc.C

namespace Dsl

def v (x : String) : Exp := .var x
def u (n : Nat) : Exp := .lit .w32 n
def z (n : Nat) : Exp := .lit .w64 n

scoped infixl:70 " *ᶜ " => Exp.bin BinOp.mul
scoped infixl:70 " /ᶜ " => Exp.bin BinOp.div
scoped infixl:70 " %ᶜ " => Exp.bin BinOp.mod
scoped infixl:65 " +ᶜ " => Exp.bin BinOp.add
scoped infixl:65 " -ᶜ " => Exp.bin BinOp.sub
scoped infixl:60 " <<ᶜ " => Exp.bin BinOp.shl
scoped infixl:60 " >>ᶜ " => Exp.bin BinOp.shr
scoped infix:50 " <ᶜ " => Exp.bin BinOp.lt
scoped infix:50 " <=ᶜ " => Exp.bin BinOp.le
scoped infix:50 " >ᶜ " => Exp.bin BinOp.gt
scoped infix:50 " >=ᶜ " => Exp.bin BinOp.ge
scoped infix:48 " ==ᶜ " => Exp.bin BinOp.eq
scoped infix:48 " !=ᶜ " => Exp.bin BinOp.ne
scoped infixl:46 " &ᶜ " => Exp.bin BinOp.band
scoped infixl:45 " ^ᶜ " => Exp.bin BinOp.bxor
scoped infixl:44 " |ᶜ " => Exp.bin BinOp.bor
scoped infixl:35 " &&ᶜ " => Exp.bin BinOp.land
scoped infixl:30 " ||ᶜ " => Exp.bin BinOp.lor
scoped prefix:max "~ᶜ" => Exp.un UnOp.bnot
scoped infixl:65 " +ₚ " => Exp.padd
scoped infixl:65 " -ₚ " => Exp.psub

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

/-- `if (c) { a }` -/
def when (c : Exp) (a : List Stmt) : Stmt := .ite c (seqs a) .skip
/-- `if (c) { a } else { b }` -/
def ifelse (c : Exp) (a b : List Stmt) : Stmt := .ite c (seqs a) (seqs b)
def callE (f : String) (args : List Exp) : Exp := .call f args
def callS (f : String) (args : List Exp) : Stmt := .call none f args
def declCall (t : Ty) (x f : String) (args : List Exp) : Stmt := .call (some (some t, x)) f args
def setCall (x f : String) (args : List Exp) : Stmt := .call (some (none, x)) f args

-- the macro constants of alloc.h
def SL_LOG2 : Exp := .named "TLSF_SL_LOG2" .w32 5
def SL_COUNT : Exp := .named "TLSF_SL_COUNT" .w32 32
def FL_SHIFT : Exp := .named "TLSF_FL_SHIFT" .w32 7
def FL_COUNT : Exp := .named "TLSF_FL_COUNT" .w32 24
def CLASSES : Exp := .named "TLSF_CLASSES" .w32 768
def NONE : Exp := .named "TLSF_NONE" .w32 768
def SMALL : Exp := .named "TLSF_SMALL" .w64 128
def HDR : Exp := .named "TLSF_HDR" .w64 16
def BLOCK_MIN : Exp := .named "TLSF_BLOCK_MIN" .w64 16
def GRANULE : Exp := .named "TLSF_GRANULE" .w64 8
def MAX_REGION : Exp := .named "TLSF_MAX_REGION" .w64 (2 ^ 30)
def MAX_REQUEST : Exp := .named "TLSF_MAX_REQUEST" .w64 (2 ^ 30)
def FREE_BIT : Exp := .named "TLSF_FREE_BIT" .w64 1
def PREV_BIT : Exp := .named "TLSF_PREV_BIT" .w64 2
def FLAG_BITS : Exp := .named "TLSF_FLAG_BITS" .w64 3
def OFF_PREV : Exp := .named "TLSF_OFF_PREV" .w64 0
def OFF_SIZE : Exp := .named "TLSF_OFF_SIZE" .w64 8
def OFF_NEXTF : Exp := .named "TLSF_OFF_NEXTF" .w64 16
def OFF_PREVF : Exp := .named "TLSF_OFF_PREVF" .w64 24

def h : Exp := v "h"
def b : Exp := v "b"
def p : Exp := v "p"
def fld (o : Exp) (f : Field) : Exp := .field o f
def elt (o : Exp) (f : Field) (i : Exp) : Exp := .elem o f i
def u32 (e : Exp) : Exp := .cast .w32 e
def u64 (e : Exp) : Exp := .cast .w64 e

end Dsl

open Dsl

/-! ## Block headers -/

def fSize : Fn :=
  { name := "tlsf_size", ret := .u64, params := [(.bytes, "b")], body := .skip,
    result := some (.ld b OFF_SIZE &ᶜ ~ᶜFLAG_BITS) }

def fIsFree : Fn :=
  { name := "tlsf_is_free", ret := .u64, params := [(.bytes, "b")], body := .skip,
    result := some (.ld b OFF_SIZE &ᶜ FREE_BIT) }

def fIsPrevFree : Fn :=
  { name := "tlsf_is_prev_free", ret := .u64, params := [(.bytes, "b")], body := .skip,
    result := some (.ld b OFF_SIZE &ᶜ PREV_BIT) }

def fNext : Fn :=
  { name := "tlsf_next", ret := .bytes, params := [(.bytes, "b")], body := .skip,
    result := some (b +ₚ (HDR +ᶜ callE "tlsf_size" [b])) }

def fSetSize : Fn :=
  { name := "tlsf_set_size", ret := .void, params := [(.bytes, "b"), (.u64, "s")],
    body := .st b OFF_SIZE (v "s" |ᶜ (.ld b OFF_SIZE &ᶜ FLAG_BITS)), result := none }

def fSetBits : Fn :=
  { name := "tlsf_set_bits", ret := .void, params := [(.bytes, "b"), (.u64, "bits")],
    body := .st b OFF_SIZE (.ld b OFF_SIZE |ᶜ v "bits"), result := none }

def fClearBits : Fn :=
  { name := "tlsf_clear_bits", ret := .void, params := [(.bytes, "b"), (.u64, "bits")],
    body := .st b OFF_SIZE (.ld b OFF_SIZE &ᶜ ~ᶜ(v "bits")), result := none }

def fMarkFree : Fn :=
  { name := "tlsf_mark_free", ret := .void, params := [(.bytes, "b")],
    body := seqs [callS "tlsf_set_bits" [callE "tlsf_next" [b], PREV_BIT],
                  callS "tlsf_set_bits" [b, FREE_BIT]], result := none }

def fMarkUsed : Fn :=
  { name := "tlsf_mark_used", ret := .void, params := [(.bytes, "b")],
    body := seqs [callS "tlsf_clear_bits" [callE "tlsf_next" [b], PREV_BIT],
                  callS "tlsf_clear_bits" [b, FREE_BIT]], result := none }

/-! ## Size classes -/

def fInsertClass : Fn :=
  { doc := "The class of a free block of s bytes: fl * 32 + sl.",
    name := "tlsf_insert_class", ret := .u32, params := [(.u64, "s")], body := .skip,
    result := some (.cond (v "s" <ᶜ SMALL) (u32 (v "s" /ᶜ z 4))
      (((.fls (v "s") -ᶜ (FL_SHIFT -ᶜ u 1)) *ᶜ SL_COUNT)
        +ᶜ (u32 (v "s" >>ᶜ (.fls (v "s") -ᶜ SL_LOG2)) ^ᶜ SL_COUNT))) }

def fSearchClass : Fn :=
  { doc := "The class a search for s bytes starts from: s rounded up to a class boundary.",
    name := "tlsf_search_class", ret := .u32, params := [(.u64, "s")], body := .skip,
    result := some (callE "tlsf_insert_class"
      [.cond (v "s" >=ᶜ SMALL) (v "s" +ᶜ ((z 1 <<ᶜ (.fls (v "s") -ᶜ SL_LOG2)) -ᶜ z 1)) (v "s")]) }

def fSearch : Fn :=
  { doc := "ci < TLSF_CLASSES. The first non-empty class at or above ci, or TLSF_NONE.",
    name := "tlsf_search", ret := .u32, params := [(.heap, "h"), (.u32, "ci")],
    body := seqs [
      .decl .u32 "r" NONE,
      .decl .u32 "fl" (v "ci" /ᶜ SL_COUNT),
      .decl .u32 "m" (elt h .sl_bitmap (v "fl") &ᶜ (~ᶜ(u 0) <<ᶜ (v "ci" %ᶜ SL_COUNT))),
      when (v "m" ==ᶜ u 0) [
        .decl .u32 "f" (fld h .fl_bitmap &ᶜ (~ᶜ(u 0) <<ᶜ (v "fl" +ᶜ u 1))),
        when (v "f" !=ᶜ u 0) [
          .assign "fl" (.ffs (v "f")),
          .assign "m" (elt h .sl_bitmap (v "fl"))]],
      when (v "m" !=ᶜ u 0) [.assign "r" ((v "fl" *ᶜ SL_COUNT) +ᶜ .ffs (v "m"))]],
    result := some (v "r") }

/-! ## Free lists -/

def fUnlink : Fn :=
  { name := "tlsf_unlink", ret := .void, params := [(.heap, "h"), (.bytes, "b"), (.u32, "ci")],
    body := seqs [
      .decl .bytes "p" (.ldp b OFF_PREVF),
      .decl .bytes "n" (.ldp b OFF_NEXTF),
      when (v "n" !=ᶜ .null) [.stp (v "n") OFF_PREVF p],
      when (p !=ᶜ .null) [.stp p OFF_NEXTF (v "n")],
      when (elt h .heads (v "ci") ==ᶜ b) [
        .sete h .heads (v "ci") (v "n"),
        when (v "n" ==ᶜ .null) [
          .decl .u32 "fl" (v "ci" /ᶜ SL_COUNT),
          .sete h .sl_bitmap (v "fl")
            (elt h .sl_bitmap (v "fl") &ᶜ ~ᶜ(u 1 <<ᶜ (v "ci" %ᶜ SL_COUNT))),
          when (elt h .sl_bitmap (v "fl") ==ᶜ u 0) [
            .setf h .fl_bitmap (fld h .fl_bitmap &ᶜ ~ᶜ(u 1 <<ᶜ v "fl"))]]]],
    result := none }

def fLink : Fn :=
  { name := "tlsf_link", ret := .void, params := [(.heap, "h"), (.bytes, "b"), (.u32, "ci")],
    body := seqs [
      .decl .bytes "c" (elt h .heads (v "ci")),
      .decl .u32 "fl" (v "ci" /ᶜ SL_COUNT),
      .stp b OFF_NEXTF (v "c"),
      .stp b OFF_PREVF .null,
      when (v "c" !=ᶜ .null) [.stp (v "c") OFF_PREVF b],
      .sete h .heads (v "ci") b,
      .setf h .fl_bitmap (fld h .fl_bitmap |ᶜ (u 1 <<ᶜ v "fl")),
      .sete h .sl_bitmap (v "fl") (elt h .sl_bitmap (v "fl") |ᶜ (u 1 <<ᶜ (v "ci" %ᶜ SL_COUNT)))],
    result := none }

def fRemove : Fn :=
  { name := "tlsf_remove", ret := .void, params := [(.heap, "h"), (.bytes, "b")],
    body := callS "tlsf_unlink" [h, b, callE "tlsf_insert_class" [callE "tlsf_size" [b]]],
    result := none }

def fInsert : Fn :=
  { name := "tlsf_insert", ret := .void, params := [(.heap, "h"), (.bytes, "b")],
    body := callS "tlsf_link" [h, b, callE "tlsf_insert_class" [callE "tlsf_size" [b]]],
    result := none }

/-! ## Split and merge -/

def fTrimLeading : Fn :=
  { doc := "b is free, unlinked, size(b) >= gap + 16; gap >= 32. Returns the block\n" ++
      "at b + gap; b keeps gap - 16 bytes and goes back on its free list.",
    name := "tlsf_trim_leading", ret := .bytes,
    params := [(.heap, "h"), (.bytes, "b"), (.u64, "gap")],
    body := seqs [
      .decl .bytes "r" (b +ₚ v "gap"),
      .st (v "r") OFF_SIZE ((callE "tlsf_size" [b] -ᶜ v "gap") |ᶜ FREE_BIT |ᶜ PREV_BIT),
      .stp (v "r") OFF_PREV b,
      callS "tlsf_set_size" [b, v "gap" -ᶜ HDR],
      .stp (callE "tlsf_next" [v "r"]) OFF_PREV (v "r"),
      callS "tlsf_insert" [h, b]],
    result := some (v "r") }

def fTrimTrailing : Fn :=
  { doc := "b is free and unlinked; split off what lies beyond s bytes if it can\n" ++
      "hold a block.",
    name := "tlsf_trim_trailing", ret := .void,
    params := [(.heap, "h"), (.bytes, "b"), (.u64, "s")],
    body := when (callE "tlsf_size" [b] >=ᶜ (v "s" +ᶜ HDR +ᶜ BLOCK_MIN)) [
      .decl .bytes "r" (b +ₚ (HDR +ᶜ v "s")),
      .st (v "r") OFF_SIZE ((callE "tlsf_size" [b] -ᶜ (v "s" +ᶜ HDR)) |ᶜ FREE_BIT),
      .stp (v "r") OFF_PREV b,
      callS "tlsf_set_size" [b, v "s"],
      .stp (callE "tlsf_next" [v "r"]) OFF_PREV (v "r"),
      callS "tlsf_insert" [h, v "r"]],
    result := none }

def fAbsorb : Fn :=
  { doc := "p is the physical predecessor of b; both free. p takes b's bytes.",
    name := "tlsf_absorb", ret := .void, params := [(.bytes, "p"), (.bytes, "b")],
    body := seqs [
      callS "tlsf_set_size" [p, callE "tlsf_size" [p] +ᶜ callE "tlsf_size" [b] +ᶜ HDR],
      .stp (callE "tlsf_next" [p]) OFF_PREV p],
    result := none }

/-! ## Regions -/

def fAddRegion : Fn :=
  { name := "tlsf_add_region", ret := .u32,
    params := [(.heap, "h"), (.voidp, "mem"), (.u64, "bytes")],
    body := seqs [
      .decl .u32 "ok" (u 0),
      when ((v "mem" !=ᶜ .null) &&ᶜ (v "bytes" <=ᶜ MAX_REGION)) [
        .decl .u64 "pad" ((GRANULE -ᶜ .low (v "mem") (GRANULE -ᶜ z 1)) &ᶜ (GRANULE -ᶜ z 1)),
        when (v "bytes" >=ᶜ (v "pad" +ᶜ (HDR +ᶜ BLOCK_MIN +ᶜ HDR))) [
          .decl .bytes "b" (.pcast .bytes (v "mem") +ₚ v "pad"),
          .decl .u64 "s" (((v "bytes" -ᶜ v "pad") &ᶜ ~ᶜ(GRANULE -ᶜ z 1)) -ᶜ (HDR +ᶜ HDR)),
          .decl .bytes "e" (b +ₚ (HDR +ᶜ v "s")),
          .stp b OFF_PREV .null,
          .st b OFF_SIZE (v "s" |ᶜ FREE_BIT),
          .stp (v "e") OFF_PREV b,
          .st (v "e") OFF_SIZE PREV_BIT,
          callS "tlsf_insert" [h, b]],
        .assign "ok" (u 1)]],
    result := some (v "ok") }

/-! ## Allocate and free -/

def fAdjust : Fn :=
  { name := "tlsf_adjust", ret := .u64, params := [(.u64, "n")], body := .skip,
    result := some (.cond (((v "n" +ᶜ z 7) &ᶜ ~ᶜ(z 7)) <ᶜ BLOCK_MIN) BLOCK_MIN
      ((v "n" +ᶜ z 7) &ᶜ ~ᶜ(z 7))) }

def fFit : Fn :=
  { doc := "One attempt over the current regions. s = adjust(n), t = need(n, al).",
    name := "tlsf_fit", ret := .bytes,
    params := [(.heap, "h"), (.u64, "s"), (.u64, "t"), (.u64, "al")],
    body := seqs [
      .decl .bytes "res" .null,
      .decl .u32 "ci" (callE "tlsf_search_class" [v "t"]),
      when (v "ci" <ᶜ CLASSES) [
        declCall .u32 "f" "tlsf_search" [h, v "ci"],
        when (v "f" !=ᶜ NONE) [
          .decl .bytes "b" (elt h .heads (v "f")),
          callS "tlsf_unlink" [h, b, v "f"],
          when (v "al" >ᶜ GRANULE) [
            .decl .u64 "m" (v "al" -ᶜ z 1),
            .decl .u64 "gap" (z 32 +ᶜ ((v "al" -ᶜ ((.low (b +ₚ HDR) (v "m") +ᶜ z 32) &ᶜ v "m"))
              &ᶜ v "m")),
            setCall "b" "tlsf_trim_leading" [h, b, v "gap"]],
          callS "tlsf_trim_trailing" [h, b, v "s"],
          callS "tlsf_mark_used" [b],
          .assign "res" (b +ₚ HDR)]]],
    result := some (v "res") }

def fGrow : Fn :=
  { doc := "Ask the region source for a region that holds a request of t bytes.",
    name := "tlsf_grow", ret := .u32, params := [(.heap, "h"), (.u64, "t")],
    body := seqs [
      .decl .u32 "ok" (u 0),
      .decl .u64 "bytes" (v "t" +ᶜ (v "t" >>ᶜ u 5) +ᶜ z 64),
      when (v "bytes" <ᶜ fld h .grow_bytes) [.assign "bytes" (fld h .grow_bytes)],
      when (v "bytes" >ᶜ MAX_REGION) [.assign "bytes" MAX_REGION],
      .icall (some (some .voidp, "mem")) (fld h .src) [fld h .src_ctx, v "bytes"],
      when (v "mem" !=ᶜ .null) [setCall "ok" "tlsf_add_region" [h, v "mem", v "bytes"]]],
    result := some (v "ok") }

def fAlloc : Fn :=
  { doc := "n bytes aligned to al (a power of two). NULL on failure.",
    name := "tlsf_alloc", ret := .voidp, params := [(.heap, "h"), (.u64, "n"), (.u64, "al")],
    body := seqs [
      .decl .bytes "res" .null,
      when ((v "n" !=ᶜ z 0) &&ᶜ (v "al" !=ᶜ z 0) &&ᶜ ((v "al" &ᶜ (v "al" -ᶜ z 1)) ==ᶜ z 0)
          &&ᶜ (v "n" <=ᶜ MAX_REQUEST) &&ᶜ (v "al" <=ᶜ (MAX_REQUEST -ᶜ v "n"))) [
        .decl .u64 "s" (callE "tlsf_adjust" [v "n"]),
        .decl .u64 "t" (.cond (v "al" >ᶜ GRANULE) (v "s" +ᶜ v "al" +ᶜ z 24) (v "s")),
        setCall "res" "tlsf_fit" [h, v "s", v "t", v "al"],
        when ((v "res" ==ᶜ .null) &&ᶜ (fld h .src !=ᶜ .null)) [
          declCall .u32 "g" "tlsf_grow" [h, v "t"],
          when (v "g" !=ᶜ u 0) [setCall "res" "tlsf_fit" [h, v "s", v "t", v "al"]]]]],
    result := some (v "res") }

def fMergePrev : Fn :=
  { doc := "Merge a block being freed with the previous block if that is free.\n" ++
      "Returns the merged block.",
    name := "tlsf_merge_prev", ret := .bytes, params := [(.heap, "h"), (.bytes, "b")],
    body := seqs [
      .decl .bytes "r" b,
      when (callE "tlsf_is_prev_free" [b] !=ᶜ z 0) [
        .decl .bytes "q" (.ldp b OFF_PREV),
        callS "tlsf_remove" [h, v "q"],
        callS "tlsf_absorb" [v "q", b],
        .assign "r" (v "q")]],
    result := some (v "r") }

def fMergeNext : Fn :=
  { doc := "Merge a block being freed with the next block if that is free.",
    name := "tlsf_merge_next", ret := .void, params := [(.heap, "h"), (.bytes, "b")],
    body := seqs [
      .decl .bytes "n" (callE "tlsf_next" [b]),
      when ((callE "tlsf_size" [v "n"] !=ᶜ z 0) &&ᶜ (callE "tlsf_is_free" [v "n"] !=ᶜ z 0)) [
        callS "tlsf_remove" [h, v "n"],
        callS "tlsf_absorb" [b, v "n"]]],
    result := none }

def fFree : Fn :=
  { name := "tlsf_free", ret := .void, params := [(.heap, "h"), (.voidp, "p")],
    body := when (p !=ᶜ .null) [
      .decl .bytes "b" (.pcast .bytes p -ₚ HDR),
      callS "tlsf_mark_free" [b],
      setCall "b" "tlsf_merge_prev" [h, b],
      callS "tlsf_merge_next" [h, b],
      callS "tlsf_insert" [h, b]],
    result := none }

def fBlockSize : Fn :=
  { doc := "Usable bytes of a block returned by tlsf_alloc.",
    name := "tlsf_block_size", ret := .u64, params := [(.voidp, "p")], body := .skip,
    result := some (callE "tlsf_size" [.pcast .bytes p -ₚ HDR]) }

def fInit : Fn :=
  { doc := "src may be NULL (never grow); grow_bytes 0 means 1 GiB.",
    name := "tlsf_init", ret := .void,
    params := [(.heap, "h"), (.srcfn, "src"), (.voidp, "ctx"), (.u64, "grow_bytes")],
    body := seqs [
      .setf h .fl_bitmap (u 0),
      .loop "i" .w32 FL_COUNT (.sete h .sl_bitmap (v "i") (u 0)),
      .loop "i" .w32 CLASSES (.sete h .heads (v "i") .null),
      .setf h .src (v "src"),
      .setf h .src_ctx (v "ctx"),
      .setf h .grow_bytes (.cond (v "grow_bytes" ==ᶜ z 0) MAX_REGION (v "grow_bytes"))],
    result := none }

def fChunkAlloc : Fn :=
  { name := "tlsf_chunk_alloc_", ret := .voidp,
    params := [(.voidp, "ctx"), (.u64, "bytes"), (.u64, "align")],
    body := declCall .voidp "r" "tlsf_alloc" [.pcast .heap (v "ctx"), v "bytes", v "align"],
    result := some (v "r") }

def fChunkFree : Fn :=
  { name := "tlsf_chunk_free_", ret := .void, params := [(.voidp, "ctx"), (.voidp, "p")],
    body := callS "tlsf_free" [.pcast .heap (v "ctx"), p], result := none }

/-! ## Pool -/

def fChunkBytes : Fn :=
  { name := "pool_chunk_bytes", ret := .u64, params := [(.pool, "p")], body := .skip,
    result := some ((fld p .rows *ᶜ fld p .row_size) +ᶜ z 8) }

def fNewChunk : Fn :=
  { doc := "Take a chunk and link it into the chunk list. NULL on failure.",
    name := "pool_new_chunk", ret := .bytes, params := [(.pool, "p")],
    body := seqs [
      .icall (some (some .voidp, "m")) (fld p .src_alloc)
        [fld p .ctx, callE "pool_chunk_bytes" [p], fld p .row_align],
      .decl .bytes "c" (.pcast .bytes (v "m")),
      when (v "c" !=ᶜ .null) [
        .stp (v "c") (fld p .rows *ᶜ fld p .row_size) (fld p .chunks),
        .setf p .chunks (v "c"),
        .setf p .nchunks (fld p .nchunks +ᶜ z 1)]],
    result := some (v "c") }

def fPoolSetup : Fn :=
  { doc := "row_align a power of two; rows >= 1. row_size is rounded up to a\n" ++
      "multiple of max(8, row_align). 1 on success, 0 on bad parameters.",
    name := "pool_setup", ret := .u32,
    params := [(.pool, "p"), (.u64, "row_size"), (.u64, "row_align"), (.u64, "rows")],
    body := seqs [
      .decl .u32 "ok" (u 0),
      .decl .u64 "a" (.cond (v "row_align" <ᶜ z 8) (z 8) (v "row_align")),
      .setf p .free_head .null,
      .setf p .cur .null,
      .setf p .next (z 0),
      .setf p .chunks .null,
      .setf p .nchunks (z 0),
      .setf p .row_size (z 0),
      .setf p .row_align (v "a"),
      .setf p .rows (z 0),
      when (((v "a" &ᶜ (v "a" -ᶜ z 1)) ==ᶜ z 0) &&ᶜ (v "a" <=ᶜ MAX_REQUEST)
          &&ᶜ (v "row_size" <=ᶜ MAX_REQUEST) &&ᶜ (v "rows" !=ᶜ z 0)
          &&ᶜ (v "rows" <=ᶜ MAX_REQUEST)) [
        .decl .u64 "r" ((v "row_size" +ᶜ (v "a" -ᶜ z 1)) &ᶜ ~ᶜ(v "a" -ᶜ z 1)),
        when (v "r" ==ᶜ z 0) [.assign "r" (v "a")],
        when (v "r" <=ᶜ (MAX_REQUEST /ᶜ v "rows")) [
          .setf p .row_size (v "r"),
          .setf p .rows (v "rows"),
          .assign "ok" (u 1)]]],
    result := some (v "ok") }

def fPoolAlloc : Fn :=
  { name := "pool_alloc", ret := .voidp, params := [(.pool, "p")],
    body := seqs [
      .decl .bytes "r" .null,
      .ite (fld p .free_head !=ᶜ .null)
        (seqs [
          .assign "r" (fld p .free_head),
          .setf p .free_head (.ldp (v "r") (z 0))])
        (.ite ((fld p .cur !=ᶜ .null) &&ᶜ (fld p .next <ᶜ fld p .rows))
          (seqs [
            .assign "r" (fld p .cur +ₚ (fld p .next *ᶜ fld p .row_size)),
            .setf p .next (fld p .next +ᶜ z 1)])
          (when (fld p .rows !=ᶜ z 0) [
            declCall .bytes "c" "pool_new_chunk" [p],
            when (v "c" !=ᶜ .null) [
              .setf p .cur (v "c"),
              .setf p .next (z 1),
              .assign "r" (v "c")]]))],
    result := some (v "r") }

def fPoolFree : Fn :=
  { name := "pool_free", ret := .void, params := [(.pool, "p"), (.voidp, "row")],
    body := when (v "row" !=ᶜ .null) [
      .stp (.pcast .bytes (v "row")) (z 0) (fld p .free_head),
      .setf p .free_head (.pcast .bytes (v "row"))],
    result := none }

def fPoolAvailUpto : Fn :=
  { doc := "Rows the pool can hand out without the source, counting at most k\n" ++
      "free rows: the rest of the current chunk plus the free list.",
    name := "pool_avail_upto", ret := .u64, params := [(.pool, "p"), (.u64, "k")],
    body := seqs [
      .decl .u64 "a" (.cond (fld p .cur !=ᶜ .null) (fld p .rows -ᶜ fld p .next) (z 0)),
      .decl .bytes "q" (fld p .free_head),
      .loop "i" .w64 (v "k") (when (v "q" !=ᶜ .null) [
        .assign "a" (v "a" +ᶜ z 1),
        .assign "q" (.ldp (v "q") (z 0))])],
    result := some (v "a") }

def fPoolAvail : Fn :=
  { doc := "Rows the pool can hand out without the source (walks the free list).",
    name := "pool_avail", ret := .u64, params := [(.pool, "p")],
    body := declCall .u64 "a" "pool_avail_upto" [p, fld p .nchunks *ᶜ fld p .rows],
    result := some (v "a") }

def fPoolReserve : Fn :=
  { doc := "Make at least k rows available without the source. 1, or 0 if the\n" ++
      "source failed (chunks taken before the failure are kept).",
    name := "pool_reserve", ret := .u32, params := [(.pool, "p"), (.u64, "k")],
    body := seqs [
      .decl .u32 "ok" (u 1),
      declCall .u64 "a" "pool_avail_upto" [p, v "k"],
      when (v "k" >ᶜ v "a") [
        ifelse (fld p .rows ==ᶜ z 0) [.assign "ok" (u 0)] [
          .decl .u64 "m" ((v "k" -ᶜ v "a" +ᶜ (fld p .rows -ᶜ z 1)) /ᶜ fld p .rows),
          .loop "i" .w64 (v "m") (when (v "ok" !=ᶜ u 0) [
            declCall .bytes "c" "pool_new_chunk" [p],
            ifelse (v "c" ==ᶜ .null) [.assign "ok" (u 0)] [
              .loop "j" .w64 (fld p .rows) (seqs [
                .decl .bytes "r" (v "c" +ₚ ((fld p .rows -ᶜ z 1 -ᶜ v "j") *ᶜ fld p .row_size)),
                .stp (v "r") (z 0) (fld p .free_head),
                .setf p .free_head (v "r")])]])]]],
    result := some (v "ok") }

def fPoolDestroy : Fn :=
  { doc := "Return every chunk to the source; the pool is empty afterwards.",
    name := "pool_destroy", ret := .void, params := [(.pool, "p")],
    body := seqs [
      .decl .u64 "n" (fld p .nchunks),
      .loop "i" .w64 (v "n") (seqs [
        .decl .bytes "c" (fld p .chunks),
        .setf p .chunks (.ldp (v "c") (fld p .rows *ᶜ fld p .row_size)),
        .icall none (fld p .src_free) [fld p .ctx, v "c"]]),
      .setf p .free_head .null,
      .setf p .cur .null,
      .setf p .next (z 0),
      .setf p .chunks .null,
      .setf p .nchunks (z 0)],
    result := none }

/-- The generated section of `alloc.h`, section by section. -/
def allocSections : List (String × List Fn) :=
  [("Block headers", [fSize, fIsFree, fIsPrevFree, fNext, fSetSize, fSetBits, fClearBits,
      fMarkFree, fMarkUsed]),
   ("Size classes", [fInsertClass, fSearchClass, fSearch]),
   ("Free lists", [fUnlink, fLink, fRemove, fInsert]),
   ("Split and merge", [fTrimLeading, fTrimTrailing, fAbsorb]),
   ("Regions", [fAddRegion]),
   ("Allocate and free", [fAdjust, fFit, fGrow, fAlloc, fMergePrev, fMergeNext, fFree, fBlockSize,
      fInit]),
   ("The heap as a chunk source", [fChunkAlloc, fChunkFree]),
   ("Pool: rows of row_size bytes in chunks of rows rows, from a chunk source.\n" ++
    " * A chunk is rows * row_size bytes of rows, then one link word.",
    [fChunkBytes, fNewChunk, fPoolSetup, fPoolAlloc, fPoolFree, fPoolAvailUpto, fPoolAvail, fPoolReserve,
      fPoolDestroy])]

/-- The whole program. -/
def allocProg : List Fn := allocSections.flatMap (·.2)

end Valloc.C
