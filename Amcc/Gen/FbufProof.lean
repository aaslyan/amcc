import Amcc.Gen.VarlenProof
import Amcc.Gen.SpanLibMem
import Amcc.Templates.Fbuf
import Amcc.Templates.NameWf

/-!
# `Fbuf`: a byte buffer's calls

Card `fbuf`. A buffer `f` of capacity `K` is six fields on its row
(`Templates/Fbuf.lean`): `f_elems` (`K` bytes), `f_start`, `f_end`,
`f_msglen` (`u32`), `f_eof`, `f_msgvalid` (`bool`). It means an `FB`: the
valid bytes `elems[start, end)`, the end-of-input flag, and the current
message's length (`msg`, `none` when `msgvalid` is false). `Rep` ties them,
with `MsgOk`: a `Bytebuf`'s message is a prefix of the bytes, a `Linebuf`'s
is the bytes before the first `'\n'`.

Call specifications `init_spec`, `max_spec`, `n_spec`, `removeAll_spec`,
`shift_spec`, `skipBytes_spec`, `skipMsg_spec`, `writeAll_spec`,
`scanMsg_spec`, `getMsg_spec`, `msg_spec`; each writes only the six fields
(`Foot`). Laws and requirement properties after them.
-/

namespace Amcc.Gen.Fbuf

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Templates.Fbuf (Kind names initDef maxDef sizeDef removeAllDef shiftDef skipBytesDef
  skipMsgDef writeAllDef scanMsgDef getMsgDef msgDef)
open Amcc.Gen.Smallstr (SpanRep spanBytes cpy cpy_zero cpy_length cpy_succ cpy_get_lt cpy_get_ge
  cpy_take spanBytes_length spanBytes_getD resolve_rowFld ev_cond map_u8_inj readMem_append
  getPath_arrU8 prefix_of_overlaps path_ext x_set_fidx getElem?_map_u8')
open Amcc.Gen.SpanLib (findByte findByte_le findByte_getElem findByte_first findByte_eq_length)

abbrev Str := List UInt8

/-! ## Names -/

def fE (fld : Ident) : Ident := fld ++ "_elems"
def fS (fld : Ident) : Ident := fld ++ "_start"
def fT (fld : Ident) : Ident := fld ++ "_end"
def fL (fld : Ident) : Ident := fld ++ "_msglen"
def fF (fld : Ident) : Ident := fld ++ "_eof"
def fV (fld : Ident) : Ident := fld ++ "_msgvalid"

section ne
variable (fld : Ident)
open Templates.NameWf (append_ne_rev)
theorem ne_ES : fE fld ≠ fS fld := append_ne_rev (by decide)
theorem ne_ET : fE fld ≠ fT fld := append_ne_rev (by decide)
theorem ne_EL : fE fld ≠ fL fld := append_ne_rev (by decide)
theorem ne_EF : fE fld ≠ fF fld := append_ne_rev (by decide)
theorem ne_EV : fE fld ≠ fV fld := append_ne_rev (by decide)
theorem ne_ST : fS fld ≠ fT fld := append_ne_rev (by decide)
theorem ne_SL : fS fld ≠ fL fld := append_ne_rev (by decide)
theorem ne_SF : fS fld ≠ fF fld := append_ne_rev (by decide)
theorem ne_SV : fS fld ≠ fV fld := append_ne_rev (by decide)
theorem ne_TL : fT fld ≠ fL fld := append_ne_rev (by decide)
theorem ne_TF : fT fld ≠ fF fld := append_ne_rev (by decide)
theorem ne_TV : fT fld ≠ fV fld := append_ne_rev (by decide)
theorem ne_LF : fL fld ≠ fF fld := append_ne_rev (by decide)
theorem ne_LV : fL fld ≠ fV fld := append_ne_rev (by decide)
theorem ne_FV : fF fld ≠ fV fld := append_ne_rev (by decide)
end ne

/-! ## The model -/

/-- What a buffer means: its valid bytes, the end-of-input flag, and the
current message's length. -/
structure FB where
  bytes : Str
  eof : Bool
  msg : Option Nat
  deriving DecidableEq, Repr

/-- The current message is well formed: a prefix of the bytes; for a
`Linebuf`, the bytes before the first `'\n'`, which is there. -/
def MsgOk (k : Kind) (w : Str) : Option Nat → Prop
  | none => True
  | some n => match k with
    | .bytebuf => n ≤ w.length
    | .linebuf => n < w.length ∧ n = findByte 10 w

/-- The bytes `[s, e)` of `bs`. -/
def win (bs : Str) (s e : Nat) : Str := (bs.drop s).take (e - s)

def msgOf (mv : Bool) (ml : UInt32) : Option Nat := if mv then some ml.toNat else none

/-- The six fields' values. -/
structure Raw (fld : Ident) (m : Mem) (o : Path) (bs : Str) (s e ml : UInt32) (ev mv : Bool) :
    Prop where
  elems : rdP m o (fE fld) = some (.arr (bs.map .u8))
  start : rdP m o (fS fld) = some (.u32 s)
  stop : rdP m o (fT fld) = some (.u32 e)
  msglen : rdP m o (fL fld) = some (.u32 ml)
  eof : rdP m o (fF fld) = some (.bool ev)
  msgvalid : rdP m o (fV fld) = some (.bool mv)

/-- **The row at `o` holds the buffer `v`**, with its valid bytes from `s`. -/
def RepAt (fld : Ident) (K : Nat) (k : Kind) (m : Mem) (o : Path) (v : FB) (s : UInt32) : Prop :=
  ∃ (bs : Str) (e ml : UInt32) (mv : Bool), Raw fld m o bs s e ml v.eof mv ∧
    bs.length = K ∧ s.toNat ≤ e.toNat ∧ e.toNat ≤ K ∧ v.bytes = win bs s.toNat e.toNat ∧
    v.msg = msgOf mv ml ∧ MsgOk k v.bytes v.msg

/-- **The row at `o` holds the buffer `v`.** -/
def Rep (fld : Ident) (K : Nat) (k : Kind) (m : Mem) (o : Path) (v : FB) : Prop :=
  ∃ s, RepAt fld K k m o v s

/-- What the calls write: the six fields. -/
def Foot (o : Path) (fld : Ident) (q : Path) : Prop :=
  q = fldPath o (fE fld) ∨ q = fldPath o (fS fld) ∨ q = fldPath o (fT fld) ∨
    q = fldPath o (fL fld) ∨ q = fldPath o (fF fld) ∨ q = fldPath o (fV fld)

/-! ## Writing one field -/

section raw
variable {fld : Ident} {m : Mem} {o : Path} {bs : Str} {s e ml : UInt32} {ev mv : Bool}

theorem rd_ne {f g : Ident} (h : g ≠ f) (w : Value) : rdP (wrP m o f w) o g = rdP m o g :=
  rdP_wrP_fld _ _ h _

theorem rd_self {f : Ident} {w0 : Value} (h : rdP m o f = some w0) (w : Value) :
    rdP (wrP m o f w) o f = some w := rdP_wrP_self (by rw [h]; rfl) _

theorem Raw.wrE (h : Raw fld m o bs s e ml ev mv) (bs' : Str) :
    Raw fld (wrP m o (fE fld) (.arr (bs'.map .u8))) o bs' s e ml ev mv :=
  ⟨rd_self h.elems _, by rw [rd_ne (ne_ES fld).symm]; exact h.start,
    by rw [rd_ne (ne_ET fld).symm]; exact h.stop, by rw [rd_ne (ne_EL fld).symm]; exact h.msglen,
    by rw [rd_ne (ne_EF fld).symm]; exact h.eof, by rw [rd_ne (ne_EV fld).symm]; exact h.msgvalid⟩

theorem Raw.wrS (h : Raw fld m o bs s e ml ev mv) (s' : UInt32) :
    Raw fld (wrP m o (fS fld) (.u32 s')) o bs s' e ml ev mv :=
  ⟨by rw [rd_ne (ne_ES fld)]; exact h.elems, rd_self h.start _,
    by rw [rd_ne (ne_ST fld).symm]; exact h.stop, by rw [rd_ne (ne_SL fld).symm]; exact h.msglen,
    by rw [rd_ne (ne_SF fld).symm]; exact h.eof, by rw [rd_ne (ne_SV fld).symm]; exact h.msgvalid⟩

theorem Raw.wrT (h : Raw fld m o bs s e ml ev mv) (e' : UInt32) :
    Raw fld (wrP m o (fT fld) (.u32 e')) o bs s e' ml ev mv :=
  ⟨by rw [rd_ne (ne_ET fld)]; exact h.elems, by rw [rd_ne (ne_ST fld)]; exact h.start,
    rd_self h.stop _, by rw [rd_ne (ne_TL fld).symm]; exact h.msglen,
    by rw [rd_ne (ne_TF fld).symm]; exact h.eof, by rw [rd_ne (ne_TV fld).symm]; exact h.msgvalid⟩

theorem Raw.wrL (h : Raw fld m o bs s e ml ev mv) (ml' : UInt32) :
    Raw fld (wrP m o (fL fld) (.u32 ml')) o bs s e ml' ev mv :=
  ⟨by rw [rd_ne (ne_EL fld)]; exact h.elems, by rw [rd_ne (ne_SL fld)]; exact h.start,
    by rw [rd_ne (ne_TL fld)]; exact h.stop, rd_self h.msglen _,
    by rw [rd_ne (ne_LF fld).symm]; exact h.eof, by rw [rd_ne (ne_LV fld).symm]; exact h.msgvalid⟩

theorem Raw.wrF (h : Raw fld m o bs s e ml ev mv) (ev' : Bool) :
    Raw fld (wrP m o (fF fld) (.bool ev')) o bs s e ml ev' mv :=
  ⟨by rw [rd_ne (ne_EF fld)]; exact h.elems, by rw [rd_ne (ne_SF fld)]; exact h.start,
    by rw [rd_ne (ne_TF fld)]; exact h.stop, by rw [rd_ne (ne_LF fld)]; exact h.msglen,
    rd_self h.eof _, by rw [rd_ne (ne_FV fld).symm]; exact h.msgvalid⟩

theorem Raw.wrV (h : Raw fld m o bs s e ml ev mv) (mv' : Bool) :
    Raw fld (wrP m o (fV fld) (.bool mv')) o bs s e ml ev mv' :=
  ⟨by rw [rd_ne (ne_EV fld)]; exact h.elems, by rw [rd_ne (ne_SV fld)]; exact h.start,
    by rw [rd_ne (ne_TV fld)]; exact h.stop, by rw [rd_ne (ne_LV fld)]; exact h.msglen,
    by rw [rd_ne (ne_FV fld)]; exact h.eof, rd_self h.msgvalid _⟩

end raw

section foot
variable {fld : Ident} {o : Path} {m m' : Mem}
theorem PW.wE (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fE fld) w) := h.wrP (Or.inl rfl) w
theorem PW.wS (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fS fld) w) := h.wrP (Or.inr (Or.inl rfl)) w
theorem PW.wT (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fT fld) w) := h.wrP (Or.inr (Or.inr (Or.inl rfl))) w
theorem PW.wL (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fL fld) w) := h.wrP (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) w
theorem PW.wF (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fF fld) w) :=
  h.wrP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) w
theorem PW.wV (h : PWrites (Foot o fld) m m') (w : Value) :
    PWrites (Foot o fld) m (wrP m' o (fV fld) w) :=
  h.wrP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) w
end foot

/-! ## Arithmetic -/

theorem ofN {n : Nat} (h : n < 4294967296) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' h

theorem lt32 (x : UInt32) : x.toNat < 4294967296 := x.toNat_lt

theorem u32_sub {a b : UInt32} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)]

theorem u32_add {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt h

theorem win_length {bs : Str} {s e : Nat} (h : e ≤ bs.length) : (win bs s e).length = e - s := by
  simp only [win, List.length_take, List.length_drop]; omega

theorem win_drop {bs : Str} {s e k : Nat} (h : s + k ≤ e) :
    win bs (s + k) e = (win bs s e).drop k := by
  simp only [win, List.drop_take, List.drop_drop]
  congr 1; omega

theorem RepAt.length_le {fld : Ident} {K : Nat} {k : Kind} {m : Mem} {o : Path} {v : FB}
    {s : UInt32} (h : RepAt fld K k m o v s) : v.bytes.length ≤ K := by
  obtain ⟨bs, e, ml, mv, -, hl, h1, h2, hb, -⟩ := h
  rw [hb, win_length (by omega)]; omega

/-! ## `Init`, `Max`, `N`, `RemoveAll` -/

/-- The template's local and parameter names, unfolded, so frames read as
literals. -/
macro "fbnames" : tactic => `(tactic| try simp only [Templates.Fbuf.tmpA, Templates.Fbuf.tmpK,
  Templates.Fbuf.tmpN, Templates.Fbuf.tmpI, Templates.Fbuf.tmpJ, Templates.Fbuf.tmpS,
  Templates.Fbuf.tmpE, Templates.Fbuf.tmpM, Templates.Fbuf.parN, Templates.Fbuf.parS,
  Templates.Fbuf.parRow, Templates.Fbuf.rdv, Templates.Fbuf.rdf, Templates.Fbuf.rowFld,
  Templates.Fbuf.u32l, Templates.Fbuf.findByteFn])

variable {owner fld : Ident} {K : Nat} {p : Program}

/-- `Rep` from a `RepAt`. -/
theorem RepAt.rep {k : Kind} {m : Mem} {o : Path} {v : FB} {s : UInt32}
    (h : RepAt fld K k m o v s) : Rep fld K k m o v := ⟨s, h⟩

/-- **`Init()`**: from any readable state of the six fields (the array `K`
bytes), the buffer is empty, with no message and not at end of input. -/
theorem init_spec (hlk : lookupFun p (names owner fld).init = .ok (initDef (names owner fld) owner))
    (k : Kind) {m : Mem} {o : Path} {bs : Str} {s e ml : UInt32} {ev mv : Bool}
    (hR : Raw fld m o bs s e ml ev mv) (hl : bs.length = K) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).init [.ptr o] = .ok (m', none) ∧
      RepAt fld K k m' o ⟨[], false, none⟩ 0 ∧ PWrites (Foot o fld) m m' := by
  have hfr : buildFrame m (initDef (names owner fld) owner) [.ptr o] = .ok [("row", .ptr o)] := rfl
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => RepAt fld K k m' o ⟨[], false, none⟩ 0 ∧
      PWrites (Foot o fld) m m') hlk hfr rfl (by
    fbnames
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hR.start rfl) ?_
    have h1 := hR.wrS 0
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h1.stop rfl) ?_
    have h2 := h1.wrT 0
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h2.msglen rfl) ?_
    have h3 := h2.wrL 0
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h3.eof rfl) ?_
    have h4 := h3.wrF false
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h4.msgvalid rfl) ?_
    have h5 := h4.wrV false
    refine Amcc.Exec.ex_nil ⟨rfl, ⟨bs, 0, 0, false, h5, hl, by simp, by simp, by simp [win], rfl, trivial⟩, ?_⟩
    exact PW.wV (PW.wF (PW.wL (PW.wT (PW.wS (PWrites.refl _ m) _) _) _) _) _)
  exact ⟨m', hc, hP⟩

/-- **`Max()`**: the capacity. -/
theorem max_spec (hlk : lookupFun p (names owner fld).max = .ok (maxDef (names owner fld) K))
    (m : Mem) (d : Nat) :
    callAt p d m (names owner fld).max [] = .ok (m, some (.u32 (UInt32.ofNat K))) :=
  callAt_ret_read hlk rfl rfl rfl d

/-- **`N()`**: the number of valid bytes; memory unchanged. -/
theorem n_spec (hlk : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    callAt p d m (names owner fld).size [.ptr o]
      = .ok (m, some (.u32 (UInt32.ofNat v.bytes.length))) := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, -⟩ := hR
  have hv : UInt32.ofNat v.bytes.length = e - s := by
    rw [hb, win_length (by omega)]
    apply UInt32.toNat.inj
    rw [u32_sub h1, ofN (by have := lt32 e; omega)]
  rw [hv]
  exact callAt_ret_read hlk rfl rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.stop)
      (ev_pq (x := "row") rfl hr.start) rfl) d

/-- **`RemoveAll()`**: empty, no message; the end-of-input flag kept. -/
theorem removeAll_spec
    (hlk : lookupFun p (names owner fld).removeAll = .ok (removeAllDef (names owner fld) owner))
    {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).removeAll [.ptr o] = .ok (m', none) ∧
      RepAt fld K k m' o ⟨[], v.eof, none⟩ 0 ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, -⟩ := hR
  have hfr : buildFrame m (removeAllDef (names owner fld) owner) [.ptr o]
      = .ok [("row", .ptr o)] := rfl
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => RepAt fld K k m' o ⟨[], v.eof, none⟩ 0 ∧
      PWrites (Foot o fld) m m') hlk hfr rfl (by
    fbnames
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hr.start rfl) ?_
    have h1 := hr.wrS 0
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h1.stop rfl) ?_
    have h2 := h1.wrT 0
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl h2.msgvalid rfl) ?_
    have h3 := h2.wrV false
    refine Amcc.Exec.ex_nil ⟨rfl, ⟨bs, 0, ml, false, h3, hl, by simp, by simp, by simp [win], rfl, trivial⟩, ?_⟩
    exact PW.wV (PW.wT (PW.wS (PWrites.refl _ m) _) _) _)
  exact ⟨m', hc, hP⟩

/-! ## `SkipBytes`, `SkipMsg`, `Msg` -/

/-- `SkipBytes(n)` on the value. -/
def skipBytesM (v : FB) (n : Nat) : FB := ⟨v.bytes.drop n, v.eof, none⟩

/-- `SkipMsg()` on the value: past the message, and the `'\n'` of a line. -/
def skipMsgM (k : Kind) (v : FB) : FB :=
  match v.msg with
  | some n => ⟨v.bytes.drop (n + k.delim), v.eof, none⟩
  | none => v

/-- `SkipBytes`'s frame. -/
def frB (o : Path) (nv av kv : Value) : Env := [("row", .ptr o), ("n", nv), ("_a", av), ("_k", kv)]

theorem frB_set_a (o : Path) (nv av kv w : Value) : (frB o nv av kv).set "_a" w = frB o nv w kv := rfl
theorem frB_set_k (o : Path) (nv av kv w : Value) : (frB o nv av kv).set "_k" w = frB o nv av w := rfl

/-- **`SkipBytes(n)`**: the first `min n N` bytes dropped, no message. -/
theorem skipBytes_spec
    (hlk : lookupFun p (names owner fld).skipBytes = .ok (skipBytesDef (names owner fld) owner))
    (hK : K < 2 ^ 32) {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v)
    (n : UInt32) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).skipBytes [.ptr o, .u32 n] = .ok (m', none) ∧
      Rep fld K k m' o (skipBytesM v n.toNat) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, -⟩ := hR
  have hfr : buildFrame m (skipBytesDef (names owner fld) owner) [.ptr o, .u32 n]
      = .ok (frB o (.u32 n) (.u32 0) (.u32 0)) := rfl
  let kk : Nat := min (e.toNat - s.toNat) n.toNat
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => Rep fld K k m' o (skipBytesM v n.toNat) ∧
      PWrites (Foot o fld) m m') hlk hfr rfl (by
    fbnames
    refine Amcc.Exec.s_var rfl (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.stop)
      (ev_pq (x := "row") rfl hr.start) rfl) ?_
    rw [frB_set_a]
    have hlt : evalExpr (m.toStore (frB o (.u32 n) (.u32 (e - s)) (.u32 0)))
        (.bin .lt (.rd (.var "_a")) (.rd (.var "n"))) = .ok (.bool (decide (e.toNat - s.toNat < n.toNat))) := by
      refine (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl).trans ?_
      simp [UInt32.lt_iff_toNat_lt, u32_sub h1]
    refine Amcc.Exec.s_var rfl (w := .u32 (UInt32.ofNat kk)) ?_ ?_
    · rw [ev_cond hlt]
      by_cases h : e.toNat - s.toNat < n.toNat
      · simp only [h, decide_true, if_true]
        show evalExpr _ (.rd (.var "_a")) = _
        rw [ev_var rfl]; congr; apply UInt32.toNat.inj
        rw [u32_sub h1, ofN (by have := lt32 e; omega)]; omega
      · simp only [h, decide_false]
        show evalExpr _ (.rd (.var "n")) = _
        rw [ev_var rfl]; congr; apply UInt32.toNat.inj
        rw [ofN (by have := lt32 n; omega)]; omega
    have hk32 : (UInt32.ofNat kk).toNat = kk :=
      ofN (by have := lt32 n; omega)
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hr.start
      (w := .u32 (s + UInt32.ofNat kk))
      (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.start) (ev_var rfl) rfl)) ?_
    have r1 := hr.wrS (s + UInt32.ofNat kk)
    refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r1.msgvalid rfl) ?_
    have r2 := r1.wrV false
    have hs' : (s + UInt32.ofNat kk).toNat = s.toNat + kk := by
      rw [u32_add (by rw [hk32]; omega), hk32]
    refine Amcc.Exec.ex_nil ⟨rfl, ⟨_, bs, e, ml, false, r2, hl, by rw [hs']; omega, h2, ?_, rfl, trivial⟩,
      PW.wV (PW.wS (PWrites.refl _ m) _) _⟩
    show v.bytes.drop n.toNat = _
    have hw := win_length (bs := bs) (s := s.toNat) (e := e.toNat) (by omega)
    rw [hs', win_drop (by omega), ← hb]
    rw [← hb] at hw
    rcases Nat.le_total n.toNat (e.toNat - s.toNat) with hn | hn
    · rw [show kk = n.toNat from Nat.min_eq_right hn]
    · rw [show kk = e.toNat - s.toNat from Nat.min_eq_left hn, List.drop_of_length_le (by omega),
        List.drop_of_length_le (by omega)])
  exact ⟨m', hc, hP⟩

/-- A valid message, and the delimiter after a line, are within the bytes. -/
theorem msgOk_le {k : Kind} {w : Str} {n : Nat} (h : MsgOk k w (some n)) :
    n + k.delim ≤ w.length := by
  cases k with
  | bytebuf => simp only [MsgOk] at h; simp only [Kind.delim]; omega
  | linebuf => simp only [MsgOk] at h; simp only [Kind.delim]; omega

/-- **`SkipMsg()`**: past the message (and a line's `'\n'`), no message; nothing
when there is none. -/
theorem skipMsg_spec (k : Kind)
    (hlk : lookupFun p (names owner fld).skipMsg = .ok (skipMsgDef (names owner fld) owner k))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).skipMsg [.ptr o] = .ok (m', none) ∧
      Rep fld K k m' o (skipMsgM k v) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, hm, hok⟩ := hR
  have hfr : buildFrame m (skipMsgDef (names owner fld) owner k) [.ptr o]
      = .ok [("row", .ptr o)] := rfl
  obtain ⟨m', hc, hP⟩ := callAt_none (ss := [_]) (P := fun m' => Rep fld K k m' o (skipMsgM k v) ∧
      PWrites (Foot o fld) m m') hlk hfr rfl (by
    fbnames
    refine Amcc.Exec.ex_cond (ev_pq (x := "row") rfl hr.msgvalid) ?_
    cases mv with
    | false =>
      rw [if_neg (by decide)]
      refine Amcc.Exec.ex_skip (Amcc.Exec.ex_nil ⟨rfl, ?_, PWrites.refl _ m⟩)
      have : skipMsgM k v = v := by simp only [skipMsgM, hm, msgOf]; rfl
      rw [this]; exact ⟨s, bs, e, ml, false, hr, hl, h1, h2, hb, hm, hok⟩
    | true =>
      rw [if_pos rfl]
      have hsk : skipMsgM k v = ⟨v.bytes.drop (ml.toNat + k.delim), v.eof, none⟩ := by
        simp only [skipMsgM, hm, msgOf, if_true]
      rw [hsk]
      rw [hm] at hok
      have hle := msgOk_le hok
      rw [hb, win_length (by omega)] at hle
      refine Amcc.Exec.ex_blk ?_
      have hd : (UInt32.ofNat k.delim).toNat = k.delim := by cases k <;> rfl
      have hsum : (s + ml + UInt32.ofNat k.delim).toNat = s.toNat + (ml.toNat + k.delim) := by
        rw [u32_add (by rw [u32_add (by omega), hd]; have := lt32 e; omega),
          u32_add (by omega), hd]; omega
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hr.start (w := .u32 (s + ml + UInt32.ofNat k.delim))
        ?_) ?_
      · cases k with
        | bytebuf =>
          refine (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.start)
            (ev_pq (x := "row") rfl hr.msglen) rfl).trans ?_
          simp [Kind.delim]
        | linebuf =>
          exact ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide)
            (ev_pq (x := "row") rfl hr.start) (ev_pq (x := "row") rfl hr.msglen) rfl) rfl rfl
      have r1 := hr.wrS (s + ml + UInt32.ofNat k.delim)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r1.msgvalid rfl) ?_
      have r2 := r1.wrV false
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r2.msglen rfl) ?_
      have r3 := r2.wrL 0
      refine Amcc.Exec.ex_nil ⟨rfl, ⟨_, bs, e, 0, false, r3, hl, by rw [hsum]; omega, h2, ?_, rfl, trivial⟩,
        PW.wL (PW.wV (PW.wS (PWrites.refl _ m) _) _) _⟩
      show v.bytes.drop (ml.toNat + k.delim) = _
      rw [hsum, win_drop (by omega), hb])
  exact ⟨m', hc, hP⟩

/-- **`Msg()`**: a span reading the current message (empty when there is
none); memory unchanged. -/
theorem msg_spec (hlk : lookupFun p (names owner fld).msg = .ok (msgDef (names owner fld) owner))
    {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ P off, callAt p d m (names owner fld).msg [.ptr o]
        = .ok (m, some (.span P off (v.msg.getD 0))) ∧
      SpanRep m P off (v.msg.getD 0) (v.bytes.take (v.msg.getD 0)) := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, hm, hok⟩ := hR
  have hx : (m.toStore [("row", .ptr o)]).getLocal "row" = some (.ptr o) := rfl
  have hP : (m.toStore [("row", .ptr o)]).readPath (fldPath o (fE fld))
      = some (.arr (bs.map .u8)) := readPath_of_readMem hr.elems
  have hn : v.msg.getD 0 ≤ e.toNat - s.toNat := by
    rw [hm]; cases mv with
    | false => simp [msgOf]
    | true =>
      rw [hm] at hok; have := msgOk_le hok
      rw [hb, win_length (by omega)] at this; simp [msgOf]; omega
  have hlen : UInt32.ofNat (v.msg.getD 0) = (if mv then ml else 0) := by
    rw [hm]; cases mv <;> simp [msgOf]
  have hn32 : (UInt32.ofNat (v.msg.getD 0)).toNat = v.msg.getD 0 :=
    ofN (by have := lt32 e; omega)
  refine ⟨fldPath o (fE fld), s.toNat, ?_, bs, hr.elems, by omega,
    by have := lt32 e; omega, ?_⟩
  · refine callAt_ret_read hlk rfl rfl ?_ d
    show evalExpr (m.toStore [("row", .ptr o)]) (.spanOf (.fld (.deref "row") (fE fld))
      (.rd (.fld (.deref "row") (fS fld)))
      (.cond (.rd (.fld (.deref "row") (fV fld))) (.rd (.fld (.deref "row") (fL fld)))
        (.lit (.u32 (UInt32.ofNat 0))))) = _
    have hc : evalExpr (m.toStore [("row", .ptr o)]) (.cond (.rd (.fld (.deref "row") (fV fld)))
        (.rd (.fld (.deref "row") (fL fld))) (.lit (.u32 (UInt32.ofNat 0))))
        = .ok (.u32 (UInt32.ofNat (v.msg.getD 0))) := by
      rw [ev_cond (ev_pq (x := "row") rfl hr.msgvalid), hlen]
      cases mv
      · rfl
      · exact ev_pq (x := "row") rfl hr.msglen
    rw [evalExpr_spanOf_ok (resolve_rowFld hx hP) (ev_pq (x := "row") rfl hr.start) hc]
    have := spanOfLoc_ok (o := s) (n := UInt32.ofNat (v.msg.getD 0)) hP
      (by rw [List.length_map, hn32]; omega)
    rw [hn32] at this
    exact this
  · rw [hb]
    simp only [spanBytes, win, List.take_take]
    congr 1; omega

/-! ## `Shift` -/

/-- `Shift`'s frame. -/
def frSh (o : Path) (sv nv iv : Value) : Env := [("row", .ptr o), ("_s", sv), ("_n", nv), ("_i", iv)]

theorem frSh_set_s (o : Path) (sv nv iv w : Value) : (frSh o sv nv iv).set "_s" w = frSh o w nv iv := rfl
theorem frSh_set_n (o : Path) (sv nv iv w : Value) : (frSh o sv nv iv).set "_n" w = frSh o sv w iv := rfl
theorem frSh_set_i (o : Path) (sv nv iv w : Value) : (frSh o sv nv iv).set "_i" w = frSh o sv nv w := rfl

theorem win_cpy_shift {bs : Str} {s e : Nat} (h1 : s ≤ e) (h2 : e ≤ bs.length) :
    win (cpy bs (bs.drop s) 0 (e - s)) 0 (e - s) = win bs s e := by
  have ht := cpy_take (bs := bs) (sb := bs.drop s) (j := 0) (i := e - s) (by omega)
    (by simp; omega)
  simp only [Nat.zero_add, List.take_zero, List.nil_append] at ht
  simp only [win, List.drop_zero, Nat.sub_zero, ht]

/-- **`Shift()`**: the same buffer, its valid bytes moved to the front
(`start` is 0). Internal: `WriteAll` calls it. -/
theorem shift_spec
    (hlk : lookupFun p (names owner fld).shift = .ok (shiftDef (names owner fld) owner))
    {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p d m (names owner fld).shift [.ptr o] = .ok (m', none) ∧
      RepAt fld K k m' o v 0 ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨s, bs, e, ml, mv, hr, hl, h1, h2, hb, hm, hok⟩ := hR
  have hfr : buildFrame m (shiftDef (names owner fld) owner) [.ptr o]
      = .ok (frSh o (.u32 0) (.u32 0) (.u32 0)) := rfl
  have hn32 : (e - s).toNat = e.toNat - s.toNat := u32_sub h1
  let sb := bs.drop s.toNat
  let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv,
    σ = mi.toStore (frSh o (.u32 s) (.u32 (e - s)) iv) ∧
    Raw fld mi o (cpy bs sb 0 i) s e ml v.eof mv ∧ PWrites (Foot o fld) m mi
  obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => RepAt fld K k m' o v 0 ∧
      PWrites (Foot o fld) m m') hlk hfr rfl (by
    fbnames
    refine Amcc.Exec.s_var rfl (ev_pq (x := "row") rfl hr.start) ?_
    rw [frSh_set_s]
    refine Amcc.Exec.s_var rfl (ev_bin_ok (by decide) (by decide)
      (ev_pq (x := "row") rfl hr.stop) (ev_var rfl) rfl) ?_
    rw [frSh_set_n]
    refine Amcc.Exec.ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
      ⟨m, .u32 0, rfl, by rw [cpy_zero]; exact hr, PWrites.refl _ m⟩ (fun σ' hIn => ?_)
    · obtain ⟨mi, iv, rfl, hri, hWi⟩ := hIi
      rw [hn32] at hi
      have hi32 : (UInt32.ofNat i).toNat = i :=
        ofN (show i < 4294967296 by have := lt32 e; omega)
      have hcl : (cpy bs sb 0 i).length = bs.length :=
        cpy_length (by omega) (by simp [sb]; omega)
      have hlen : (UInt32.ofNat i).toNat < ((cpy bs sb 0 i).map Value.u8).length := by
        rw [List.length_map, hcl, hi32]; omega
      have hx : (mi.toStore (frSh o (.u32 s) (.u32 (e - s)) (.u32 (UInt32.ofNat i)))).getLocal "row"
          = some (.ptr o) := rfl
      have hPi := readPath_of_readMem (loc := frSh o (.u32 s) (.u32 (e - s)) (.u32 (UInt32.ofNat i)))
        hri.elems
      have hsp : evalExpr (mi.toStore (frSh o (.u32 s) (.u32 (e - s)) (.u32 (UInt32.ofNat i))))
          (.spanOf (.fld (.deref "row") (fE fld)) (.rd (.var "_s")) (.rd (.var "_n")))
          = .ok (.span (fldPath o (fE fld)) s.toNat (e - s).toNat) := by
        rw [evalExpr_spanOf_ok (resolve_rowFld hx hPi) (ev_var rfl) (ev_var rfl)]
        exact spanOfLoc_ok hPi (by rw [List.length_map, hcl, hn32]; omega)
      have he : evalExpr (mi.toStore (frSh o (.u32 s) (.u32 (e - s)) (.u32 (UInt32.ofNat i))))
          (.spanAt (.spanOf (.fld (.deref "row") (fE fld)) (.rd (.var "_s")) (.rd (.var "_n")))
            (.rd (.var "_i"))) = .ok (.u8 (sb.getD i 0)) := by
        rw [evalExpr_spanAt_ok hsp (ev_var rfl)]
        refine spanAtV_ok hPi (by rw [hi32, hn32]; omega) ?_
        rw [hi32, List.getElem?_map, cpy_get_ge (by omega) (by omega) (by simp [sb]; omega)]
        simp [sb, List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (show s.toNat + i < bs.length by omega)]
      refine Amcc.Exec.ex_cons (x_set_fidx (x := "row") (i := "_i") rfl hri.elems rfl hlen he) ?_
      refine Amcc.Exec.ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), rfl, ?_, PW.wE hWi _⟩
      have hs := cpy_succ (bs := bs) (sb := sb) (j := 0) (i := i) (by omega) (by simp [sb]; omega)
      simp only [Nat.zero_add] at hs
      rw [hi32, ← List.map_set, hs]
      exact hri.wrE _
    · obtain ⟨mN, iv, rfl, hrN, hWN⟩ := hIn
      rw [hn32] at hrN
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hrN.stop (ev_var rfl)) ?_
      have r1 := hrN.wrT (e - s)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r1.start rfl) ?_
      have r2 := r1.wrS 0
      refine Amcc.Exec.ex_nil ⟨rfl, ⟨_, e - s, ml, mv, r2, ?_, by simp, ?_, ?_, hm, hok⟩,
        PW.wS (PW.wT hWN _) _⟩
      · rw [cpy_length (by omega) (by simp [sb]; omega), hl]
      · rw [hn32]; omega
      · rw [hb, hn32]; simp only [UInt32.toNat_ofNat, Nat.zero_mod]
        exact (win_cpy_shift h1 (by omega)).symm)
  exact ⟨m', hc, hP⟩

/-! ## `WriteAll` -/

/-- `WriteAll(s)` on the value: appended when it fits, else unchanged. -/
def writeM (K : Nat) (v : FB) (sv : Str) : FB :=
  if v.bytes.length + sv.length ≤ K then ⟨v.bytes ++ sv, v.eof, v.msg⟩ else v

theorem findByte_append {c : UInt8} : ∀ {w : Str} (x : Str), findByte c w < w.length →
    findByte c (w ++ x) = findByte c w
  | [], _, h => by simp [findByte] at h
  | a :: w, x, h => by
    simp only [List.cons_append, findByte] at h ⊢
    by_cases ha : a = c
    · simp [ha]
    · simp only [ha, if_false] at h ⊢
      rw [findByte_append x (by simp at h; omega)]

theorem msgOk_append {k : Kind} {w : Str} {msg : Option Nat} (h : MsgOk k w msg) (x : Str) :
    MsgOk k (w ++ x) msg := by
  cases msg with
  | none => trivial
  | some n =>
    cases k with
    | bytebuf => simp only [MsgOk] at h ⊢; simp; omega
    | linebuf =>
      simp only [MsgOk] at h ⊢
      obtain ⟨h1, rfl⟩ := h
      exact ⟨by simp; omega, (findByte_append x h1).symm⟩

theorem win_cpy_append {bs sb : Str} {s j : Nat} (h1 : s ≤ j) (h2 : j + sb.length ≤ bs.length) :
    win (cpy bs sb j sb.length) s (j + sb.length) = win bs s j ++ sb := by
  have ht := cpy_take (bs := bs) (sb := sb) (j := j) (i := sb.length) h2 (Nat.le_refl _)
  simp only [win]
  rw [← List.drop_take, ht, List.drop_append_of_le_length (by simp; omega), List.take_length,
    List.drop_take]

/-- **A `u8` array path apart from the row's buffer array is apart from all
six fields.** -/
theorem src_apart {fld : Ident} {m : Mem} {o P : Path} {src bs : Str} {s e ml : UInt32}
    {ev mv : Bool} (hP : readMem m P = some (.arr (src.map .u8)))
    (hr : Raw fld m o bs s e ml ev mv) (hne : P ≠ fldPath o (fE fld)) :
    ∀ w, Foot o fld w → w.overlaps P = false := by
  have hA := hr.elems
  have arr : (fldPath o (fE fld)).overlaps P = false := by
    unfold rdP at hA
    cases ho : (fldPath o (fE fld)).overlaps P with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hr', ⟨r, hs⟩ | ⟨r, hs⟩⟩ := prefix_of_overlaps ho
      · have hPe : P = ⟨(fldPath o (fE fld)).root, (fldPath o (fE fld)).steps ++ r⟩ :=
          path_ext hr'.symm hs
        have h1 := readMem_append m (fldPath o (fE fld)) r
        rw [← hPe, hP, hA] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · exact hne (hPe.trans (by simp))
        · cases hw
      · have hFe : fldPath o (fE fld) = ⟨P.root, P.steps ++ r⟩ := path_ext hr' hs
        have h1 := readMem_append m P r
        rw [← hFe, hP, hA] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · exact hne (by rw [hFe]; simp)
        · cases hw
  have scal : ∀ g (w0 : Value), rdP m o g = some w0 →
      ((∃ x, w0 = .u32 x) ∨ (∃ x, w0 = .bool x)) → (fldPath o g).overlaps P = false := by
    intro g w0 hg hw0
    unfold rdP at hg
    cases ho : (fldPath o g).overlaps P with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hr', ⟨r, hs⟩ | ⟨r, hs⟩⟩ := prefix_of_overlaps ho
      · have hPe : P = ⟨(fldPath o g).root, (fldPath o g).steps ++ r⟩ := path_ext hr'.symm hs
        have h1 := readMem_append m (fldPath o g) r
        rw [← hPe, hP, hg] at h1
        simp only [Option.bind_some] at h1
        rcases hw0 with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> cases r with
        | nil => simp [Value.getPath] at h1
        | cons st r => cases st <;> simp [Value.getPath, Value.getStep] at h1
      · have hFe : fldPath o g = ⟨P.root, P.steps ++ r⟩ := path_ext hr' hs
        have h1 := readMem_append m P r
        rw [← hFe, hP, hg] at h1
        simp only [Option.bind_some] at h1
        rcases getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
        · rcases hw0 with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [Value.getPath] at h1
        · rcases hw0 with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> cases hw
  intro w hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact arr
  · exact scal _ _ hr.start (by simp)
  · exact scal _ _ hr.stop (by simp)
  · exact scal _ _ hr.msglen (by simp)
  · exact scal _ _ hr.eof (by simp)
  · exact scal _ _ hr.msgvalid (by simp)

/-- `WriteAll`'s frame. -/
def frW (o : Path) (sv nv ev iv jv : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_n", nv), ("_e", ev), ("_i", iv), ("_j", jv)]

theorem frW_set_n (o : Path) (sv nv ev iv jv w : Value) :
    (frW o sv nv ev iv jv).set "_n" w = frW o sv w ev iv jv := rfl
theorem frW_set_e (o : Path) (sv nv ev iv jv w : Value) :
    (frW o sv nv ev iv jv).set "_e" w = frW o sv nv w iv jv := rfl
theorem frW_set_i (o : Path) (sv nv ev iv jv w : Value) :
    (frW o sv nv ev iv jv).set "_i" w = frW o sv nv ev w jv := rfl
theorem frW_set_j (o : Path) (sv nv ev iv jv w : Value) :
    (frW o sv nv ev iv jv).set "_j" w = frW o sv nv ev iv w := rfl

/-- **`WriteAll(s)`**: returns whether `s` fits after the valid bytes are
shifted to the front, and the buffer holds `writeM K v s`; only the six
fields are written. The source is apart from the buffer's array. -/
theorem writeAll_spec
    (hlkS : lookupFun p (names owner fld).shift = .ok (shiftDef (names owner fld) owner))
    (hlkW : lookupFun p (names owner fld).writeAll = .ok (writeAllDef (names owner fld) owner K))
    (hK : K < 2 ^ 32) {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v)
    {P : Path} {off len : Nat} {sv : Str} (hS : SpanRep m P off len sv)
    (hne : P ≠ fldPath o (fE fld)) (d : Nat) :
    ∃ m', callAt p (d + 1) m (names owner fld).writeAll [.ptr o, .span P off len]
        = .ok (m', some (.bool (decide (v.bytes.length + sv.length ≤ K)))) ∧
      Rep fld K k m' o (writeM K v sv) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨src, hPs, hb, hl, rfl⟩ := hS
  have hsl := spanBytes_length hb
  generalize hsvd : spanBytes src off len = sv at hsl
  obtain ⟨s, bs, e, ml, mv, hr, hlb, h1, h2, hbv, hm, hok⟩ := hR
  have hap := src_apart hPs hr hne
  have hvl : v.bytes.length = e.toNat - s.toNat := by rw [hbv, win_length (by omega)]
  have hl32 : (UInt32.ofNat len).toNat = len := ofN hl
  have hK32 : (UInt32.ofNat K).toNat = K := ofN hK
  have hfr : buildFrame m (writeAllDef (names owner fld) owner K) [.ptr o, .span P off len]
      = .ok (frW o (.span P off len) (.u32 0) (.u32 0) (.u32 0) (.u32 0)) := rfl
  let sp : Value := .span P off len
  let fits := decide (v.bytes.length + len ≤ K)
  obtain ⟨m', w, hc, rfl, hP⟩ := callAt_some (P := fun m' w => w = .bool fits ∧
      Rep fld K k m' o (writeM K v sv) ∧ PWrites (Foot o fld) m m') hlkW hfr rfl (by
    fbnames
    refine Amcc.Exec.s_var rfl ((evalExpr_spanLen_ok (ev_var rfl)).trans (spanLenV_span _ _ _)) ?_
    rw [frW_set_n]
    -- after the optional `Shift`: a state with the same value, room for the
    -- source when it fits
    refine Amcc.Exec.ex_join (P := fun m1 loc1 => loc1 = frW o sp (.u32 (UInt32.ofNat len))
        (.u32 0) (.u32 0) (.u32 0) ∧ ∃ s1, RepAt fld K k m1 o v s1 ∧ PWrites (Foot o fld) m m1 ∧
        (s1.toNat + v.bytes.length + len ≤ K ∨ s1 = 0)) ?_ ?_
    · have hlt : evalExpr (m.toStore (frW o sp (.u32 (UInt32.ofNat len)) (.u32 0) (.u32 0) (.u32 0)))
          (.bin .lt (.bin .sub (.lit (.u32 (UInt32.ofNat K))) (.rd (.fld (.deref "row") (fT fld))))
            (.rd (.var "_n"))) = .ok (.bool (decide (K - e.toNat < len))) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) rfl
          (ev_pq (x := "row") rfl hr.stop) rfl) (ev_var rfl) rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, u32_sub (show e.toNat ≤ (UInt32.ofNat K).toNat by omega),
          hK32, hl32]
      refine Amcc.Exec.ex_cond hlt ?_
      by_cases hsh : K - e.toNat < len
      · simp only [hsh, decide_true, if_true]
        obtain ⟨m1, hc1, hR1, hW1⟩ := shift_spec hlkS (k := k) ⟨s, bs, e, ml, mv, hr, hlb, h1, h2,
          hbv, hm, hok⟩ d
        refine Amcc.Exec.ex_call (args1 (ev_var rfl)) hc1 (Amcc.Exec.ex_nil ⟨rfl, ?_⟩)
        exact ⟨rfl, 0, hR1, hW1, Or.inr rfl⟩
      · simp only [hsh, decide_false]
        refine Amcc.Exec.ex_skip (Amcc.Exec.ex_nil ⟨rfl, rfl, s,
          ⟨bs, e, ml, mv, hr, hlb, h1, h2, hbv, hm, hok⟩, PWrites.refl _ m, Or.inl (by omega)⟩)
    · rintro m1 loc1 ⟨rfl, s1, ⟨bs1, e1, ml1, mv1, hr1, hlb1, h11, h21, hbv1, hm1, hok1⟩, hW1, hroom⟩
      have hvl1 : v.bytes.length = e1.toNat - s1.toNat := by rw [hbv1, win_length (by omega)]
      have hP1 : readMem m1 P = some (.arr (src.map .u8)) := by
        rw [hW1.2 P hap (by rw [hPs]; rfl)]; exact hPs
      have hap1 := src_apart hP1 hr1 hne
      refine Amcc.Exec.s_var rfl (ev_pq (x := "row") rfl hr1.stop) ?_
      rw [frW_set_e]
      have hlt2 : evalExpr (m1.toStore (frW o sp (.u32 (UInt32.ofNat len)) (.u32 e1) (.u32 0) (.u32 0)))
          (.bin .lt (.bin .sub (.lit (.u32 (UInt32.ofNat K))) (.rd (.var "_e"))) (.rd (.var "_n")))
          = .ok (.bool (!fits)) := by
        refine (ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) rfl
          (ev_var rfl) rfl) (ev_var rfl) rfl).trans ?_
        have hsub : (UInt32.ofNat K - e1).toNat = K - e1.toNat := by
          rw [u32_sub (by rw [hK32]; omega), hK32]
        have hkey : (K - e1.toNat < len) ↔ ¬ (v.bytes.length + len ≤ K) := by
          rcases hroom with hroom | hs0
          · omega
          · rw [hs0] at hvl1; simp only [UInt32.toNat_zero, Nat.sub_zero] at hvl1; omega
        have hdec : decide (UInt32.ofNat K - e1 < UInt32.ofNat len) = !fits := by
          simp only [fits]
          by_cases hf : v.bytes.length + len ≤ K
          · simp only [hf, decide_true, Bool.not_true, decide_eq_false_iff_not,
              UInt32.lt_iff_toNat_lt, hsub, hl32]; omega
          · simp only [hf, decide_false, Bool.not_false, decide_eq_true_eq,
              UInt32.lt_iff_toNat_lt, hsub, hl32]; omega
        simp only [evalBin, hdec]
      refine Amcc.Exec.ex_cond hlt2 ?_
      by_cases hf : v.bytes.length + len ≤ K
      · have hft : fits = true := decide_eq_true hf
        simp only [hft, Bool.not_true, if_false]
        refine Amcc.Exec.ex_skip ?_
        have hroom1 : e1.toNat + len ≤ K := by
          rcases hroom with hroom | rfl
          · omega
          · simp only [UInt32.toNat_zero] at hvl1; omega
        let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv jv,
          σ = mi.toStore (frW o sp (.u32 (UInt32.ofNat len)) (.u32 e1) iv jv) ∧
          Raw fld mi o (cpy bs1 sv e1.toNat i) s1 e1 ml1 v.eof mv1 ∧ PWrites (Foot o fld) m mi
        refine Amcc.Exec.ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
          ⟨m1, .u32 0, .u32 0, rfl, by rw [cpy_zero]; exact hr1, hW1⟩ (fun σ' hIn => ?_)
        · obtain ⟨mi, iv, jv, rfl, hri, hWi⟩ := hIi
          rw [hl32] at hi
          have hi32 : (UInt32.ofNat i).toNat = i :=
            ofN (show i < 4294967296 by omega)
          show Amcc.Exec.Ex _ _ _ (mi.toStore (frW o sp (.u32 (UInt32.ofNat len)) (.u32 e1)
            (.u32 (UInt32.ofNat i)) jv)) _
          refine Amcc.Exec.s_var rfl (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl) ?_
          rw [frW_set_j]
          have hj32 : (e1 + UInt32.ofNat i).toNat = e1.toNat + i := by
            rw [u32_add (by rw [hi32]; omega), hi32]
          have hcl : (cpy bs1 sv e1.toNat i).length = bs1.length :=
            cpy_length (by omega) (by omega)
          have hlen : (e1 + UInt32.ofNat i).toNat < ((cpy bs1 sv e1.toNat i).map Value.u8).length := by
            rw [List.length_map, hcl, hj32]; omega
          have hPi : readMem mi P = some (.arr (src.map .u8)) := by
            rw [hWi.2 P hap (by rw [hPs]; rfl)]; exact hPs
          have he : evalExpr (mi.toStore (frW o sp (.u32 (UInt32.ofNat len)) (.u32 e1)
              (.u32 (UInt32.ofNat i)) (.u32 (e1 + UInt32.ofNat i))))
              (.spanAt (.rd (.var "s")) (.rd (.var "_i"))) = .ok (.u8 (sv.getD i 0)) := by
            rw [evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl), ← hsvd]
            have := Amcc.Gen.Smallstr.spanRep_spanAt ⟨src, hPi, hb, hl, rfl⟩
              (frW o sp (.u32 (UInt32.ofNat len)) (.u32 e1) (.u32 (UInt32.ofNat i))
                (.u32 (e1 + UInt32.ofNat i))) (i := UInt32.ofNat i) (by rw [hi32]; omega)
            rw [hi32] at this; exact this
          refine Amcc.Exec.ex_cons (x_set_fidx (x := "row") (i := "_j") rfl hri.elems rfl hlen
            he) ?_
          refine Amcc.Exec.ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), .u32 (e1 + UInt32.ofNat i), rfl,
            ?_, PW.wE hWi _⟩
          have hs := cpy_succ (bs := bs1) (sb := sv) (j := e1.toNat) (i := i) (by omega) (by omega)
          rw [hj32, ← List.map_set, hs]
          exact hri.wrE _
        · obtain ⟨mN, iv, jv, rfl, hrN, hWN⟩ := hIn
          rw [hl32] at hrN
          refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hrN.stop
            (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl)) ?_
          have r1 := hrN.wrT (e1 + UInt32.ofNat len)
          have he32 : (e1 + UInt32.ofNat len).toNat = e1.toNat + len := by
            rw [u32_add (by rw [hl32]; omega), hl32]
          refine Amcc.Exec.ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [fits, hf], ?_, PW.wT hWN _⟩
          rw [writeM, if_pos (by rw [hsl]; exact hf)]
          refine ⟨s1, cpy bs1 sv e1.toNat len, e1 + UInt32.ofNat len, ml1, mv1, r1, ?_, by omega,
            by omega, ?_, hm1, msgOk_append (hm1 ▸ hok1) sv⟩
          · rw [cpy_length (by omega) (by omega), hlb1]
          · rw [he32, hbv1, ← hsl]; exact (win_cpy_append h11 (by omega)).symm
      · have hft : fits = false := decide_eq_false hf
        simp only [hft, Bool.not_false, if_true]
        refine Amcc.Exec.ex_ret (x_ret_some rfl) ⟨_, rfl, by simp [fits, hf], ?_, hW1⟩
        simp only [writeM, if_neg (show ¬ v.bytes.length + sv.length ≤ K by omega)]
        exact ⟨s1, bs1, e1, ml1, mv1, hr1, hlb1, h11, h21, hbv1, hm1, hok1⟩)
  subst hsvd
  refine ⟨m', ?_, hP.1, hP.2⟩
  rw [spanBytes_length hb]; exact hc

/-! ## `ScanMsg`, `GetMsg` -/

/-- `ScanMsg()` on the value: a `Bytebuf`'s message is all the bytes (if
any); a `Linebuf`'s is the bytes before the first `'\n'`, and when there is
none and the buffer is full, input ends. -/
def scanM (k : Kind) (K : Nat) (v : FB) : FB :=
  match k with
  | .bytebuf => ⟨v.bytes, v.eof, if v.bytes.length = 0 then none else some v.bytes.length⟩
  | .linebuf =>
    if findByte 10 v.bytes < v.bytes.length then ⟨v.bytes, v.eof, some (findByte 10 v.bytes)⟩
    else ⟨v.bytes, v.eof || decide (K ≤ v.bytes.length), none⟩

/-- `GetMsg()` on the value: scan unless there is a message. -/
def getM (k : Kind) (K : Nat) (v : FB) : FB := if v.msg.isSome then v else scanM k K v

/-- **`ScanMsg()`** (internal): the buffer holds `scanM k K v`. A `Linebuf`'s
calls `span_find_byte`. -/
theorem scanMsg_spec (k : Kind)
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner k K))
    (hlkF : k = .linebuf → lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p (d + 1) m (names owner fld).scanMsg [.ptr o] = .ok (m', none) ∧
      Rep fld K k m' o (scanM k K v) ∧ PWrites (Foot o fld) m m' := by
  obtain ⟨s, bs, e, ml, mv, hr, hlb, h1, h2, hbv, hm, hok⟩ := hR
  have hvl : v.bytes.length = e.toNat - s.toNat := by rw [hbv, win_length (by omega)]
  have ha32 : (e - s).toNat = e.toNat - s.toNat := u32_sub h1
  cases k with
  | bytebuf =>
    have hfr : buildFrame m (scanMsgDef (names owner fld) owner .bytebuf K) [.ptr o]
        = .ok [("row", .ptr o), ("_a", .u32 0)] := rfl
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => Rep fld K .bytebuf m' o (scanM .bytebuf K v) ∧
        PWrites (Foot o fld) m m') hlk hfr rfl (by
      fbnames
      refine Amcc.Exec.s_var rfl (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.stop)
        (ev_pq (x := "row") rfl hr.start) rfl) ?_
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hr.msglen (ev_var rfl)) ?_
      have r1 := hr.wrL (e - s)
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r1.msgvalid
        (ev_bin_ok (by decide) (by decide) rfl (ev_var rfl) rfl)) ?_
      have r2 := r1.wrV (decide ((UInt32.ofNat 0) < e - s))
      refine Amcc.Exec.ex_nil ⟨rfl, ⟨s, bs, e, e - s, _, r2, hlb, h1, h2, hbv, ?_, ?_⟩,
        PW.wV (PW.wL (PWrites.refl _ m) _) _⟩
      · show (if v.bytes.length = 0 then none else some v.bytes.length) = _
        simp only [msgOf, UInt32.lt_iff_toNat_lt, ha32, hvl]
        by_cases h0 : e.toNat - s.toNat = 0 <;> simp [h0] <;> omega
      · show MsgOk .bytebuf v.bytes (if v.bytes.length = 0 then none else some v.bytes.length)
        split
        · trivial
        · simp [MsgOk])
    exact ⟨m', hc, hP⟩
  | linebuf =>
    have hfr : buildFrame m (scanMsgDef (names owner fld) owner .linebuf K) [.ptr o]
        = .ok [("row", .ptr o), ("_a", .u32 0), ("_m", .u32 0)] := rfl
    let i := findByte 10 v.bytes
    have hil : i ≤ v.bytes.length := findByte_le _ _
    have hi32 : (UInt32.ofNat i).toNat = i :=
      ofN (by have := lt32 e; omega)
    obtain ⟨m', hc, hP⟩ := callAt_none (P := fun m' => Rep fld K .linebuf m' o (scanM .linebuf K v) ∧
        PWrites (Foot o fld) m m') hlk hfr rfl (by
      fbnames
      refine Amcc.Exec.s_var rfl (ev_bin_ok (by decide) (by decide) (ev_pq (x := "row") rfl hr.stop)
        (ev_pq (x := "row") rfl hr.start) rfl) ?_
      have hx : (m.toStore [("row", .ptr o), ("_a", .u32 (e - s)), ("_m", .u32 0)]).getLocal "row"
          = some (.ptr o) := rfl
      have hPa := readPath_of_readMem (loc := [("row", .ptr o), ("_a", .u32 (e - s)), ("_m", .u32 0)])
        hr.elems
      have hsp : evalExpr (m.toStore [("row", .ptr o), ("_a", .u32 (e - s)), ("_m", .u32 0)])
          (.spanOf (.fld (.deref "row") (fE fld)) (.rd (.fld (.deref "row") (fS fld))) (.rd (.var "_a")))
          = .ok (.span (fldPath o (fE fld)) s.toNat (e - s).toNat) := by
        rw [evalExpr_spanOf_ok (resolve_rowFld hx hPa) (ev_pq (x := "row") rfl hr.start) (ev_var rfl)]
        exact spanOfLoc_ok hPa (by rw [List.length_map, ha32]; omega)
      have hcall := Amcc.Gen.SpanLibMem.findByte_mspec (d := d) (c := 10) (hlkF rfl) hr.elems
        (show s.toNat + (e - s).toNat ≤ bs.length by rw [ha32]; omega)
        (by have := lt32 e; omega)
      have hwin : Amcc.Gen.SpanLib.win bs s.toNat (e - s).toNat = v.bytes := by
        rw [hbv, ha32]; rfl
      rw [hwin] at hcall
      refine Amcc.Exec.ex_call_to rfl (args2 hsp rfl) hcall ?_
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl hr.msglen (ev_var rfl)) ?_
      have r1 := hr.wrL (UInt32.ofNat i)
      have hlt : ∀ mm : Mem, evalExpr (mm.toStore [("row", .ptr o), ("_a", .u32 (e - s)),
          ("_m", .u32 (UInt32.ofNat i))]) (.bin .lt (.rd (.var "_m")) (.rd (.var "_a")))
          = .ok (.bool (decide (i < v.bytes.length))) := by
        intro mm
        refine (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl).trans ?_
        simp [UInt32.lt_iff_toNat_lt, hi32, ha32, hvl]
      refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r1.msgvalid (hlt _)) ?_
      have r2 := r1.wrV (decide (i < v.bytes.length))
      refine Amcc.Exec.ex_cond (hlt _) ?_
      by_cases hf : i < v.bytes.length
      · simp only [hf, decide_true, if_true]
        refine Amcc.Exec.ex_skip (Amcc.Exec.ex_nil ⟨rfl, ?_, PW.wV (PW.wL (PWrites.refl _ m) _) _⟩)
        have : scanM .linebuf K v = ⟨v.bytes, v.eof, some i⟩ := by simp only [scanM, i, if_pos hf]
        rw [this]
        refine ⟨s, bs, e, UInt32.ofNat i, true, ?_, hlb, h1, h2, hbv, ?_, hf, rfl⟩
        · simpa [hf] using r2
        · simp [msgOf, hi32]
      · simp only [hf, decide_false, if_false]
        rw [decide_eq_false hf] at r2
        have hle : ∀ mm : Mem, evalExpr (mm.toStore [("row", .ptr o), ("_a", .u32 (e - s)),
            ("_m", .u32 (UInt32.ofNat i))]) (.bin .le (.lit (.u32 (UInt32.ofNat K))) (.rd (.var "_a")))
            = .ok (.bool (decide (K ≤ v.bytes.length))) := by
          intro mm
          refine (ev_bin_ok (by decide) (by decide) rfl (ev_var rfl) rfl).trans ?_
          simp [UInt32.le_iff_toNat_le, ofN hK, ha32, hvl]
        have hsc : scanM .linebuf K v = ⟨v.bytes, v.eof || decide (K ≤ v.bytes.length), none⟩ := by
          simp only [scanM, i, if_neg hf]
        refine Amcc.Exec.ex_cond (hle _) ?_
        by_cases hfull : K ≤ v.bytes.length
        · simp only [hfull, decide_true, if_true]
          refine Amcc.Exec.ex_cons (x_set_pq (x := "row") rfl r2.eof rfl) ?_
          have r3 := r2.wrF true
          refine Amcc.Exec.ex_nil ⟨rfl, ?_, PW.wF (PW.wV (PW.wL (PWrites.refl _ m) _) _) _⟩
          rw [hsc]
          refine ⟨s, bs, e, UInt32.ofNat i, false, ?_, hlb, h1, h2, hbv, rfl, trivial⟩
          simpa [hfull] using r3
        · simp only [hfull, decide_false, if_false]
          refine Amcc.Exec.ex_skip (Amcc.Exec.ex_nil ⟨rfl, ?_, PW.wV (PW.wL (PWrites.refl _ m) _) _⟩)
          rw [hsc]
          refine ⟨s, bs, e, UInt32.ofNat i, false, ?_, hlb, h1, h2, hbv, rfl, trivial⟩
          simpa [hfull] using r2)
    exact ⟨m', hc, hP⟩

/-- **`GetMsg()`**: whether there is a message, scanning when there is not
yet one; the buffer holds `getM k K v`. -/
theorem getMsg_spec (k : Kind)
    (hlkG : lookupFun p (names owner fld).getMsg = .ok (getMsgDef (names owner fld) owner))
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner k K))
    (hlkF : k = .linebuf → lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p (d + 2) m (names owner fld).getMsg [.ptr o]
        = .ok (m', some (.bool (getM k K v).msg.isSome)) ∧
      Rep fld K k m' o (getM k K v) ∧ PWrites (Foot o fld) m m' := by
  have hfr : buildFrame m (getMsgDef (names owner fld) owner) [.ptr o] = .ok [("row", .ptr o)] := rfl
  -- the message flag of a buffer read as its `msg`
  have flag : ∀ {m1 : Mem} {w : FB}, Rep fld K k m1 o w →
      rdP m1 o (fV fld) = some (.bool w.msg.isSome) := by
    rintro m1 w ⟨s, bs, e, ml, mv, hr, -, -, -, -, hm, -⟩
    rw [hm]; cases mv <;> simpa [msgOf] using hr.msgvalid
  obtain ⟨m', w, hc, rfl, hP⟩ := callAt_some (P := fun m' w => w = .bool (getM k K v).msg.isSome ∧
      Rep fld K k m' o (getM k K v) ∧ PWrites (Foot o fld) m m') hlkG hfr rfl (by
    fbnames
    refine Amcc.Exec.ex_cond (ev_un (ev_pq (x := "row") rfl (flag hR))) ?_
    by_cases hv : v.msg.isSome
    · have hg : getM k K v = v := by simp [getM, hv]
      simp only [evalUn, hv, Bool.not_true]
      refine Amcc.Exec.ex_skip (Amcc.Exec.ex_ret (x_ret_some (ev_pq (x := "row") rfl (flag hR)))
        ⟨_, rfl, by rw [hg], by rw [hg]; exact hR, PWrites.refl _ m⟩)
    · have hg : getM k K v = scanM k K v := by simp [getM, hv]
      simp only [evalUn, hv, Bool.not_false, if_true]
      obtain ⟨m1, hc1, hR1, hW1⟩ := scanMsg_spec k hlk hlkF hK hR d
      refine Amcc.Exec.ex_call (args1 (ev_var rfl)) hc1 ?_
      rw [← hg] at hR1
      exact Amcc.Exec.ex_ret (x_ret_some (ev_pq (x := "row") rfl (flag hR1)))
        ⟨_, rfl, rfl, hR1, hW1⟩)
  exact ⟨m', hc, hP⟩

/-! ## Laws -/

/-- **The valid bytes never exceed the capacity.** -/
theorem n_le_max {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) :
    v.bytes.length ≤ K := by
  obtain ⟨s, h⟩ := hR; exact h.length_le

/-- The message a `Rep` carries is well formed. -/
theorem rep_msgOk {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) :
    MsgOk k v.bytes v.msg := by
  obtain ⟨s, bs, e, ml, mv, -, -, -, -, -, -, hok⟩ := hR; exact hok

/-- **After a write that fits, `N` is the sum.** -/
theorem writeAll_n
    (hlkS : lookupFun p (names owner fld).shift = .ok (shiftDef (names owner fld) owner))
    (hlkW : lookupFun p (names owner fld).writeAll = .ok (writeAllDef (names owner fld) owner K))
    (hlkN : lookupFun p (names owner fld).size = .ok (sizeDef (names owner fld) owner))
    (hK : K < 2 ^ 32) {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v)
    {P : Path} {off len : Nat} {sv : Str} (hS : SpanRep m P off len sv)
    (hne : P ≠ fldPath o (fE fld)) (hfit : v.bytes.length + sv.length ≤ K) (d : Nat) :
    ∃ m', callAt p (d + 1) m (names owner fld).writeAll [.ptr o, .span P off len]
        = .ok (m', some (.bool true)) ∧
      callAt p (d + 1) m' (names owner fld).size [.ptr o]
        = .ok (m', some (.u32 (UInt32.ofNat (v.bytes.length + sv.length)))) := by
  obtain ⟨m', h1, h2, -⟩ := writeAll_spec hlkS hlkW hK hR hS hne d
  rw [decide_eq_true hfit] at h1
  refine ⟨m', h1, ?_⟩
  have := n_spec hlkN h2 (d + 1)
  simp only [writeM, if_pos hfit, List.length_append] at this
  exact this

/-- **After `GetMsg` returns `true`, `Msg` reads the message.** -/
theorem getMsg_msg (k : Kind)
    (hlkG : lookupFun p (names owner fld).getMsg = .ok (getMsgDef (names owner fld) owner))
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner k K))
    (hlkF : k = .linebuf → lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hlkM : lookupFun p (names owner fld).msg = .ok (msgDef (names owner fld) owner))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v) (d : Nat) :
    ∃ m', callAt p (d + 2) m (names owner fld).getMsg [.ptr o]
        = .ok (m', some (.bool (getM k K v).msg.isSome)) ∧
      ∃ P off, callAt p (d + 2) m' (names owner fld).msg [.ptr o]
          = .ok (m', some (.span P off ((getM k K v).msg.getD 0))) ∧
        SpanRep m' P off ((getM k K v).msg.getD 0)
          ((getM k K v).bytes.take ((getM k K v).msg.getD 0)) := by
  obtain ⟨m', h1, h2, -⟩ := getMsg_spec k hlkG hlk hlkF hK hR d
  exact ⟨m', h1, msg_spec hlkM h2 (d + 2)⟩

/-! ## Requirement properties -/

theorem getM_bytes (k : Kind) (K : Nat) (v : FB) : (getM k K v).bytes = v.bytes := by
  unfold getM scanM; split
  · rfl
  · cases k
    · rfl
    · simp only; split <;> rfl

/-- **`WriteAll` returns `true` exactly when `s` fits**, and then the bytes
are the old ones followed by `s`; otherwise the buffer is unchanged. -/
theorem writeAll_fits
    (hlkS : lookupFun p (names owner fld).shift = .ok (shiftDef (names owner fld) owner))
    (hlkW : lookupFun p (names owner fld).writeAll = .ok (writeAllDef (names owner fld) owner K))
    (hK : K < 2 ^ 32) {k : Kind} {m : Mem} {o : Path} {v : FB} (hR : Rep fld K k m o v)
    {P : Path} {off len : Nat} {sv : Str} (hS : SpanRep m P off len sv)
    (hne : P ≠ fldPath o (fE fld)) (d : Nat) :
    ∃ (m' : Mem) (b : Bool), callAt p (d + 1) m (names owner fld).writeAll [.ptr o, .span P off len]
        = .ok (m', some (.bool b)) ∧ (b = true ↔ v.bytes.length + sv.length ≤ K) ∧
      (b = true → Rep fld K k m' o ⟨v.bytes ++ sv, v.eof, v.msg⟩) ∧
      (b = false → Rep fld K k m' o v) := by
  obtain ⟨m', h1, h2, -⟩ := writeAll_spec hlkS hlkW hK hR hS hne d
  refine ⟨m', _, h1, by simp, fun hb => ?_, fun hb => ?_⟩
  · rw [writeM, if_pos (by simpa using hb)] at h2; exact h2
  · rw [writeM, if_neg (by simpa using hb)] at h2; exact h2

/-- **A `Linebuf`'s `GetMsg`, `true`**: the message is the bytes before the
first `'\n'`, which follows it. -/
theorem getMsg_line
    (hlkG : lookupFun p (names owner fld).getMsg = .ok (getMsgDef (names owner fld) owner))
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner .linebuf K))
    (hlkF : lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K .linebuf m o v) (d : Nat)
    (htrue : (getM .linebuf K v).msg.isSome = true) :
    ∃ m' n, callAt p (d + 2) m (names owner fld).getMsg [.ptr o] = .ok (m', some (.bool true)) ∧
      Rep fld K .linebuf m' o ⟨v.bytes, (getM .linebuf K v).eof, some n⟩ ∧
      v.bytes[n]? = some 10 ∧ ∀ j < n, v.bytes[j]? ≠ some 10 := by
  obtain ⟨m', h1, h2, -⟩ := getMsg_spec .linebuf hlkG hlk (fun _ => hlkF) hK hR d
  rw [htrue] at h1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp htrue
  have hok := rep_msgOk h2
  rw [hn, getM_bytes] at hok
  obtain ⟨hlt, rfl⟩ := hok
  refine ⟨m', _, h1, ?_, findByte_getElem hlt, fun j hj => findByte_first hj⟩
  have : getM .linebuf K v = ⟨v.bytes, (getM .linebuf K v).eof, some (findByte 10 v.bytes)⟩ := by
    rw [← hn, ← getM_bytes .linebuf K v]
  rw [← this]; exact h2

/-- **A `Linebuf`'s `GetMsg`, `false`**: the bytes hold no `'\n'`. -/
theorem getMsg_none_line
    (hlkG : lookupFun p (names owner fld).getMsg = .ok (getMsgDef (names owner fld) owner))
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner .linebuf K))
    (hlkF : lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K .linebuf m o v) (d : Nat)
    (hfalse : (getM .linebuf K v).msg.isSome = false) :
    ∃ m', callAt p (d + 2) m (names owner fld).getMsg [.ptr o] = .ok (m', some (.bool false)) ∧
      (10 : UInt8) ∉ v.bytes := by
  obtain ⟨m', h1, -, -⟩ := getMsg_spec .linebuf hlkG hlk (fun _ => hlkF) hK hR d
  rw [hfalse] at h1
  refine ⟨m', h1, ?_⟩
  have hv : v.msg = none := by
    cases h : v.msg with
    | none => rfl
    | some _ => simp [getM, h] at hfalse
  have hfb : ¬ findByte 10 v.bytes < v.bytes.length := by
    intro hlt
    simp [getM, hv, scanM, hlt] at hfalse
  exact findByte_eq_length.mp (by have := findByte_le 10 v.bytes; omega)

/-- **A line, then `SkipMsg`**: after `GetMsg` returns `true` on a
`Linebuf`, `SkipMsg` leaves the bytes after the `'\n'`. -/
theorem skipMsg_line
    (hlkG : lookupFun p (names owner fld).getMsg = .ok (getMsgDef (names owner fld) owner))
    (hlk : lookupFun p (names owner fld).scanMsg = .ok (scanMsgDef (names owner fld) owner .linebuf K))
    (hlkF : lookupFun p "span_find_byte" = .ok Amcc.Gen.SpanLib.findByteDef)
    (hlkS : lookupFun p (names owner fld).skipMsg = .ok (skipMsgDef (names owner fld) owner .linebuf))
    (hK : K < 2 ^ 32) {m : Mem} {o : Path} {v : FB} (hR : Rep fld K .linebuf m o v) (d : Nat)
    (htrue : (getM .linebuf K v).msg.isSome = true) :
    ∃ m' m'', callAt p (d + 2) m (names owner fld).getMsg [.ptr o] = .ok (m', some (.bool true)) ∧
      callAt p (d + 2) m' (names owner fld).skipMsg [.ptr o] = .ok (m'', none) ∧
      Rep fld K .linebuf m'' o
        ⟨v.bytes.drop (findByte 10 v.bytes + 1), (getM .linebuf K v).eof, none⟩ := by
  obtain ⟨m', n, h1, h2, h3, -⟩ := getMsg_line hlkG hlk hlkF hK hR d htrue
  obtain ⟨m'', h4, h5, -⟩ := skipMsg_spec .linebuf hlkS hK h2 (d + 2)
  have hok := rep_msgOk h2
  simp only [MsgOk] at hok
  obtain ⟨-, hn⟩ := hok
  refine ⟨m', m'', h1, h4, ?_⟩
  simp only [skipMsgM, Kind.delim] at h5
  rw [← hn]; exact h5

end Amcc.Gen.Fbuf
