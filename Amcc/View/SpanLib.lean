import Amcc.View.Tactic
import Amcc.Gen.SpanLib

/-!
# The span library, on the database (card `span-lib`)

Call specifications of the library functions (`Amcc/Gen/SpanLib.lean`), for
any view and any program holding them: over spans inside arrays whose bytes
a `VBytes` fact gives, each returns what its model says of the windows
(`win bs o n`) and leaves memory as it was.

* `eq_spec`, `findByte_spec`;
* `parseU64Ok_spec`, `parseU64_spec`, `parseI64Ok_spec`, `parseI64_spec`,
  the four parsers over one loop (`digitsLoop_body`, and `signDigits_body`
  for the sign).

The bodies are stepped with `vstep` (`veval_tac` evaluates the span forms);
the loops are `vexr_forN`. No tactic was extended. What the models mean in
`Nat` and `Int` is proved in `Amcc/Gen/SpanLib.lean` (`parseU64_eq`,
`parseI64_eq`, `findByte_*`, `eq_iff`).
-/

namespace Amcc.View
namespace SpanLib

open CSubset Amcc.Logic Amcc.Gen Amcc.Exec
open Amcc.Gen.SpanLib

/-! ## Windows -/

theorem win_length {bs : List UInt8} {o n : Nat} (h : o + n ≤ bs.length) :
    (win bs o n).length = n := by
  simp [win]; omega

theorem win_getElem? {bs : List UInt8} {o n i : Nat} (h : o + n ≤ bs.length) (hi : i < n) :
    (win bs o n)[i]? = some (byteAt bs (o + i)) := by
  simp only [win, List.getElem?_take, if_pos hi, List.getElem?_drop, byteAt,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem take_succ_eq_iff {a b : List UInt8} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    a.take (i + 1) = b.take (i + 1) ↔ a.take i = b.take i ∧ a[i]? = b[i]? := by
  rw [List.take_add_one, List.take_add_one]
  constructor
  · intro h
    have hl : (a.take i).length = (b.take i).length := by simp; omega
    exact ⟨(List.append_inj h hl).1, by
      have := (List.append_inj h hl).2
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at this ⊢
      simpa using this⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-! ## `span_eq` -/

/-- `span_eq`'s frame. -/
def eqFrame (av bv okV iV nV : Value) : Env :=
  [("a", av), ("b", bv), ("ok", okV), ("i", iV), ("n", nV)]

theorem eqFrame_set_n (av bv okV iV nV w : Value) :
    (eqFrame av bv okV iV nV).set "n" w = eqFrame av bv okV iV w := rfl
theorem eqFrame_set_i (av bv okV iV nV w : Value) :
    (eqFrame av bv okV iV nV).set "i" w = eqFrame av bv okV w nV := rfl
theorem eqFrame_set_ok (av bv okV iV nV w : Value) :
    (eqFrame av bv okV iV nV).set "ok" w = eqFrame av bv w iV nV := rfl

variable {p q : Program} {V : VSch p} {cl : Cl} {s : State V.np V.ni}

/-- **`span_eq`, on the database.** -/
theorem eq_body {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat} (iV nV : Value)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : V.VBytes s P' bs') (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296) :
    V.VExR q cl eqBody s (eqFrame (.span P o n) (.span P' o' n') (.bool true) iV nV)
      (fun _ r => outV r = some (.bool (decide (win bs o n = win bs' o' n')))) := by
  unfold eqBody
  vstep
  rw [eqFrame_set_n]
  by_cases hnn : n = n'
  · subst hnn
    have hc : (UInt32.ofNat n != UInt32.ofNat n) = false := by simp
    vstep
    vstep
    have hb : ∀ m, V.Abs m s → evalIndex (m.toStore (eqFrame (.span P o n) (.span P' o' n)
        (.bool true) iV (.u32 (UInt32.ofNat n)))) (.var "n") = .ok n := fun _ _ => by
      show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
      rw [UInt32.toNat_ofNat_of_lt' hn]
    refine vexr_forN (n := n) hb
      (fun i loc => ∃ iV, loc = eqFrame (.span P o n) (.span P' o' n)
        (.bool (decide ((win bs o n).take i = (win bs' o' n).take i))) iV (.u32 (UInt32.ofNat n)))
      ⟨iV, by simp⟩ (fun i loc hi ⟨iV, hloc⟩ => ?_) (fun loc ⟨iV, hloc⟩ => ?_)
    · subst hloc
      rw [eqFrame_set_i]
      have hii : (UInt32.ofNat i).toNat = i :=
        UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
      have hi' : (UInt32.ofNat i).toNat < n := by omega
      have hlt : o + (UInt32.ofNat i).toNat < bs.length := by omega
      have hlt' : o' + (UInt32.ofNat i).toNat < bs'.length := by omega
      have hstep := take_succ_eq_iff (a := win bs o n) (b := win bs' o' n) (i := i)
        (by rw [win_length hin]; exact hi) (by rw [win_length hin']; exact hi)
      rw [win_getElem? hin hi, win_getElem? hin' hi] at hstep
      by_cases hbyte : byteAt bs (o + i) = byteAt bs' (o' + i)
      · have hbne : (byteAt bs (o + i) != byteAt bs' (o' + i)) = false := by simp [hbyte]
        vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        simp only [eqFrame, hstep, hbyte, and_true]
      · have hbne : (byteAt bs (o + i) != byteAt bs' (o' + i)) = true := by simp [hbyte]
        vstep
        vstep
        rw [eqFrame_set_ok]
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        simp only [eqFrame, hstep, hbyte, and_false, Option.some.injEq, decide_false]
    · subst hloc
      rw [eqFrame_set_i]
      refine vexr_ret (veval_var rfl) ?_
      simp only [outV]
      rw [List.take_of_length_le (Nat.le_of_eq (win_length hin)),
        List.take_of_length_le (Nat.le_of_eq (win_length hin'))]
  · have hc : (UInt32.ofNat n != UInt32.ofNat n') = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact hnn (by
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' hn, UInt32.toNat_ofNat_of_lt' hn'] at this)
    have hne : win bs o n ≠ win bs' o' n' := fun h => hnn (by
      have := congrArg List.length h; rwa [win_length hin, win_length hin'] at this)
    vstep
    refine vexr_ret (veval_of (fun _ => rfl)) ?_
    simp [outV, hne]

/-- **`span_eq`, as a call**: true exactly when the two windows are equal;
memory unchanged. -/
theorem eq_spec {d : Nat} {m : Mem} {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat}
    (hlk : lookupFun q "span_eq" = .ok eqDef)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : V.VBytes s P' bs') (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296)
    (hA : V.Abs m s) :
    callAt q d m "span_eq" [.span P o n, .span P' o' n']
      = .ok (m, some (.bool (decide (win bs o n = win bs' o' n')))) :=
  vcallR (fr := eqFrame (.span P o n) (.span P' o' n') (.bool true) (.u32 0) (.u32 0)) hlk
    (fun _ => rfl) rfl (eq_body _ _ hB hin hn hB' hin' hn') hA

/-! ## `span_find_byte` -/

/-- At an index not past the first `c`, the byte is `c` exactly there. -/
theorem findByte_at {c : UInt8} {w : List UInt8} {i : Nat} (hi : i < w.length)
    (hge : i ≤ findByte c w) : w[i]? = some c ↔ findByte c w = i := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i (findByte c w) with hlt | hle
    · exact absurd h (findByte_first hlt)
    · omega
  · intro h
    have := findByte_getElem (c := c) (w := w) (by omega)
    rwa [h] at this

/-- `span_find_byte`'s frame. -/
def findFrame (sv : Value) (c : UInt8) (rV iV nV : Value) : Env :=
  [("s", sv), ("c", .u8 c), ("r", rV), ("i", iV), ("n", nV)]

theorem findFrame_set_n (sv : Value) (c : UInt8) (rV iV nV w : Value) :
    (findFrame sv c rV iV nV).set "n" w = findFrame sv c rV iV w := rfl
theorem findFrame_set_i (sv : Value) (c : UInt8) (rV iV nV w : Value) :
    (findFrame sv c rV iV nV).set "i" w = findFrame sv c rV w nV := rfl
theorem findFrame_set_r (sv : Value) (c : UInt8) (rV iV nV w : Value) :
    (findFrame sv c rV iV nV).set "r" w = findFrame sv c w iV nV := rfl

/-- **`span_find_byte`, on the database.** -/
theorem findByte_body {P : Path} {bs : List UInt8} {o n : Nat} {c : UInt8} (rV iV nV : Value)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    V.VExR q cl findBody s (findFrame (.span P o n) c rV iV nV)
      (fun _ r => outV r = some (.u32 (UInt32.ofNat (findByte c (win bs o n))))) := by
  unfold findBody
  vstep
  rw [findFrame_set_n]
  vstep
  rw [findFrame_set_r]
  have hb : ∀ m, V.Abs m s → evalIndex (m.toStore (findFrame (.span P o n) c
      (.u32 (UInt32.ofNat n)) iV (.u32 (UInt32.ofNat n)))) (.var "n") = .ok n := fun _ _ => by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  have hwl := win_length hin
  have hfl := findByte_le c (win bs o n)
  refine vexr_forN (n := n) hb
    (fun i loc => ∃ iV, loc = findFrame (.span P o n) c
      (.u32 (UInt32.ofNat (if findByte c (win bs o n) < i then findByte c (win bs o n) else n)))
      iV (.u32 (UInt32.ofNat n)))
    ⟨iV, by simp⟩ (fun i loc hi ⟨iV, hloc⟩ => ?_) (fun loc ⟨iV, hloc⟩ => ?_)
  · subst hloc
    rw [findFrame_set_i]
    have hii : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hi' : (UInt32.ofNat i).toNat < n := by omega
    have hlt : o + (UInt32.ofNat i).toNat < bs.length := by omega
    by_cases hf : findByte c (win bs o n) < i
    · -- Found before `i`: `r` stays.
      have hne : (UInt32.ofNat (findByte c (win bs o n)) == UInt32.ofNat n) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (show findByte c (win bs o n) < 4294967296 by omega),
          UInt32.toNat_ofNat_of_lt' hn] at this
        omega
      simp only [hf, if_true]
      vstep
      vstep
      refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
      rw [if_pos (by omega)]
    · have hat := findByte_at (c := c) (w := win bs o n) (i := i) (by omega) (by omega)
      rw [win_getElem? hin hi, Option.some.injEq] at hat
      simp only [hf, if_false]
      have heq : (UInt32.ofNat n == UInt32.ofNat n) = true := by simp
      by_cases hbyte : byteAt bs (o + i) = c
      · -- Found at `i`.
        have hbe : (byteAt bs (o + i) == c) = true := by simp [hbyte]
        vstep
        vstep
        vstep
        rw [findFrame_set_r]
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        rw [hat.mp hbyte, if_pos (by omega)]
      · have hbe : (byteAt bs (o + i) == c) = false := by simp [hbyte]
        vstep
        vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        rw [if_neg (by have := mt hat.mpr hbyte; omega)]
  · subst hloc
    rw [findFrame_set_i]
    refine vexr_ret (veval_var rfl) ?_
    simp only [outV, Option.some.injEq, Value.u32.injEq]
    by_cases hf : findByte c (win bs o n) < n
    · rw [if_pos hf]
    · rw [if_neg hf]; congr 1; omega

/-- **`span_find_byte`, as a call**: the index of the first `c` in the
window, or its length; memory unchanged. -/
theorem findByte_spec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat} {c : UInt8}
    (hlk : lookupFun q "span_find_byte" = .ok findByteDef)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "span_find_byte" [.span P o n, .u8 c]
      = .ok (m, some (.u32 (UInt32.ofNat (findByte c (win bs o n))))) :=
  vcallR (fr := findFrame (.span P o n) c (.u32 0) (.u32 0) (.u32 0)) hlk
    (fun _ => rfl) rfl (findByte_body _ _ _ hB hin hn) hA

/-! ## The parsers' digit loop -/

/-- The digit loop after `i` bytes. -/
def pst (L : UInt64) (w : List UInt8) (i : Nat) : Option UInt64 :=
  if w = [] then none else (w.take i).foldl (stepLim L) (some 0)

theorem pst_succ {L : UInt64} {w : List UInt8} {i : Nat} {b : UInt8} (h : w[i]? = some b) :
    pst L w (i + 1) = stepLim L (pst L w i) b := by
  have hw : w ≠ [] := by rintro rfl; simp at h
  simp only [pst, if_neg hw, List.take_add_one, h, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem pst_length (L : UInt64) (w : List UInt8) : pst L w w.length = digits L w := by
  simp [pst, digits]

theorem pst_zero (L : UInt64) (w : List UInt8) : (pst L w 0).isSome = decide (w ≠ []) := by
  by_cases hw : w = [] <;> simp [pst, hw]

/-- The parsers' frame. -/
def pFrame (sv tv nV iV cV dV accV limV okV : Value) : Env :=
  [("s", sv), ("t", tv), ("n", nV), ("i", iV), ("c", cV), ("d", dV), ("acc", accV),
   ("lim", limV), ("ok", okV)]


theorem pFrame_set_n (sv tv nV iV cV dV accV limV okV w : Value) :
    (pFrame sv tv nV iV cV dV accV limV okV).set "n" w =
      pFrame sv tv w iV cV dV accV limV okV := rfl
theorem pFrame_set_ok (sv tv nV iV cV dV accV limV okV w : Value) :
    (pFrame sv tv nV iV cV dV accV limV okV).set "ok" w =
      pFrame sv tv nV iV cV dV accV limV w := rfl
theorem pFrame_set_t (sv tv nV iV cV dV accV limV okV w : Value) :
    (pFrame sv tv nV iV cV dV accV limV okV).set "t" w =
      pFrame sv w nV iV cV dV accV limV okV := rfl
theorem pFrame_set_lim (sv tv nV iV cV dV accV limV okV w : Value) :
    (pFrame sv tv nV iV cV dV accV limV okV).set "lim" w =
      pFrame sv tv nV iV cV dV accV w okV := rfl
theorem pFrame_set_i (sv tv nV iV cV dV accV limV okV w : Value) :
    (pFrame sv tv nV iV cV dV accV limV okV).set "i" w =
      pFrame sv tv nV w cV dV accV limV okV := rfl

/-- **The digit loop, on the database**: over a span inside an array holding
`bs`, with `lim = L` and `acc = 0`, it ends with `ok` and `acc` as
`digits L` of the window says. -/
theorem digitsLoop_body {P : Path} {bs : List UInt8} {o n : Nat} {L : UInt64} {as : List Stmt}
    {Q : Env → Outcome → Prop} (sv nV iV cV dV okV : Value)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hk : ∀ iV cV dV, V.VExR q cl as s (pFrame sv (.span P o n) (.u32 (UInt32.ofNat n)) iV cV dV
      (.u64 ((digits L (win bs o n)).getD 0)) (.u64 L) (.bool (digits L (win bs o n)).isSome)) Q) :
    V.VExR q cl (digitsLoop ++ as) s
      (pFrame sv (.span P o n) nV iV cV dV (.u64 0) (.u64 L) okV) Q := by
  unfold digitsLoop
  simp only [List.cons_append, List.nil_append]
  vstep
  vstep
  rw [pFrame_set_n, pFrame_set_ok]
  have hwl := win_length hin
  have h0 : decide ((0 : UInt32) < UInt32.ofNat n) = (pst L (win bs o n) 0).isSome := by
    rw [pst_zero, decide_eq_decide, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hn,
      ne_eq, ← List.length_eq_zero_iff, hwl]
    show 0 < n ↔ _
    omega
  have hz : (0 : UInt64) = (pst L (win bs o n) 0).getD 0 := by
    by_cases hw : win bs o n = [] <;> simp [pst, hw]
  rw [h0, hz]
  have hb : ∀ m, V.Abs m s → evalIndex (m.toStore (pFrame sv (.span P o n)
      (.u32 (UInt32.ofNat n)) iV cV dV (.u64 ((pst L (win bs o n) 0).getD 0)) (.u64 L)
      (.bool (pst L (win bs o n) 0).isSome))) (.var "n") = .ok n := fun _ _ => by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  refine vexr_forN (n := n) hb
    (fun i loc => ∃ iV cV dV, loc = pFrame sv (.span P o n) (.u32 (UInt32.ofNat n)) iV cV dV
      (.u64 ((pst L (win bs o n) i).getD 0)) (.u64 L) (.bool (pst L (win bs o n) i).isSome))
    ⟨iV, cV, dV, rfl⟩ (fun i loc hi ⟨iV, cV, dV, hloc⟩ => ?_)
    (fun loc ⟨iV, cV, dV, hloc⟩ => ?_)
  · subst hloc
    rw [pFrame_set_i]
    have hii : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hi' : (UInt32.ofNat i).toNat < n := by omega
    have hlt : o + (UInt32.ofNat i).toNat < bs.length := by omega
    have hst := pst_succ (L := L) (win_getElem? hin hi)
    simp only [hst]
    generalize pst L (win bs o n) i = st
    cases st with
    | none =>
      simp only [Option.isSome_none, Option.getD_none, stepLim]
      vstep
      vstep
      exact vexr_nil ⟨rfl, _, cV, dV, rfl⟩
    | some a =>
      simp only [Option.isSome_some, Option.getD_some]
      unfold digitBody failS
      vstep
      vstep
      vstep
      rw [hii]
      by_cases h1 : byteAt bs (o + i) < 48
      · vstep
        vstep
        vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)), dV, ?_⟩
        simp only [stepLim, h1, if_true, Option.getD_none, Option.isSome_none]
        rfl
      by_cases h2 : 57 < byteAt bs (o + i)
      · vstep
        vstep
        vstep
        vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)), dV, ?_⟩
        simp only [stepLim, h1, h2, if_true, if_false, Option.getD_none, Option.isSome_none]
        rfl
      vstep
      vstep
      vstep
      vstep
      by_cases h3 : (L - ((byteAt bs (o + i)).toUInt64 - 48)) / 10 < a
      · vstep
        vstep
        vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)),
          .u64 ((byteAt bs (o + i)).toUInt64 - 48), ?_⟩
        simp only [stepLim, h1, h2, h3, if_true, if_false, Option.getD_none, Option.isSome_none]
        rfl
      · vstep
        vstep
        refine vexr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)),
          .u64 ((byteAt bs (o + i)).toUInt64 - 48), ?_⟩
        simp only [stepLim, h1, h2, h3, if_false, Option.getD_some, Option.isSome_some]
        rfl
  · subst hloc
    have hl := pst_length L (win bs o n)
    rw [hwl] at hl
    rw [pFrame_set_i, hl]
    exact hk _ cV dV

/-! ## The parsers -/

/-- The parsers' frame on entry. -/
def pFrame0 (sv : Value) (lim : UInt64) : Env :=
  pFrame sv sv (.u32 0) (.u32 0) (.u8 0) (.u64 0) (.u64 0) (.u64 lim) (.bool false)

/-- **`span_parse_u64_ok`, as a call**: whether the window is one or more
digits of value below 2^64 (`parseU64_eq`); memory unchanged. -/
theorem parseU64Ok_spec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_u64_ok" = .ok parseU64OkDef)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "span_parse_u64_ok" [.span P o n]
      = .ok (m, some (.bool (parseU64 (win bs o n)).isSome)) :=
  vcallR (fr := pFrame0 (.span P o n) u64Max) hlk (fun _ => rfl) rfl
    (digitsLoop_body _ _ _ _ _ _ hB hin hn (fun _ _ _ => vexr_ret (veval_var rfl) rfl)) hA

/-- **`span_parse_u64`, as a call**: the window's value when it parses, `0`
otherwise; memory unchanged. -/
theorem parseU64_spec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_u64" = .ok parseU64Def)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "span_parse_u64" [.span P o n]
      = .ok (m, some (.u64 ((parseU64 (win bs o n)).getD 0))) :=
  vcallR (fr := pFrame0 (.span P o n) u64Max) hlk (fun _ => rfl) rfl
    (digitsLoop_body _ _ _ _ _ _ hB hin hn (fun _ _ _ => vexr_ret (veval_var rfl) rfl)) hA

theorem win_cons {bs : List UInt8} {o n : Nat} (h : o + n ≤ bs.length) (hn : 0 < n) :
    win bs o n = byteAt bs o :: win bs (o + 1) (n - 1) := by
  apply List.ext_getElem?
  intro j
  rcases j with _ | j
  · rw [win_getElem? h hn]; rfl
  · simp only [List.getElem?_cons_succ]
    by_cases hj : j < n - 1
    · rw [win_getElem? h (by omega), win_getElem? (by omega) hj]
      congr 2; omega
    · rw [List.getElem?_eq_none (by rw [win_length h]; omega),
        List.getElem?_eq_none (by rw [win_length (by omega)]; omega)]

theorem parseI64_cons_ne {c : UInt8} {w : List UInt8} (h : c ≠ 45) :
    parseI64 (c :: w) = digits 9223372036854775807 (c :: w) := by
  unfold parseI64; split
  · next t ht => exact absurd (List.cons.inj ht).1 h
  · rfl

/-- `span_parse_i64*`'s sign, then the digit loop: `k` gets the result as
`parseI64` says, with `lim = 2^63` exactly when it is negative. -/
theorem signDigits_body {P : Path} {bs : List UInt8} {o n : Nat} {as : List Stmt}
    {Q : Env → Outcome → Prop}
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hk : ∀ (r : Option UInt64) (L : UInt64) tv nV iV cV dV,
      (r.map (0 - ·) = parseI64 (win bs o n)
        ∧ L = 9223372036854775808 ∨ r = parseI64 (win bs o n) ∧ L = 9223372036854775807) →
      V.VExR q cl as s (pFrame (.span P o n) tv nV iV cV dV
        (.u64 (r.getD 0)) (.u64 L) (.bool r.isSome)) Q) :
    V.VExR q cl (signPrefix ++ digitsLoop ++ as) s
      (pFrame0 (.span P o n) 9223372036854775807) Q := by
  unfold signPrefix pFrame0
  simp only [List.cons_append, List.nil_append]
  have hlen : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  by_cases hn0 : n = 0
  · subst hn0
    vstep
    vstep
    refine digitsLoop_body _ _ _ _ _ _ hB hin hn
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inr ⟨?_, rfl⟩))
    simp [win, parseI64]
  have hpos : (0 : UInt32) < UInt32.ofNat n := by
    rw [UInt32.lt_iff_toNat_lt, hlen]; show 0 < n; omega
  have h0n : (0 : UInt32).toNat < n := by show 0 < n; omega
  have hlt0 : o + (0 : UInt32).toNat < bs.length := by show o + 0 < bs.length; omega
  have hz0 : (0 : UInt32).toNat = 0 := rfl
  have hwc := win_cons hin (by omega)
  vstep
  by_cases h45 : byteAt bs o = 45
  · have hsub : (1 : UInt32).toNat + (UInt32.ofNat n - 1).toNat ≤ n := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hlen]; show 1 ≤ n; omega),
        hlen]
      show 1 + (n - 1) ≤ n; omega
    vstep
    vstep
    vstep
    vstep
    rw [pFrame_set_t, pFrame_set_lim]
    have e1 : (1 : UInt32).toNat = 1 := rfl
    have e2 : (UInt32.ofNat n - 1).toNat = n - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hlen]; show 1 ≤ n; omega),
        hlen]; rfl
    rw [e1, e2]
    refine digitsLoop_body _ _ _ _ _ _ hB (by omega) (by omega)
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inl ⟨?_, rfl⟩))
    rw [hwc, h45]; rfl
  · vstep
    vstep
    refine digitsLoop_body _ _ _ _ _ _ hB hin hn
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inr ⟨?_, rfl⟩))
    rw [hwc, parseI64_cons_ne h45]

/-- **`span_parse_i64_ok`, as a call**: whether the window is an optional `-`
and one or more digits of value in `[-2^63, 2^63)` (`parseI64_eq`); memory
unchanged. -/
theorem parseI64Ok_spec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_i64_ok" = .ok parseI64OkDef)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "span_parse_i64_ok" [.span P o n]
      = .ok (m, some (.bool (parseI64 (win bs o n)).isSome)) :=
  vcallR (fr := pFrame0 (.span P o n) 9223372036854775807) hlk (fun _ => rfl) rfl
    (signDigits_body hB hin hn (fun r L _ _ _ _ _ h => vexr_ret (veval_var rfl) (by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [← h] <;> cases r <;> rfl))) hA

/-- **`span_parse_i64`, as a call**: the window's value in two's complement
when it parses, `0` otherwise; memory unchanged. -/
theorem parseI64_spec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_i64" = .ok parseI64Def)
    (hB : V.VBytes s P bs) (hin : o + n ≤ bs.length) (hn : n < 4294967296) (hA : V.Abs m s) :
    callAt q d m "span_parse_i64" [.span P o n]
      = .ok (m, some (.u64 ((parseI64 (win bs o n)).getD 0))) := by
  refine vcallR (fr := pFrame0 (.span P o n) 9223372036854775807) hlk (fun _ => rfl) rfl
    (signDigits_body hB hin hn (fun r L _ _ _ _ _ h => ?_)) hA
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · vstep
    vstep
    refine vexr_ret (veval_var rfl) ?_
    rw [← h]; cases r <;> rfl
  · vstep
    vstep
    refine vexr_ret (veval_var rfl) ?_
    rw [← h]; rfl

end SpanLib
end Amcc.View
