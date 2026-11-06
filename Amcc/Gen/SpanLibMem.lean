import Amcc.Gen.MemStep

/-!
# The span library at the memory level (card `ssim-read`)

`span-lib`'s call specifications are on the database view, where a span's
array must be part of the database. The ssim reader reads a caller's line
from anywhere, so it needs them on one memory: these are `View/SpanLib.lean`'s
proofs, step for step, with `MR` (`Gen/MemStep.lean`) in place of `VExR`
(span-lib's "what remains": a memory-level form of the specs).
-/

namespace Amcc.Gen.SpanLibMem

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen.MemStep
open Amcc.Gen.SpanLib
open Amcc.View (byteAt)
open Amcc.View.SpanLib (eqFrame eqFrame_set_n eqFrame_set_i eqFrame_set_ok take_succ_eq_iff)
open Amcc.View.SpanLib (win_length win_getElem? findByte_at findFrame findFrame_set_n findFrame_set_i
  findFrame_set_r pst pst_succ pst_length pst_zero pFrame pFrame_set_n pFrame_set_ok pFrame_set_t
  pFrame_set_lim pFrame_set_i pFrame0 win_cons parseI64_cons_ne)

variable {q : Program} {cl : Cl} {m : Mem}

/-- **`span_eq`, on one memory** (card `thash-strkey`). -/
theorem eq_mbody {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat} (iV nV : Value)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : readMem m P' = some (.arr (bs'.map .u8))) (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296) :
    MR q cl eqBody m (eqFrame (.span P o n) (.span P' o' n') (.bool true) iV nV)
      (fun _ r => outV r = some (.bool (decide (win bs o n = win bs' o' n')))) := by
  unfold eqBody
  mstep
  rw [eqFrame_set_n]
  by_cases hnn : n = n'
  · subst hnn
    have hc : (UInt32.ofNat n != UInt32.ofNat n) = false := by simp
    mstep
    mstep
    have hb : evalIndex (m.toStore (eqFrame (.span P o n) (.span P' o' n)
        (.bool true) iV (.u32 (UInt32.ofNat n)))) (.var "n") = .ok n := by
      show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
      rw [UInt32.toNat_ofNat_of_lt' hn]
    refine mr_forN (n := n) hb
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
        mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        simp only [eqFrame, hstep, hbyte, and_true]
      · have hbne : (byteAt bs (o + i) != byteAt bs' (o' + i)) = true := by simp [hbyte]
        mstep
        mstep
        rw [eqFrame_set_ok]
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        simp only [eqFrame, hstep, hbyte, and_false, Option.some.injEq, decide_false]
    · subst hloc
      rw [eqFrame_set_i]
      refine mr_ret (ev_var rfl) ?_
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
    mstep
    refine mr_ret rfl ?_
    simp [outV, hne]

/-- **`span_eq`, as a call, on one memory**: true exactly when the two
windows are equal; memory unchanged. -/
theorem eq_mspec {d : Nat} {m : Mem} {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat}
    (hlk : lookupFun q "span_eq" = .ok eqDef)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : readMem m P' = some (.arr (bs'.map .u8))) (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296) :
    callAt q d m "span_eq" [.span P o n, .span P' o' n']
      = .ok (m, some (.bool (decide (win bs o n = win bs' o' n')))) :=
  mr_callR (fr := eqFrame (.span P o n) (.span P' o' n') (.bool true) (.u32 0) (.u32 0)) hlk
    rfl rfl (eq_mbody _ _ hB hin hn hB' hin' hn')

/-- **`span_find_byte`, on one memory.** -/
theorem findByte_mbody {P : Path} {bs : List UInt8} {o n : Nat} {c : UInt8} (rV iV nV : Value)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    MR q cl findBody m (findFrame (.span P o n) c rV iV nV)
      (fun _ r => outV r = some (.u32 (UInt32.ofNat (findByte c (win bs o n))))) := by
  unfold findBody
  mstep
  rw [findFrame_set_n]
  mstep
  rw [findFrame_set_r]
  have hb : evalIndex (m.toStore (findFrame (.span P o n) c
      (.u32 (UInt32.ofNat n)) iV (.u32 (UInt32.ofNat n)))) (.var "n") = .ok n := by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  have hwl := win_length hin
  have hfl := findByte_le c (win bs o n)
  refine mr_forN (n := n) hb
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
      mstep
      mstep
      refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
      rw [if_pos (by omega)]
    · have hat := findByte_at (c := c) (w := win bs o n) (i := i) (by omega) (by omega)
      rw [win_getElem? hin hi, Option.some.injEq] at hat
      simp only [hf, if_false]
      have heq : (UInt32.ofNat n == UInt32.ofNat n) = true := by simp
      by_cases hbyte : byteAt bs (o + i) = c
      · -- Found at `i`.
        have hbe : (byteAt bs (o + i) == c) = true := by simp [hbyte]
        mstep
        mstep
        mstep
        rw [findFrame_set_r]
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        rw [hat.mp hbyte, if_pos (by omega)]
      · have hbe : (byteAt bs (o + i) == c) = false := by simp [hbyte]
        mstep
        mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), ?_⟩
        rw [if_neg (by have := mt hat.mpr hbyte; omega)]
  · subst hloc
    rw [findFrame_set_i]
    refine mr_ret (ev_var rfl) ?_
    simp only [outV, Option.some.injEq, Value.u32.injEq]
    by_cases hf : findByte c (win bs o n) < n
    · rw [if_pos hf]
    · rw [if_neg hf]; congr 1; omega

theorem findByte_mspec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat} {c : UInt8}
    (hlk : lookupFun q "span_find_byte" = .ok findByteDef)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "span_find_byte" [.span P o n, .u8 c]
      = .ok (m, some (.u32 (UInt32.ofNat (findByte c (win bs o n))))) :=
  mr_callR (fr := findFrame (.span P o n) c (.u32 0) (.u32 0) (.u32 0)) hlk
    rfl rfl (findByte_mbody _ _ _ hB hin hn)

/-- **The digit loop, on one memory**: over a span inside an array holding
`bs`, with `lim = L` and `acc = 0`, it ends with `ok` and `acc` as
`digits L` of the window says. -/
theorem digitsLoop_mbody {P : Path} {bs : List UInt8} {o n : Nat} {L : UInt64} {as : List Stmt}
    {Q : Env → Outcome → Prop} (sv nV iV cV dV okV : Value)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hk : ∀ iV cV dV, MR q cl as m (pFrame sv (.span P o n) (.u32 (UInt32.ofNat n)) iV cV dV
      (.u64 ((digits L (win bs o n)).getD 0)) (.u64 L) (.bool (digits L (win bs o n)).isSome)) Q) :
    MR q cl (digitsLoop ++ as) m
      (pFrame sv (.span P o n) nV iV cV dV (.u64 0) (.u64 L) okV) Q := by
  unfold digitsLoop
  simp only [List.cons_append, List.nil_append]
  mstep
  mstep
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
  have hb : evalIndex (m.toStore (pFrame sv (.span P o n)
      (.u32 (UInt32.ofNat n)) iV cV dV (.u64 ((pst L (win bs o n) 0).getD 0)) (.u64 L)
      (.bool (pst L (win bs o n) 0).isSome))) (.var "n") = .ok n := by
    show (Except.ok (UInt32.ofNat n).toNat : Except Err Nat) = .ok n
    rw [UInt32.toNat_ofNat_of_lt' hn]
  refine mr_forN (n := n) hb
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
      mstep
      mstep
      exact mr_nil ⟨rfl, _, cV, dV, rfl⟩
    | some a =>
      simp only [Option.isSome_some, Option.getD_some]
      unfold digitBody failS
      mstep
      mstep
      mstep
      rw [hii]
      by_cases h1 : byteAt bs (o + i) < 48
      · mstep
        mstep
        mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)), dV, ?_⟩
        simp only [stepLim, h1, if_true, Option.getD_none, Option.isSome_none]
        rfl
      by_cases h2 : 57 < byteAt bs (o + i)
      · mstep
        mstep
        mstep
        mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)), dV, ?_⟩
        simp only [stepLim, h1, h2, if_true, if_false, Option.getD_none, Option.isSome_none]
        rfl
      mstep
      mstep
      mstep
      mstep
      by_cases h3 : (L - ((byteAt bs (o + i)).toUInt64 - 48)) / 10 < a
      · mstep
        mstep
        mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)),
          .u64 ((byteAt bs (o + i)).toUInt64 - 48), ?_⟩
        simp only [stepLim, h1, h2, h3, if_true, if_false, Option.getD_none, Option.isSome_none]
        rfl
      · mstep
        mstep
        refine mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 (byteAt bs (o + i)),
          .u64 ((byteAt bs (o + i)).toUInt64 - 48), ?_⟩
        simp only [stepLim, h1, h2, h3, if_false, Option.getD_some, Option.isSome_some]
        rfl
  · subst hloc
    have hl := pst_length L (win bs o n)
    rw [hwl] at hl
    rw [pFrame_set_i, hl]
    exact hk _ cV dV

/-- **`span_parse_u64_ok`, as a call**: whether the window is one or more
digits of value below 2^64 (`parseU64_eq`); memory unchanged. -/
theorem parseU64Ok_mspec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_u64_ok" = .ok parseU64OkDef)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "span_parse_u64_ok" [.span P o n]
      = .ok (m, some (.bool (parseU64 (win bs o n)).isSome)) :=
  mr_callR (fr := pFrame0 (.span P o n) u64Max) hlk rfl rfl
    (digitsLoop_mbody _ _ _ _ _ _ hB hin hn (fun _ _ _ => mr_ret (ev_var rfl) rfl))

/-- **`span_parse_u64`, as a call**: the window's value when it parses, `0`
otherwise; memory unchanged. -/
theorem parseU64_mspec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_u64" = .ok parseU64Def)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "span_parse_u64" [.span P o n]
      = .ok (m, some (.u64 ((parseU64 (win bs o n)).getD 0))) :=
  mr_callR (fr := pFrame0 (.span P o n) u64Max) hlk rfl rfl
    (digitsLoop_mbody _ _ _ _ _ _ hB hin hn (fun _ _ _ => mr_ret (ev_var rfl) rfl))

/-- `span_parse_i64*`'s sign, then the digit loop: `k` gets the result as
`parseI64` says, with `lim = 2^63` exactly when it is negative. -/
theorem signDigits_mbody {P : Path} {bs : List UInt8} {o n : Nat} {as : List Stmt}
    {Q : Env → Outcome → Prop}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hk : ∀ (r : Option UInt64) (L : UInt64) tv nV iV cV dV,
      (r.map (0 - ·) = parseI64 (win bs o n)
        ∧ L = 9223372036854775808 ∨ r = parseI64 (win bs o n) ∧ L = 9223372036854775807) →
      MR q cl as m (pFrame (.span P o n) tv nV iV cV dV
        (.u64 (r.getD 0)) (.u64 L) (.bool r.isSome)) Q) :
    MR q cl (signPrefix ++ digitsLoop ++ as) m
      (pFrame0 (.span P o n) 9223372036854775807) Q := by
  unfold signPrefix pFrame0
  simp only [List.cons_append, List.nil_append]
  have hlen : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  by_cases hn0 : n = 0
  · subst hn0
    mstep
    mstep
    refine digitsLoop_mbody _ _ _ _ _ _ hB hin hn
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inr ⟨?_, rfl⟩))
    simp [win, parseI64]
  have hpos : (0 : UInt32) < UInt32.ofNat n := by
    rw [UInt32.lt_iff_toNat_lt, hlen]; show 0 < n; omega
  have h0n : (0 : UInt32).toNat < n := by show 0 < n; omega
  have hlt0 : o + (0 : UInt32).toNat < bs.length := by show o + 0 < bs.length; omega
  have hz0 : (0 : UInt32).toNat = 0 := rfl
  have hwc := win_cons hin (by omega)
  mstep
  by_cases h45 : byteAt bs o = 45
  · have hsub : (1 : UInt32).toNat + (UInt32.ofNat n - 1).toNat ≤ n := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hlen]; show 1 ≤ n; omega),
        hlen]
      show 1 + (n - 1) ≤ n; omega
    mstep
    mstep
    mstep
    mstep
    rw [pFrame_set_t, pFrame_set_lim]
    have e1 : (1 : UInt32).toNat = 1 := rfl
    have e2 : (UInt32.ofNat n - 1).toNat = n - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hlen]; show 1 ≤ n; omega),
        hlen]; rfl
    rw [e1, e2]
    refine digitsLoop_mbody _ _ _ _ _ _ hB (by omega) (by omega)
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inl ⟨?_, rfl⟩))
    rw [hwc, h45]; rfl
  · mstep
    mstep
    refine digitsLoop_mbody _ _ _ _ _ _ hB hin hn
      (fun iV cV dV => hk _ _ _ _ _ _ _ (.inr ⟨?_, rfl⟩))
    rw [hwc, parseI64_cons_ne h45]

/-- **`span_parse_i64_ok`, as a call**: whether the window is an optional `-`
and one or more digits of value in `[-2^63, 2^63)` (`parseI64_eq`); memory
unchanged. -/
theorem parseI64Ok_mspec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_i64_ok" = .ok parseI64OkDef)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "span_parse_i64_ok" [.span P o n]
      = .ok (m, some (.bool (parseI64 (win bs o n)).isSome)) :=
  mr_callR (fr := pFrame0 (.span P o n) 9223372036854775807) hlk rfl rfl
    (signDigits_mbody hB hin hn (fun r L _ _ _ _ _ h => mr_ret (ev_var rfl) (by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [← h] <;> cases r <;> rfl)))

/-- **`span_parse_i64`, as a call**: the window's value in two's complement
when it parses, `0` otherwise; memory unchanged. -/
theorem parseI64_mspec {d : Nat} {m : Mem} {P : Path} {bs : List UInt8} {o n : Nat}
    (hlk : lookupFun q "span_parse_i64" = .ok parseI64Def)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "span_parse_i64" [.span P o n]
      = .ok (m, some (.u64 ((parseI64 (win bs o n)).getD 0))) := by
  refine mr_callR (fr := pFrame0 (.span P o n) 9223372036854775807) hlk rfl rfl
    (signDigits_mbody hB hin hn (fun r L _ _ _ _ _ h => ?_))
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · mstep
    mstep
    refine mr_ret (ev_var rfl) ?_
    rw [← h]; cases r <;> rfl
  · mstep
    mstep
    refine mr_ret (ev_var rfl) ?_
    rw [← h]; rfl


end Amcc.Gen.SpanLibMem
