import Amcc.Gen.SsimLibProof
import Amcc.Gen.SmallstrStrptr
import Amcc.Gen.VarlenProof

/-!
# The generated ssim readers' call specifications (card `ssim-read`)

Memory level, on a row at path `o` holding the abstract row `r`
(`RowRep`): each field reader `C_f_ReadStrptrMaybe` (`readField_spec`), the
dispatch `C_ReadFieldMaybe`, and the line reader `C_ReadStrptrMaybe`, which
computes `readLine` (`Gen/SsimModel.lean`) — so the requirement properties
of `Gen/SsimReq.lean` are properties of the generated code.

The line is a span over any `u8` array apart from the row.
-/

namespace Amcc.Gen.SsimProof

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen.MemStep
open Templates.Ssim
open Amcc.Gen.SsimModel
open Amcc.Gen.SpanLib (win parseU64 parseI64 toInt64 parseU64OkDef parseU64Def parseI64OkDef
  parseI64Def findByteDef findByte)
open Amcc.Gen.SsimLib (isSafe isWs findP skipWsDef findWsDef findUnsafeDef)
open Amcc.View (byteAt)
open Amcc.View.SpanLib (win_length win_getElem?)

/-! ## A row's representation -/

/-- The memory value of a scalar field holding `v`. -/
def scalarOf : Kind → Val → Option Value
  | .u8, .num n => some (.u8 (UInt8.ofNat n))
  | .u32, .num n => some (.u32 (UInt32.ofNat n))
  | .u64, .num n => some (.u64 (UInt64.ofNat n))
  | .i64, .int i => some (.u64 (wordOfInt i))
  | .bool, .bool b => some (.bool b)
  | _, _ => none

/-- **Field `f` of the row at `o` holds `v`**: a scalar of the field's type
and width, or an `rpascal` string (`Smallstr.Rep`). -/
def FldRep (m : Mem) (o : Path) (f : Fld) (v : Val) : Prop :=
  match f.kind with
  | .str n => ∃ w, v = .str w ∧ Amcc.Gen.Smallstr.Rep f.c n m o w
  -- card `ssim-arrays`: a tail (`Varlen.Rep`)
  | .tail n => ∃ w, v = .str w ∧ Amcc.Gen.Varlen.Rep f.c n m o w
  -- card `ssim-arrays`: a fixed byte array holds exactly its `n` bytes
  | .fixed n => ∃ w, v = .str w ∧ w.length = n ∧ n < 2 ^ 32 ∧ rdP m o f.c = some (.arr (w.map .u8))
  | k => ValidV k v ∧ ∃ x, scalarOf k v = some x ∧ rdP m o f.c = some x

/-- What a field's reader may write: the field, and a string's count. -/
def FFoot (o : Path) (f : Fld) (p : Path) : Prop :=
  p = fldPath o f.c ∨ p = fldPath o (Amcc.Gen.Smallstr.cntF f.c)

/-! ## The numeric readers -/

/-- A number stored into a field of type `t`. -/
def castv : ScalarTy → UInt64 → Value
  | .u8, v => .u8 v.toUInt8
  | .u32, v => .u32 v.toUInt32
  | _, v => .u64 v

def nFrame (o : Path) (sv okV vV : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_ok", okV), ("_v", vV)]

variable {q : Program} {d : Nat}

/-- **The numeric readers' body**: with the parse's predicate and value
calls answering as `r`, it stores the number when `r` is some `v` within
`lim`, returning whether it did; otherwise it writes nothing. -/
theorem numBody_ex {f : Fld} {okFn valFn : Ident} {lim : Option Nat} {t : ScalarTy}
    (ht : t = .u8 ∨ t = .u32 ∨ t = .u64) (hl : ∀ l, lim = some l → l < 2 ^ 64) {m : Mem} {o : Path} {sv : Value} {r : Option UInt64} {w0 : Value}
    (hok : callAt q d m okFn [sv] = .ok (m, some (.bool r.isSome)))
    (hval : callAt q d m valFn [sv] = .ok (m, some (.u64 (r.getD 0))))
    (hf : rdP m o f.c = some w0) :
    Ex q (cl q (d + 1)) (numBody f okFn valFn lim t) (m.toStore (nFrame o sv (.bool false) (.u64 0)))
      (fun σ out => ∃ m', σ.toMem = m' ∧
        match r.filter (fun v => lim.all (v.toNat ≤ ·)) with
        | some v => m' = wrP m o f.c (castv t v) ∧ outV out = some (.bool true)
        | none => m' = m ∧ outV out = some (.bool false)) := by
  have hst : ∀ (loc : Env) (v : UInt64), loc.get? "_v" = some (.u64 v) →
      evalExpr (m.toStore loc) (if t == .u64 then .rd (.var "_v") else .cast t (.rd (.var "_v")))
        = .ok (castv t v) := by
    intro loc v h
    rcases ht with rfl | rfl | rfl
    · rw [if_neg (by decide)]; exact me_cast (ev_var h) rfl
    · rw [if_neg (by decide)]; exact me_cast (ev_var h) rfl
    · rw [if_pos (by decide)]; exact ev_var h
  unfold numBody
  refine ex_cons (x_call_some (x := "_ok") rfl (by simp [List.mapM, ev_var]; rfl) hok) ?_
  cases hr : r with
  | none =>
    refine ex_cond (β := false) (ev_var rfl) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_cons rfl ?_
    refine ex_ret (by simp only [execAt, ev_var, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
    simp [Option.filter, outV]
  | some v =>
    refine ex_cond (β := true) (ev_var rfl) ?_
    simp only [if_true, Option.isSome_some]
    refine ex_blk ?_
    rw [hr] at hval
    refine ex_cons (x_call_some (x := "_v") rfl (by simp [List.mapM, ev_var]; rfl) hval) ?_
    cases lim with
    | none =>
      refine ex_cons (x_set_pq (x := "row") rfl hf (hst _ v rfl)) ?_
      refine ex_ret (by simp only [execAt, ev_var, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
      simp [Option.filter, outV]
    | some l =>
      have hle : evalExpr (m.toStore ((nFrame o sv (.bool true) (.u64 0)).set "_v" (.u64 v)))
          (.bin .le (.rd (.var "_v")) (.lit (.u64 (UInt64.ofNat l)))) =
          .ok (.bool (decide (v ≤ UInt64.ofNat l))) :=
        ev_bin_ok (by decide) (by decide) (ev_var rfl) rfl rfl
      refine ex_cons (x_set_var (v := .bool true) rfl hle) ?_
      have hl' := hl l rfl
      have hiff : v ≤ UInt64.ofNat l ↔ v.toNat ≤ l := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl']
      by_cases hvl : v ≤ UInt64.ofNat l
      · simp only [hvl, decide_true]
        refine ex_cond (β := true) (ev_var rfl) ?_
        simp only [if_true]
        refine ex_cons (x_set_pq (x := "row") rfl hf (hst _ v rfl)) ?_
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
        simp [Option.filter, outV, hiff.mp hvl]
      · simp only [hvl, decide_false]
        refine ex_cond (β := false) (ev_var rfl) ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
        have hn : ¬ v.toNat ≤ l := fun h => hvl (hiff.mpr h)
        simp [Option.filter, outV, hn]

/-! ## The field readers, as calls -/

theorem wordOfInt_toInt64 (v : UInt64) : wordOfInt (toInt64 v) = v := by
  have hlt := UInt64.toNat_lt v
  unfold toInt64 wordOfInt
  by_cases h : v.toNat < 2 ^ 63
  · rw [if_pos h, if_pos (by omega)]; simp
  · rw [if_neg h, if_neg (by omega)]
    apply UInt64.toNat_inj.mp
    have hx : (UInt64.ofNat (-((v.toNat : Int) - 2 ^ 64)).toNat).toNat = 2 ^ 64 - v.toNat := by
      rw [UInt64.toNat_ofNat']; omega
    rw [UInt64.toNat_sub, hx, UInt64.toNat_zero]
    omega

/-- The library functions the generated readers call, at their definitions. -/
structure Lib (q : Program) : Prop where
  u64ok : lookupFun q "span_parse_u64_ok" = .ok parseU64OkDef
  u64 : lookupFun q "span_parse_u64" = .ok parseU64Def
  i64ok : lookupFun q "span_parse_i64_ok" = .ok parseI64OkDef
  i64 : lookupFun q "span_parse_i64" = .ok parseI64Def
  find : lookupFun q "span_find_byte" = .ok findByteDef
  skip : lookupFun q "ssim_skip_ws" = .ok skipWsDef
  fws : lookupFun q "ssim_find_ws" = .ok findWsDef
  unsafeF : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef

/-- A numeric field's reader. -/
def numDef (owner : Ident) (f : Fld) (okFn valFn : Ident) (lim : Option Nat) (t : ScalarTy) : FunDef :=
  { name := fieldReadName owner f, params := [("row", .ptr (.strct owner)), ("s", .span)],
    ret := some (.scalar .bool), locals := [LocalDef.zeroed "_ok" .bool, LocalDef.zeroed "_v" .u64],
    body := Stmt.block (numBody f okFn valFn lim t) }

theorem num_call {owner : Ident} {f : Fld} {okFn valFn : Ident} {lim : Option Nat} {t : ScalarTy}
    (ht : t = .u8 ∨ t = .u32 ∨ t = .u64) (hl : ∀ l, lim = some l → l < 2 ^ 64)
    (hlk : lookupFun q (fieldReadName owner f) = .ok (numDef owner f okFn valFn lim t))
    {m : Mem} {o : Path} {P : Path} {a n : Nat} {r : Option UInt64} {w0 : Value}
    (hok : callAt q d m okFn [.span P a n] = .ok (m, some (.bool r.isSome)))
    (hval : callAt q d m valFn [.span P a n] = .ok (m, some (.u64 (r.getD 0))))
    (hf : rdP m o f.c = some w0) :
    ∃ m', callAt q (d + 1) m (fieldReadName owner f) [.ptr o, .span P a n] =
        .ok (m', some (.bool (r.filter (fun v => lim.all (v.toNat ≤ ·))).isSome)) ∧
      match r.filter (fun v => lim.all (v.toNat ≤ ·)) with
      | some v => m' = wrP m o f.c (castv t v)
      | none => m' = m := by
  have hfr : buildFrame m (numDef owner f okFn valFn lim t) [.ptr o, .span P a n]
      = .ok (nFrame o (.span P a n) (.bool false) (.u64 0)) := rfl
  obtain ⟨m', rv, hc, m'', hm, hpost⟩ := callAt_ex (R := fun m' rv => ∃ m'', m' = m'' ∧
      match r.filter (fun v => lim.all (v.toNat ≤ ·)) with
      | some v => m'' = wrP m o f.c (castv t v) ∧ rv = some (.bool true)
      | none => m'' = m ∧ rv = some (.bool false)) hlk hfr rfl
    (by
      obtain ⟨σ, out, h1, m', h2, h3⟩ := numBody_ex (q := q) (d := d) ht hl hok hval hf
      exact ⟨σ, out, h1, m', h2, h3⟩)
  rw [← hm] at hpost
  refine ⟨m', ?_, ?_⟩
  · rw [hc]
    cases e : r.filter (fun v => lim.all (v.toNat ≤ ·)) <;> rw [e] at hpost <;> rw [hpost.2] <;> rfl
  · cases e : r.filter (fun v => lim.all (v.toNat ≤ ·)) <;> rw [e] at hpost <;> exact hpost.1

/-! ### `bool` -/

def bFrame (o : Path) (sv okV cV : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_ok", okV), ("_c", cV)]

/-- What `bool`'s reader stores, if anything. -/
def boolOf (b : UInt8) : Option Bool :=
  if b = 89 ∨ b = 49 then some true else if b = 78 ∨ b = 48 then some false else none

theorem readVal_bool_win {w : List UInt8} :
    readVal .bool w = (if w.length = 1 then boolOf (w.headD 0) else none).map Val.bool := by
  simp only [readVal, boolOf]
  match w with
  | [] => simp
  | [b] =>
    simp only [List.length_singleton, if_true, List.headD_cons, List.cons.injEq, and_true]
    by_cases h1 : b = 89 ∨ b = 49
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : b = 78 ∨ b = 48
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]; rfl
  | _ :: _ :: _ => simp

theorem bool_ex {f : Fld} {m : Mem} {o P : Path} {bs : List UInt8} {a n : Nat} {w0 : Value}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296)
    (hf : rdP m o f.c = some w0) :
    Ex q (cl q d) (boolBody f) (m.toStore (bFrame o (.span P a n) (.bool false) (.u8 0)))
      (fun σ out => ∃ m', σ.toMem = m' ∧
        match readVal .bool (win bs a n) with
        | some (.bool b) => m' = wrP m o f.c (.bool b) ∧ outV out = some (.bool true)
        | _ => m' = m ∧ outV out = some (.bool false)) := by
  rw [readVal_bool_win, win_length hin]
  unfold boolBody
  refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
  by_cases h1 : n = 1
  · subst h1
    refine ex_cond (β := true) (me_bin (o := .eq) (by decide) (by decide) (me_spanLen (ev_var rfl)) rfl
      (by simp [evalBin])) ?_
    simp only [if_true]
    refine ex_blk ?_
    refine ex_cons (x_set_var rfl (me_spanAt (i := 0) (ev_var rfl) rfl hB hin (by decide))) ?_
    have hw : (win bs a 1).headD 0 = byteAt bs a := by
      have := win_getElem? hin (i := 0) (by decide)
      simp only [Nat.add_zero] at this
      cases e : win bs a 1 with
      | nil => rw [e] at this; simp at this
      | cons x xs => rw [e] at this; simp at this; simp [this]
    simp only [Nat.add_zero, if_true, hw, boolOf]
    have hc : ∀ k : Nat, evalExpr (m.toStore ((((bFrame o (.span P a 1) (.bool false) (.u8 0)).set "_ok"
        (.bool false)).set "_c" (.u8 (byteAt bs a))))) (.bin .eq (.rd (.var "_c")) (.lit (.u8 (UInt8.ofNat k))))
        = .ok (.bool (byteAt bs a == UInt8.ofNat k)) := fun k =>
      me_bin (o := .eq) (by decide) (by decide) (ev_var rfl) rfl rfl
    by_cases hy : byteAt bs a = 89 ∨ byteAt bs a = 49
    · refine ex_cond (β := true) (me_lor (hc 89) (hc 49) |>.trans (by
        rcases hy with h | h <;> simp [h])) ?_
      simp only [if_true]
      refine ex_blk ?_
      refine ex_cons (x_set_pq (x := "row") rfl hf rfl) ?_
      refine ex_cons (x_set_var rfl rfl) ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
      simp only [if_pos hy, Option.map_some]
      exact ⟨rfl, rfl⟩
    · have hy' : (byteAt bs a == UInt8.ofNat 89 || byteAt bs a == UInt8.ofNat 49) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun e => hy (Or.inl e), fun e => hy (Or.inr e)⟩
      refine ex_cond (β := false) (me_lor (hc 89) (hc 49) |>.trans (by rw [hy'])) ?_
      simp only [Bool.false_eq_true, if_false]
      by_cases hz : byteAt bs a = 78 ∨ byteAt bs a = 48
      · refine ex_cond (β := true) (me_lor (hc 78) (hc 48) |>.trans (by
          rcases hz with h | h <;> simp [h])) ?_
        simp only [if_true]
        refine ex_blk ?_
        refine ex_cons (x_set_pq (x := "row") rfl hf rfl) ?_
        refine ex_cons (x_set_var rfl rfl) ?_
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
        simp only [if_neg hy, if_pos hz, Option.map_some]
        exact ⟨rfl, rfl⟩
      · have hz' : (byteAt bs a == UInt8.ofNat 78 || byteAt bs a == UInt8.ofNat 48) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun e => hz (Or.inl e), fun e => hz (Or.inr e)⟩
        refine ex_cond (β := false) (me_lor (hc 78) (hc 48) |>.trans (by rw [hz'])) ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
        simp only [if_neg hy, if_neg hz, Option.map_none]
        exact ⟨rfl, rfl⟩
  · have hne : (UInt32.ofNat n == (1 : UInt32)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg UInt32.toNat e
      rw [UInt32.toNat_ofNat_of_lt' hn] at this
      exact h1 this
    refine ex_cond (β := false) (me_bin (o := .eq) (by decide) (by decide) (me_spanLen (ev_var rfl)) rfl
      (by simp only [evalBin]; rw [show UInt32.ofNat 1 = (1 : UInt32) from rfl, hne])) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_cons rfl ?_
    refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ⟨_, rfl, ?_⟩
    simp only [h1, if_false, Option.map_none]
    exact ⟨rfl, rfl⟩

/-! ### Strings -/

theorem findUnsafe_mspec' {m : Mem} (hU : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef)
    {P : Path} {bs : List UInt8} {o n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296) :
    callAt q d m "ssim_find_unsafe" [.span P o n]
      = .ok (m, some (.u32 (UInt32.ofNat (findP (fun c => !isSafe c) (win bs o n))))) :=
  Amcc.Gen.SsimLibProof.findUnsafe_mspec hU hB hin hn

def sFrame (o : Path) (sv okV uV : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_ok", okV), ("_u", uV)]

theorem str_ex {owner : Ident} {f : Fld} {N : Nat} (hN : N < 256)
    (hset : lookupFun q (Templates.Smallstr.names owner f.c).setStrptr
      = .ok (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names owner f.c) owner f.c N))
    (hU : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef)
    {m : Mem} {o P : Path} {bs : List UInt8} {a n : Nat} {v0 : List UInt8}
    (hR : Amcc.Gen.Smallstr.Rep f.c N m o v0)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296) :
    Ex q (cl q (d + 1)) (strBody owner f N) (m.toStore (sFrame o (.span P a n) (.bool false) (.u32 0)))
      (fun σ out => match readVal (.str N) (win bs a n) with
        | some _ => Amcc.Gen.Smallstr.Rep f.c N σ.toMem o (win bs a n) ∧
            PWrites (Amcc.Gen.Smallstr.Foot o f.c) m σ.toMem ∧ outV out = some (.bool true)
        | none => σ.toMem = m ∧ outV out = some (.bool false)) := by
  have hwl := win_length hin
  have hN32 : (UInt32.ofNat N).toNat = N := UInt32.toNat_ofNat_of_lt' (show N < 4294967296 by omega)
  have hn32 : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  simp only [readVal]
  unfold strBody
  refine ex_cons (x_set_var rfl (me_bin (o := .le) (by decide) (by decide) (me_spanLen (ev_var rfl)) rfl rfl)) ?_
  by_cases hle : n ≤ N
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat N) = true := by
      simp [UInt32.le_iff_toNat_le, hN32, hn32, hle]
    refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [if_true]
    refine ex_blk ?_
    refine ex_cons (x_call_some (x := "_u") rfl (by simp [List.mapM, ev_var]; rfl)
      (findUnsafe_mspec' hU hB hin hn)) ?_
    refine ex_cons (x_set_var rfl (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl)
      (me_spanLen (ev_var rfl)) rfl)) ?_
    have hfl := findP_le (fun c => !isSafe c) (win bs a n)
    have hiff : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = true ↔
        findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length := by
      rw [hwl, beq_iff_eq]
      constructor
      · intro e
        have := congrArg UInt32.toNat e
        rwa [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) (win bs a n) < 4294967296 by omega), hn32] at this
      · intro e; rw [e]
    by_cases hs : findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length
    · refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hiff.mpr hs])) ?_
      simp only [if_true]
      obtain ⟨m', hc, hRep, hW⟩ := Amcc.Gen.Smallstr.setStrptr_spec hset hN hR
        (P := P) (off := a) (len := n) (s := win bs a n) ⟨bs, hB, hin, hn, rfl⟩ d
      refine ex_cons (x_call_none (by simp [List.mapM, ev_var]; rfl) hc) ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      rw [if_pos ⟨by rw [hwl]; exact hle, hs⟩]
      refine ⟨?_, hW, by simp [outV, hiff.mpr hs]⟩
      have : Amcc.Gen.Smallstr.setM N (win bs a n) = win bs a n := by
        unfold Amcc.Gen.Smallstr.setM; exact List.take_of_length_le (by rw [hwl]; exact hle)
      rw [this] at hRep; exact hRep
    · have hb : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = false := by
        cases e : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n)
        · rfl
        · exact absurd (hiff.mp e) hs
      refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hb])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      rw [if_neg (fun h => hs h.2)]
      exact ⟨rfl, by simp [outV, hb]⟩
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat N) = false := by
      simp [UInt32.le_iff_toNat_le, hN32, hn32, hle]
    refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_cons rfl ?_
    refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
    rw [if_neg (fun h => hle (by omega))]
    exact ⟨rfl, by simp [outV, hle']⟩

/-! ### card `ssim-arrays`: a `Varlen` tail -/

def tFrame (o : Path) (sv okV uV nV iV : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_ok", okV), ("_u", uV), ("_n", nV), ("_i", iV)]

theorem tailLim_iff {K n : Nat} (hn : n < 4294967296) : n ≤ tailLim K ↔ n ≤ K := by
  unfold tailLim; omega

/-- **The tail reader's body**: within the capacity and quote-safe, the
tail becomes the span's bytes (copied forward, the row's own array as the
source included) and it returns `true`; otherwise nothing is written. -/
theorem tail_ex {f : Fld} {K : Nat}
    (hU : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef)
    {m : Mem} {o P : Path} {bs : List UInt8} {a n : Nat} {v0 : List UInt8}
    (hR : Amcc.Gen.Varlen.Rep f.c K m o v0)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296) :
    Ex q (cl q (d + 1)) (tailBody f K)
      (m.toStore (tFrame o (.span P a n) (.bool false) (.u32 0) (.u32 0) (.u32 0)))
      (fun σ out => match readVal (.tail K) (win bs a n) with
        | some _ => Amcc.Gen.Varlen.Rep f.c K σ.toMem o (win bs a n) ∧
            PWrites (Amcc.Gen.Smallstr.Foot o f.c) m σ.toMem ∧ outV out = some (.bool true)
        | none => σ.toMem = m ∧ outV out = some (.bool false)) := by
  obtain ⟨bs0, k0, hA, hc, hl0, -, -⟩ := hR
  have hwl := win_length hin
  have hL32 : (UInt32.ofNat (tailLim K)).toNat = tailLim K :=
    UInt32.toNat_ofNat_of_lt' (show tailLim K < 4294967296 by unfold tailLim; omega)
  have hn32 : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  simp only [readVal]
  unfold tailBody
  refine ex_cons (x_set_var rfl (me_bin (o := .le) (by decide) (by decide) (me_spanLen (ev_var rfl)) rfl rfl)) ?_
  by_cases hle : n ≤ K
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat (tailLim K)) = true := by
      simp only [UInt32.le_iff_toNat_le, hL32, hn32, decide_eq_true_eq]; exact (tailLim_iff hn).mpr hle
    refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [if_true]
    refine ex_blk ?_
    refine ex_cons (x_call_some (x := "_u") rfl (by simp [List.mapM, ev_var]; rfl)
      (findUnsafe_mspec' hU hB hin hn)) ?_
    refine ex_cons (x_set_var rfl (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl)
      (me_spanLen (ev_var rfl)) rfl)) ?_
    have hfl := findP_le (fun c => !isSafe c) (win bs a n)
    have hiff : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = true ↔
        findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length := by
      rw [hwl, beq_iff_eq]
      constructor
      · intro e
        have := congrArg UInt32.toNat e
        rwa [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) (win bs a n) < 4294967296 by omega), hn32] at this
      · intro e; rw [e]
    by_cases hs : findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length
    · refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hiff.mpr hs])) ?_
      simp only [if_true]
      refine ex_blk ?_
      refine ex_cons (x_set_var rfl (me_spanLen (ev_var rfl))) ?_
      have hbt := hiff.mpr hs
      generalize hsbd : win bs a n = sb at hs hwl hbt
      have hsb : sb.length = n := hwl
      let uv : Value := .u32 (UInt32.ofNat (findP (fun c => !isSafe c) sb))
      let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv,
        σ = mi.toStore (tFrame o (.span P a n) (.bool true) uv (.u32 (UInt32.ofNat n)) iv) ∧
        rdP mi o f.c = some (.arr ((Amcc.Gen.Smallstr.cpy bs0 sb 0 i).map .u8)) ∧
        PWrites (· = fldPath o f.c) m mi
      refine ex_forN_inv (evalIndex_var rfl) I (fun i σ hi hIi => ?_)
        ⟨m, .u32 0, by rw [hle', hbt]; rfl, by rw [Amcc.Gen.Smallstr.cpy_zero]; exact hA, PWrites.refl _ m⟩
        (fun σ' hIn => ?_)
      · obtain ⟨mi, iv, rfl, hAi, hWi⟩ := hIi
        rw [hn32] at hi
        have hi32 : (UInt32.ofNat i).toNat = i :=
          UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
        have hlen : (UInt32.ofNat i).toNat < ((Amcc.Gen.Smallstr.cpy bs0 sb 0 i).map Value.u8).length := by
          rw [List.length_map, Amcc.Gen.Smallstr.cpy_length (by omega) (by omega), hl0, hi32]; omega
        have he : evalExpr (mi.toStore ((tFrame o (.span P a n) (.bool true) uv (.u32 (UInt32.ofNat n)) iv).set
            "_i" (.u32 (UInt32.ofNat i)))) (.spanAt (.rd (.var "s")) (.rd (.var "_i")))
            = .ok (.u8 (sb.getD i 0)) := by
          rw [evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl), ← hsbd]
          subst hsbd
          exact Amcc.Gen.Varlen.src_spanAt hB hin hA hc hWi hAi (by omega) hi hn _
        refine ex_cons (Amcc.Gen.Smallstr.x_set_fidx (x := "row") (i := "_i") rfl hAi rfl hlen he) ?_
        refine ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), rfl, ?_, hWi.wrP rfl _⟩
        have hs' := Amcc.Gen.Smallstr.cpy_succ (bs := bs0) (sb := sb) (j := 0) (i := i) (by omega) (by omega)
        simp only [Nat.zero_add] at hs'
        rw [rdP_wrP_self (by rw [hAi]; rfl), hi32, ← List.map_set, hs']
      · obtain ⟨mN, iv, rfl, hAN, hWN⟩ := hIn
        rw [hn32] at hAN
        have hcN : rdP mN o (Amcc.Gen.Smallstr.cntF f.c) = some (.u32 k0) := by
          rw [← hc]
          exact hWN.2 _ (fun w hw => hw ▸ fldPath_ne_disjoint (Amcc.Gen.Smallstr.cnt_ne f.c).symm)
            (by unfold rdP at hc; rw [hc]; rfl)
        refine ex_cons (x_set_pq (x := "row") (f := Amcc.Gen.Smallstr.cntF f.c) rfl hcN
          (w := .u32 (UInt32.ofNat n)) (ev_var rfl)) ?_
        refine ex_ret (by simp only [execAt, ev_var, bind, Except.bind]; rfl) ?_
        rw [if_pos ⟨by omega, hs⟩]
        refine ⟨⟨Amcc.Gen.Smallstr.cpy bs0 sb 0 n, UInt32.ofNat n, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simp [outV]⟩
        · show rdP (wrP mN o _ _) o f.c = _
          rw [rdP_wrP_fld _ _ (Amcc.Gen.Smallstr.cnt_ne f.c).symm]; exact hAN
        · exact rdP_wrP_self (by rw [hcN]; rfl) _
        · rw [Amcc.Gen.Smallstr.cpy_length (by omega) (by omega), hl0]
        · rw [hn32]; exact hle
        · have ht := Amcc.Gen.Smallstr.cpy_take (bs := bs0) (sb := sb) (j := 0) (i := n) (by omega) (by omega)
          simp only [Nat.zero_add, List.take_zero, List.nil_append] at ht
          rw [hn32, ht, List.take_of_length_le (by omega)]
        · exact (PWrites.mono (W' := Amcc.Gen.Smallstr.Foot o f.c) (fun w hw => Or.inl hw) hWN).wrP
            (q := o) (f := Amcc.Gen.Smallstr.cntF f.c) (Or.inr rfl) _
    · have hb : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = false := by
        cases e : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n)
        · rfl
        · exact absurd (hiff.mp e) hs
      refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hb])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      rw [if_neg (fun h => hs h.2)]
      exact ⟨rfl, by simp [outV, hb]⟩
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat (tailLim K)) = false := by
      simp only [UInt32.le_iff_toNat_le, hL32, hn32, decide_eq_false_iff_not]
      exact fun h => hle ((tailLim_iff hn).mp h)
    refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_cons rfl ?_
    refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
    rw [if_neg (fun h => hle (by omega))]
    exact ⟨rfl, by simp [outV, hle']⟩


/-! ### card `ssim-arrays`: a fixed byte array -/

/-- A source array beside the row's fixed array is that array or apart from it. -/
theorem fsrc_cases {m : Mem} {o P : Path} {c : Ident} {src bs : List UInt8}
    (hP : readMem m P = some (.arr (src.map .u8)))
    (hA : rdP m o c = some (.arr (bs.map .u8))) :
    P = fldPath o c ∨ (fldPath o c).overlaps P = false := by
  unfold rdP at hA
  by_cases e : P = fldPath o c
  · exact Or.inl e
  refine Or.inr ?_
  cases ho : (fldPath o c).overlaps P with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hr, ⟨r, hs⟩ | ⟨r, hs⟩⟩ := Amcc.Gen.Smallstr.prefix_of_overlaps ho
    · have hPe : P = ⟨(fldPath o c).root, (fldPath o c).steps ++ r⟩ := Amcc.Gen.Smallstr.path_ext hr.symm hs
      have h1 := Amcc.Gen.Smallstr.readMem_append m (fldPath o c) r
      rw [← hPe, hP, hA] at h1
      simp only [Option.bind_some] at h1
      rcases Amcc.Gen.Smallstr.getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
      · exact e (hPe.trans (by simp))
      · cases hw
    · have hFe : fldPath o c = ⟨P.root, P.steps ++ r⟩ := Amcc.Gen.Smallstr.path_ext hr hs
      have h1 := Amcc.Gen.Smallstr.readMem_append m P r
      rw [← hFe, hP, hA] at h1
      simp only [Option.bind_some] at h1
      rcases Amcc.Gen.Smallstr.getPath_arrU8 h1.symm with rfl | ⟨j, b, -, hw⟩
      · exact e (by rw [hFe]; simp)
      · cases hw

/-- Round `i` of the fixed array's loop reads byte `i` of the span. -/
theorem fsrc_spanAt {m mi : Mem} {o P : Path} {c : Ident} {bs src sb : List UInt8} {i off len : Nat}
    (hP : readMem m P = some (.arr (src.map .u8))) (hb : off + len ≤ src.length)
    (hA : rdP m o c = some (.arr (bs.map .u8)))
    (hW : PWrites (· = fldPath o c) m mi)
    (hAi : rdP mi o c = some (.arr ((Amcc.Gen.Smallstr.cpy bs sb 0 i).map .u8)))
    (h1 : i ≤ bs.length) (h2 : i ≤ sb.length) (hi : i < len) (hl : len < 2 ^ 32) (loc : Env) :
    spanAtV (mi.toStore loc) (.span P off len) (.u32 (UInt32.ofNat i))
      = .ok (.u8 ((win src off len).getD i 0)) := by
  have hi32 : (UInt32.ofNat i).toNat = i :=
    UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
  obtain ⟨X, hX, hXq⟩ : ∃ X : List UInt8, readMem mi P = some (.arr (X.map .u8)) ∧
      X[off + i]? = src[off + i]? := by
    rcases fsrc_cases hP hA with rfl | hd
    · have hsrc : src = bs := by
        unfold rdP at hA
        rw [hP] at hA
        exact Amcc.Gen.Smallstr.map_u8_inj (by injection hA with h; injection h)
      subst hsrc
      exact ⟨_, hAi, Amcc.Gen.Smallstr.cpy_get_ge (by omega) (by omega) h2⟩
    · exact ⟨src, by rw [hW.2 P (fun w hw => hw ▸ hd) (by rw [hP]; rfl)]; exact hP, rfl⟩
  refine spanAtV_ok (readPath_of_readMem hX) (by rw [hi32]; exact hi) ?_
  rw [hi32, show win src off len = Amcc.Gen.Smallstr.spanBytes src off len from rfl,
    Amcc.Gen.Smallstr.spanBytes_getD hi, List.getElem?_map, hXq, List.getElem?_eq_getElem (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show off + i < src.length by omega)]

/-- The padded value the fixed array's loop writes, byte by byte. -/
theorem pad_getD {sb : List UInt8} {N i : Nat} :
    (sb ++ List.replicate (N - sb.length) 0).getD i 0 = if i < sb.length then sb.getD i 0 else 0 := by
  by_cases h : i < sb.length
  · rw [if_pos h]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [if_neg h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : sb.length ≤ i),
      List.getElem?_replicate]
    split <;> rfl

def xFrame (o : Path) (sv okV uV nV iV : Value) : Env :=
  [("row", .ptr o), ("s", sv), ("_ok", okV), ("_u", uV), ("_n", nV), ("_i", iV)]

/-- **The fixed array reader's body**: within the size and quote-safe, the
array becomes the span's bytes then zeros (the row's own array as the source
included) and it returns `true`; otherwise nothing is written. -/
theorem fixed_ex {f : Fld} {N : Nat}
    (hU : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef)
    {m : Mem} {o P : Path} {bs : List UInt8} {a n : Nat} {w0 : List UInt8}
    (hA : rdP m o f.c = some (.arr (w0.map .u8))) (hl0 : w0.length = N) (hN : N < 2 ^ 32)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296) :
    Ex q (cl q (d + 1)) (fixedBody f N)
      (m.toStore (xFrame o (.span P a n) (.bool false) (.u32 0) (.u32 0) (.u32 0)))
      (fun σ out => match readVal (.fixed N) (win bs a n) with
        | some (.str w) => rdP σ.toMem o f.c = some (.arr (w.map .u8)) ∧ w.length = N ∧
            PWrites (· = fldPath o f.c) m σ.toMem ∧ outV out = some (.bool true)
        | _ => σ.toMem = m ∧ outV out = some (.bool false)) := by
  have hwl := win_length hin
  have hL32 : (UInt32.ofNat (tailLim N)).toNat = tailLim N :=
    UInt32.toNat_ofNat_of_lt' (show tailLim N < 4294967296 by unfold tailLim; omega)
  have hn32 : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  simp only [readVal]
  unfold fixedBody
  refine ex_cons (x_set_var rfl (me_bin (o := .le) (by decide) (by decide) (me_spanLen (ev_var rfl)) rfl rfl)) ?_
  by_cases hle : n ≤ N
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat (tailLim N)) = true := by
      simp only [UInt32.le_iff_toNat_le, hL32, hn32, decide_eq_true_eq]; exact (tailLim_iff hn).mpr hle
    refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [if_true]
    refine ex_blk ?_
    refine ex_cons (x_call_some (x := "_u") rfl (by simp [List.mapM]; rfl)
      (findUnsafe_mspec' hU hB hin hn)) ?_
    refine ex_cons (x_set_var rfl (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl)
      (me_spanLen (ev_var rfl)) rfl)) ?_
    have hfl := findP_le (fun c => !isSafe c) (win bs a n)
    have hiff : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = true ↔
        findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length := by
      rw [hwl, beq_iff_eq]
      constructor
      · intro e
        have := congrArg UInt32.toNat e
        rwa [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) (win bs a n) < 4294967296 by omega), hn32] at this
      · intro e; rw [e]
    by_cases hs : findP (fun c => !isSafe c) (win bs a n) = (win bs a n).length
    · refine ex_cond (β := true) ((ev_var rfl).trans (by rw [hiff.mpr hs])) ?_
      simp only [if_true]
      refine ex_blk ?_
      refine ex_cons (x_set_var rfl (me_spanLen (ev_var rfl))) ?_
      have hbt := hiff.mpr hs
      generalize hsbd : win bs a n = sb at hs hwl hbt
      have hsb : sb.length = n := hwl
      obtain ⟨pd, hpdd⟩ : ∃ pd, pd = sb ++ List.replicate (N - sb.length) 0 := ⟨_, rfl⟩
      have hpd : pd.length = N := by rw [hpdd]; simp; omega
      let uv : Value := .u32 (UInt32.ofNat (findP (fun c => !isSafe c) sb))
      let I : Nat → CSubset.Store → Prop := fun i σ => ∃ mi iv,
        σ = mi.toStore (xFrame o (.span P a n) (.bool true) uv (.u32 (UInt32.ofNat n)) iv) ∧
        rdP mi o f.c = some (.arr ((Amcc.Gen.Smallstr.cpy w0 pd 0 i).map .u8)) ∧
        PWrites (· = fldPath o f.c) m mi
      refine ex_forN_inv (bd := .lit N) rfl I (fun i σ hi hIi => ?_)
        ⟨m, .u32 0, by rw [hle', hbt]; rfl, by rw [Amcc.Gen.Smallstr.cpy_zero]; exact hA, PWrites.refl _ m⟩
        (fun σ' hIn => ?_)
      · obtain ⟨mi, iv, rfl, hAi, hWi⟩ := hIi
        have hi32 : (UInt32.ofNat i).toNat = i :=
          UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
        have hlen : (UInt32.ofNat i).toNat < ((Amcc.Gen.Smallstr.cpy w0 pd 0 i).map Value.u8).length := by
          rw [List.length_map, Amcc.Gen.Smallstr.cpy_length (by omega) (by omega), hl0, hi32]; omega
        have hlt : evalExpr (mi.toStore ((xFrame o (.span P a n) (.bool true) uv (.u32 (UInt32.ofNat n)) iv).set
            "_i" (.u32 (UInt32.ofNat i)))) (.bin .lt (.rd (.var "_i")) (.rd (.var "_n")))
            = .ok (.bool (decide (i < n))) := by
          refine (ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl).trans ?_
          simp [UInt32.lt_iff_toNat_lt, hi32, hn32]
        have hval : ∀ e : Expr, evalExpr (mi.toStore ((xFrame o (.span P a n) (.bool true) uv
              (.u32 (UInt32.ofNat n)) iv).set "_i" (.u32 (UInt32.ofNat i)))) e = .ok (.u8 (pd.getD i 0)) →
            Ex q (cl q (d + 1)) [.assign (.idx (.fld (.deref "row") f.c) (.var "_i")) e]
              (mi.toStore ((xFrame o (.span P a n) (.bool true) uv (.u32 (UInt32.ofNat n)) iv).set
                "_i" (.u32 (UInt32.ofNat i)))) (fun σ₁ o => o = .normal ∧ I (i + 1) σ₁) := by
          intro e he
          refine ex_cons (Amcc.Gen.Smallstr.x_set_fidx (x := "row") (i := "_i") rfl hAi rfl hlen he) ?_
          refine ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), rfl, ?_, hWi.wrP rfl _⟩
          have hs' := Amcc.Gen.Smallstr.cpy_succ (bs := w0) (sb := pd) (j := 0) (i := i) (by omega) (by omega)
          simp only [Nat.zero_add] at hs'
          rw [rdP_wrP_self (by rw [hAi]; rfl), hi32, ← List.map_set, hs']
        refine ex_cond hlt ?_
        by_cases hin' : i < n
        · simp only [hin', decide_true, if_true]
          refine hval (.spanAt (.rd (.var "s")) (.rd (.var "_i"))) ?_
          rw [hpdd, pad_getD, if_pos (by omega), evalExpr_spanAt_ok (ev_var rfl) (ev_var rfl)]
          subst hsbd
          exact fsrc_spanAt hB hin hA hWi hAi (by omega) (by omega) hin' hn _
        · simp only [hin', decide_false, Bool.false_eq_true, if_false]
          refine hval _ ?_
          rw [hpdd, pad_getD, if_neg (by omega)]; rfl
      · obtain ⟨mN, iv, rfl, hAN, hWN⟩ := hIn
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
        rw [if_pos ⟨by omega, hs⟩]
        have hcp : Amcc.Gen.Smallstr.cpy w0 pd 0 N = pd := by
          unfold Amcc.Gen.Smallstr.cpy
          rw [List.take_zero, List.nil_append, Nat.zero_add, List.take_of_length_le (by omega),
            List.drop_eq_nil_of_le (by omega), List.append_nil]
        rw [hcp] at hAN
        subst hpdd
        exact ⟨hAN, hpd, hWN, by simp [outV]⟩
    · have hb : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n) = false := by
        cases e : (UInt32.ofNat (findP (fun c => !isSafe c) (win bs a n)) == UInt32.ofNat n)
        · rfl
        · exact absurd (hiff.mp e) hs
      refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hb])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      rw [if_neg (fun h => hs h.2)]
      exact ⟨rfl, by simp [outV, hb]⟩
  · have hle' : decide (UInt32.ofNat n ≤ UInt32.ofNat (tailLim N)) = false := by
      simp only [UInt32.le_iff_toNat_le, hL32, hn32, decide_eq_false_iff_not]
      exact fun h => hle ((tailLim_iff hn).mp h)
    refine ex_cond (β := false) ((ev_var rfl).trans (by rw [hle'])) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_cons rfl ?_
    refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
    rw [if_neg (fun h => hle (by omega))]
    exact ⟨rfl, by simp [outV, hle']⟩

/-! ## Names and paths -/

/-- **The name test**: `isBytes e w` is true exactly when the window is `w`. -/
theorem me_isBytes {m : Mem} {loc : Env} {e : Expr} {P : Path} {bs : List UInt8} {a n : Nat}
    (he : ME m loc e (.span P a n)) (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) (w : List UInt8) (hw : w.length < 4294967296) :
    ME m loc (isBytes e w) (.bool (decide (win bs a n = w))) := by
  have hwl := win_length hin
  have hgen : ∀ (u : List UInt8) (k : Nat), k + u.length = n →
      ME m loc (bytesAre e u k) (.bool (decide ((win bs a n).drop k = u))) := by
    intro u
    induction u with
    | nil =>
      intro k hk
      simp only [List.length_nil, Nat.add_zero] at hk
      subst hk
      have : (win bs a k).drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [this]; rfl
    | cons b u ih =>
      intro k hk
      simp only [List.length_cons] at hk
      have hk' : k < (win bs a n).length := by omega
      have hk32 : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (show k < 4294967296 by omega)
      have hget : (win bs a n)[k] = byteAt bs (a + k) := by
        have := win_getElem? hin (i := k) (by omega)
        rw [List.getElem?_eq_getElem hk'] at this
        exact Option.some.inj this
      have hat := me_spanAt (m := m) (loc := loc) (ei := .lit (.u32 (UInt32.ofNat k))) (i := UInt32.ofNat k)
        he rfl hB hin (by omega)
      rw [hk32] at hat
      simp only [bytesAre]
      refine (me_land (me_bin (o := .eq) (by decide) (by decide) hat rfl rfl) (ih (k + 1) (by omega))).trans ?_
      rw [List.drop_eq_getElem_cons hk', hget]
      by_cases h : byteAt bs (a + k) = b <;> simp [h]
  unfold isBytes
  by_cases hnw : n = w.length
  · subst hnw
    refine (me_land (me_bin (o := .eq) (by decide) (by decide) (me_spanLen he) rfl rfl)
      (hgen w 0 (by omega))).trans ?_
    simp
  · have hne : (UInt32.ofNat n == UInt32.ofNat w.length) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' hn, UInt32.toNat_ofNat_of_lt' hw] at this
      exact hnw this
    have h1 : ME m loc (.bin .eq (.spanLen e) (.lit (.u32 (UInt32.ofNat w.length)))) (.bool false) :=
      me_bin (o := .eq) (by decide) (by decide) (me_spanLen he) rfl (by simp only [evalBin, hne])
    refine (ev_land_false h1).trans ?_
    have : win bs a n ≠ w := fun h => hnw (by rw [← hwl, h])
    simp [this]

theorem fldPath_apart {q P : Path} (h : q.overlaps P = false) (x : Ident) :
    (fldPath q x).overlaps P = false := by
  simp only [Path.overlaps, fldPath] at h ⊢
  by_cases hroot : q.root = P.root
  · simp only [hroot, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · cases e : (q.steps ++ [PathStep.fld x]).isPrefixOf P.steps
      · rfl
      · rw [CSubset.isPrefixOf_of_append _ _ _ e] at h; simp at h
    · cases e : P.steps.isPrefixOf (q.steps ++ [PathStep.fld x])
      · rfl
      · rw [List.isPrefixOf_iff_prefix, List.prefix_concat_iff] at e
        rcases e with e | e
        · have : q.steps.isPrefixOf P.steps = true := by
            rw [List.isPrefixOf_iff_prefix, e]; exact List.prefix_append _ _
          rw [this] at h; simp at h
        · rw [← List.isPrefixOf_iff_prefix] at e; rw [e] at h; simp at h
  · simp only [beq_eq_false_iff_ne.mpr hroot, Bool.false_and]

/-- **A field reader, as a call**: it returns whether the value is one of
the field's kind (`readVal`); then the field holds it, else nothing is
written. -/
theorem readField_spec (hL : Lib q) {owner : Ident} {f : Fld}
    (hlk : lookupFun q (fieldReadName owner f) = .ok (fieldReadDef owner f))
    (hstr : ∀ N, f.kind = .str N → N < 256 ∧ lookupFun q (Templates.Smallstr.names owner f.c).setStrptr
      = .ok (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names owner f.c) owner f.c N))
    {m : Mem} {o : Path} {v0 : Val} (hF : FldRep m o f v0)
    {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 4294967296) :
    ∃ m', callAt q (d + 1) m (fieldReadName owner f) [.ptr o, .span P a n]
        = .ok (m', some (.bool (readVal f.kind (win bs a n)).isSome)) ∧
      PWrites (FFoot o f) m m' ∧
      match readVal f.kind (win bs a n) with
      | some v => FldRep m' o f v
      | none => m' = m := by
  cases hk : f.kind with
  | u8 =>
    have hdef : fieldReadDef owner f = numDef owner f "span_parse_u64_ok" "span_parse_u64" (some 255) .u8 := by
      unfold fieldReadDef; rw [hk]; rfl
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    obtain ⟨m', hc, hm⟩ := num_call (q := q) (d := d) (t := .u8) (by decide) (by intro l hl; cases hl <;> decide)
      (hdef ▸ hlk) (Amcc.Gen.SpanLibMem.parseU64Ok_mspec hL.u64ok hB hin hn)
      (Amcc.Gen.SpanLibMem.parseU64_mspec hL.u64 hB hin hn) hx
    have hrv : readVal .u8 (win bs a n) = ((parseU64 (win bs a n)).filter
        (fun v => ((some 255) : Option Nat).all (v.toNat ≤ ·))).map (fun v => .num v.toNat) := by
      simp only [readVal, readNum]
      cases parseU64 (win bs a n) with
      | none => rfl
      | some v =>
        simp only [Option.filter, Option.all]
        by_cases hv : v.toNat ≤ 255
        · simp [hv]
        · simp [hv]
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc, hrv, Option.isSome_map]
    · cases e : (parseU64 (win bs a n)).filter (fun v => ((some 255) : Option Nat).all (v.toNat ≤ ·)) <;>
        rw [e] at hm <;> rw [hm]
      · exact PWrites.refl _ _
      · exact (PWrites.refl _ _).wrP (Or.inl rfl) _
    · rw [hrv]
      cases e : (parseU64 (win bs a n)).filter (fun v => ((some 255) : Option Nat).all (v.toNat ≤ ·)) with
      | none => rw [e] at hm; exact hm
      | some v =>
        rw [e] at hm
        have hv := (Option.mem_filter_iff.mp (show v ∈ _ from e)).2
        simp only [Option.all, decide_eq_true_eq] at hv
        simp only [Option.map_some, FldRep, hk]
        refine ⟨by simp only [ValidV]; omega, _, rfl, ?_⟩
        rw [hm, rdP_wrP_self (by rw [hx]; rfl)]
        rfl
  | u32 =>
    have hdef : fieldReadDef owner f = numDef owner f "span_parse_u64_ok" "span_parse_u64" (some 4294967295) .u32 := by
      unfold fieldReadDef; rw [hk]; rfl
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    obtain ⟨m', hc, hm⟩ := num_call (q := q) (d := d) (t := .u32) (by decide) (by intro l hl; cases hl <;> decide)
      (hdef ▸ hlk) (Amcc.Gen.SpanLibMem.parseU64Ok_mspec hL.u64ok hB hin hn)
      (Amcc.Gen.SpanLibMem.parseU64_mspec hL.u64 hB hin hn) hx
    have hrv : readVal .u32 (win bs a n) = ((parseU64 (win bs a n)).filter
        (fun v => ((some 4294967295) : Option Nat).all (v.toNat ≤ ·))).map (fun v => .num v.toNat) := by
      simp only [readVal, readNum]
      cases parseU64 (win bs a n) with
      | none => rfl
      | some v =>
        simp only [Option.filter, Option.all]
        by_cases hv : v.toNat ≤ 4294967295
        · simp [hv]
        · simp [hv]
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc, hrv, Option.isSome_map]
    · cases e : (parseU64 (win bs a n)).filter (fun v => ((some 4294967295) : Option Nat).all (v.toNat ≤ ·)) <;>
        rw [e] at hm <;> rw [hm]
      · exact PWrites.refl _ _
      · exact (PWrites.refl _ _).wrP (Or.inl rfl) _
    · rw [hrv]
      cases e : (parseU64 (win bs a n)).filter (fun v => ((some 4294967295) : Option Nat).all (v.toNat ≤ ·)) with
      | none => rw [e] at hm; exact hm
      | some v =>
        rw [e] at hm
        have hv := (Option.mem_filter_iff.mp (show v ∈ _ from e)).2
        simp only [Option.all, decide_eq_true_eq] at hv
        simp only [Option.map_some, FldRep, hk]
        refine ⟨by simp only [ValidV]; omega, _, rfl, ?_⟩
        rw [hm, rdP_wrP_self (by rw [hx]; rfl)]
        rfl
  | u64 =>
    have hdef : fieldReadDef owner f = numDef owner f "span_parse_u64_ok" "span_parse_u64" none .u64 := by
      unfold fieldReadDef; rw [hk]; rfl
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    obtain ⟨m', hc, hm⟩ := num_call (q := q) (d := d) (t := .u64) (by decide) (by intro l hl; cases hl <;> decide)
      (hdef ▸ hlk) (Amcc.Gen.SpanLibMem.parseU64Ok_mspec hL.u64ok hB hin hn)
      (Amcc.Gen.SpanLibMem.parseU64_mspec hL.u64 hB hin hn) hx
    have hrv : readVal .u64 (win bs a n) = ((parseU64 (win bs a n)).filter
        (fun v => (none : Option Nat).all (v.toNat ≤ ·))).map (fun v => .num v.toNat) := by
      simp only [readVal, readNum]
      cases parseU64 (win bs a n) with
      | none => rfl
      | some v =>
        have := UInt64.toNat_lt v
        simp only [Option.filter, Option.all]
        rw [if_pos (by omega)]; rfl
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc, hrv, Option.isSome_map]
    · cases e : (parseU64 (win bs a n)).filter (fun v => (none : Option Nat).all (v.toNat ≤ ·)) <;>
        rw [e] at hm <;> rw [hm]
      · exact PWrites.refl _ _
      · exact (PWrites.refl _ _).wrP (Or.inl rfl) _
    · rw [hrv]
      cases e : (parseU64 (win bs a n)).filter (fun v => (none : Option Nat).all (v.toNat ≤ ·)) with
      | none => rw [e] at hm; exact hm
      | some v =>
        rw [e] at hm
        have hv := (Option.mem_filter_iff.mp (show v ∈ _ from e)).2
        simp only [Option.all, decide_eq_true_eq] at hv
        simp only [Option.map_some, FldRep, hk]
        refine ⟨by simp only [ValidV]; exact UInt64.toNat_lt v, _, rfl, ?_⟩
        rw [hm, rdP_wrP_self (by rw [hx]; rfl)]
        simp only [scalarOf, UInt64.ofNat_toNat]; rfl
  | i64 =>
    have hdef : fieldReadDef owner f = numDef owner f "span_parse_i64_ok" "span_parse_i64" none .u64 := by
      unfold fieldReadDef; rw [hk]; rfl
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    obtain ⟨m', hc, hm⟩ := num_call (q := q) (d := d) (t := .u64) (by decide) (by intro l hl; cases hl)
      (hdef ▸ hlk) (Amcc.Gen.SpanLibMem.parseI64Ok_mspec hL.i64ok hB hin hn)
      (Amcc.Gen.SpanLibMem.parseI64_mspec hL.i64 hB hin hn) hx
    have hfl : ∀ r : Option UInt64, r.filter (fun v => (none : Option Nat).all (v.toNat ≤ ·)) = r := by
      intro r; cases r <;> rfl
    rw [hfl] at hc hm
    have hrv : readVal .i64 (win bs a n) = (parseI64 (win bs a n)).map (fun v => .int (toInt64 v)) := rfl
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc, hrv, Option.isSome_map]
    · cases e : parseI64 (win bs a n) <;> rw [e] at hm <;> rw [hm]
      · exact PWrites.refl _ _
      · exact (PWrites.refl _ _).wrP (Or.inl rfl) _
    · rw [hrv]
      cases e : parseI64 (win bs a n) with
      | none => rw [e] at hm; exact hm
      | some v =>
        rw [e] at hm
        simp only [Option.map_some, FldRep, hk]
        have hlt := UInt64.toNat_lt v
        refine ⟨by simp only [ValidV, toInt64]; split <;> omega, _, rfl, ?_⟩
        rw [hm, rdP_wrP_self (by rw [hx]; rfl)]
        simp only [castv, wordOfInt_toInt64]
  | bool =>
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    have hfr : buildFrame m (fieldReadDef owner f) [.ptr o, .span P a n]
        = .ok (bFrame o (.span P a n) (.bool false) (.u8 0)) := by
      unfold fieldReadDef; rw [hk]; rfl
    have hb : (fieldReadDef owner f).body = Stmt.block (boolBody f) := by
      unfold fieldReadDef; rw [hk]
    obtain ⟨m', rv, hc, m'', hm, hpost⟩ := callAt_ex (d := d + 1) (R := fun m' rv => ∃ m'', m' = m'' ∧
        match readVal .bool (win bs a n) with
        | some (.bool b) => m'' = wrP m o f.c (.bool b) ∧ rv = some (.bool true)
        | _ => m'' = m ∧ rv = some (.bool false)) hlk hfr hb
      (by
        obtain ⟨σ, out, h1, m', h2, h3⟩ := bool_ex (q := q) (d := d + 1) (f := f) hB hin hn hx
        exact ⟨σ, out, h1, m', h2, h3⟩)
    rw [← hm] at hpost
    have hvals : ∀ v, readVal .bool (win bs a n) = some v → ∃ b, v = .bool b := by
      intro v h
      simp only [readVal] at h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc]
      cases e : readVal .bool (win bs a n) with
      | none => rw [e] at hpost; rw [hpost.2]; rfl
      | some v =>
        obtain ⟨b, rfl⟩ := hvals _ e
        rw [e] at hpost; rw [hpost.2]; rfl
    · cases e : readVal .bool (win bs a n) with
      | none => rw [e] at hpost; rw [hpost.1]; exact PWrites.refl _ _
      | some v =>
        obtain ⟨b, rfl⟩ := hvals _ e
        rw [e] at hpost; rw [hpost.1]; exact (PWrites.refl _ _).wrP (Or.inl rfl) _
    · cases e : readVal .bool (win bs a n) with
      | none => rw [e] at hpost; exact hpost.1
      | some v =>
        obtain ⟨b, rfl⟩ := hvals _ e
        rw [e] at hpost
        simp only [FldRep, hk]
        refine ⟨trivial, _, rfl, ?_⟩
        rw [hpost.1, rdP_wrP_self (by rw [hx]; rfl)]
  | str N =>
    obtain ⟨hN, hset⟩ := hstr N hk
    simp only [FldRep, hk] at hF
    obtain ⟨w0, -, hR⟩ := hF
    have hfr : buildFrame m (fieldReadDef owner f) [.ptr o, .span P a n]
        = .ok (sFrame o (.span P a n) (.bool false) (.u32 0)) := by
      unfold fieldReadDef; rw [hk]; rfl
    have hb : (fieldReadDef owner f).body = Stmt.block (strBody owner f N) := by
      unfold fieldReadDef; rw [hk]
    obtain ⟨m', rv, hc, hpost⟩ := callAt_ex (d := d + 1) (R := fun m' rv =>
        match readVal (.str N) (win bs a n) with
        | some _ => Amcc.Gen.Smallstr.Rep f.c N m' o (win bs a n) ∧
            PWrites (Amcc.Gen.Smallstr.Foot o f.c) m m' ∧ rv = some (.bool true)
        | none => m' = m ∧ rv = some (.bool false)) hlk hfr hb
      (str_ex (q := q) (d := d) hN hset hL.unsafeF hR hB hin hn)
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc]
      cases e : readVal (.str N) (win bs a n) <;> rw [e] at hpost
      · rw [hpost.2]; rfl
      · rw [hpost.2.2]; rfl
    · cases e : readVal (.str N) (win bs a n) <;> rw [e] at hpost
      · rw [hpost.1]; exact PWrites.refl _ _
      · exact hpost.2.1
    · cases e : readVal (.str N) (win bs a n) with
      | none => rw [e] at hpost; exact hpost.1
      | some v =>
        rw [e] at hpost
        have hv : v = .str (win bs a n) := by
          simp only [readVal] at e; split at e
          · cases e; rfl
          · cases e
        subst hv
        simp only [FldRep, hk]
        exact ⟨_, rfl, hpost.1⟩
  | tail K =>
    -- card `ssim-arrays`
    simp only [FldRep, hk] at hF
    obtain ⟨w0, -, hR⟩ := hF
    have hfr : buildFrame m (fieldReadDef owner f) [.ptr o, .span P a n]
        = .ok (tFrame o (.span P a n) (.bool false) (.u32 0) (.u32 0) (.u32 0)) := by
      unfold fieldReadDef; rw [hk]; rfl
    have hb : (fieldReadDef owner f).body = Stmt.block (tailBody f K) := by
      unfold fieldReadDef; rw [hk]
    obtain ⟨m', rv, hc, hpost⟩ := callAt_ex (d := d + 1) (R := fun m' rv =>
        match readVal (.tail K) (win bs a n) with
        | some _ => Amcc.Gen.Varlen.Rep f.c K m' o (win bs a n) ∧
            PWrites (Amcc.Gen.Smallstr.Foot o f.c) m m' ∧ rv = some (.bool true)
        | none => m' = m ∧ rv = some (.bool false)) hlk hfr hb
      (tail_ex (q := q) (d := d) hL.unsafeF hR hB hin hn)
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc]
      cases e : readVal (.tail K) (win bs a n) <;> rw [e] at hpost
      · rw [hpost.2]; rfl
      · rw [hpost.2.2]; rfl
    · cases e : readVal (.tail K) (win bs a n) <;> rw [e] at hpost
      · rw [hpost.1]; exact PWrites.refl _ _
      · exact hpost.2.1
    · cases e : readVal (.tail K) (win bs a n) with
      | none => rw [e] at hpost; exact hpost.1
      | some v =>
        rw [e] at hpost
        have hv : v = .str (win bs a n) := by
          simp only [readVal] at e; split at e
          · cases e; rfl
          · cases e
        subst hv
        simp only [FldRep, hk]
        exact ⟨_, rfl, hpost.1⟩
  | fixed N =>
    -- card `ssim-arrays`
    simp only [FldRep, hk] at hF
    obtain ⟨w0, -, hl0, hN, hA⟩ := hF
    have hfr : buildFrame m (fieldReadDef owner f) [.ptr o, .span P a n]
        = .ok (xFrame o (.span P a n) (.bool false) (.u32 0) (.u32 0) (.u32 0)) := by
      unfold fieldReadDef; rw [hk]; rfl
    have hb : (fieldReadDef owner f).body = Stmt.block (fixedBody f N) := by
      unfold fieldReadDef; rw [hk]
    obtain ⟨m', rv, hc, hpost⟩ := callAt_ex (d := d + 1) (R := fun m' rv =>
        match readVal (.fixed N) (win bs a n) with
        | some (.str w) => rdP m' o f.c = some (.arr (w.map .u8)) ∧ w.length = N ∧
            PWrites (· = fldPath o f.c) m m' ∧ rv = some (.bool true)
        | _ => m' = m ∧ rv = some (.bool false)) hlk hfr hb
      (fixed_ex (q := q) (d := d) hL.unsafeF hA hl0 hN hB hin hn)
    have hvals : ∀ v, readVal (.fixed N) (win bs a n) = some v → ∃ w, v = .str w := by
      intro v e; simp only [readVal] at e; split at e
      · cases e; exact ⟨_, rfl⟩
      · cases e
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [hc]
      cases e : readVal (.fixed N) (win bs a n) with
      | none => rw [e] at hpost; rw [hpost.2]; rfl
      | some v =>
        obtain ⟨w, rfl⟩ := hvals _ e
        rw [e] at hpost; rw [hpost.2.2.2]; rfl
    · cases e : readVal (.fixed N) (win bs a n) with
      | none => rw [e] at hpost; rw [hpost.1]; exact PWrites.refl _ _
      | some v =>
        obtain ⟨w, rfl⟩ := hvals _ e
        rw [e] at hpost; exact hpost.2.2.1.mono (fun x hx => Or.inl hx)
    · cases e : readVal (.fixed N) (win bs a n) with
      | none => rw [e] at hpost; exact hpost.1
      | some v =>
        obtain ⟨w, rfl⟩ := hvals _ e
        rw [e] at hpost
        simp only [FldRep, hk]
        exact ⟨_, rfl, hpost.2.1, hN, hpost.1⟩

/-! ## The row -/

/-- **The row at `o` holds the abstract row `r`** of format `fs`. -/
def RowRep (fs : List Fld) (m : Mem) (o : Path) (r : Row) : Prop :=
  r.length = fs.length ∧ ∀ (i : Nat) (f : Fld) (v : Val), fs[i]? = some f → r[i]? = some v → FldRep m o f v

/-- The C names a format's fields use: the fields and the strings' counts,
all distinct (`Dmmeta.check` keeps the generated count names apart). -/
def Distinct (fs : List Fld) : Prop :=
  (fs.map Fld.c ++ fs.map (fun f => Amcc.Gen.Smallstr.cntF f.c)).Nodup

/-- What the line reader may write: the readable fields. -/
def RowFoot (fs : List Fld) (o : Path) (p : Path) : Prop := ∃ f ∈ fs, FFoot o f p

theorem FldRep_frame {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {o : Path} {f : Fld}
    (hW : ∀ w, W w → w.overlaps (fldPath o f.c) = false ∧
      w.overlaps (fldPath o (Amcc.Gen.Smallstr.cntF f.c)) = false) {v : Val}
    (hF : FldRep m o f v) : FldRep m' o f v := by
  have hrd : ∀ x, rdP m o f.c = some x → rdP m' o f.c = some x := fun x hx => by
    unfold rdP at hx ⊢
    rw [h.2 _ (fun w hw => (hW w hw).1) (by rw [hx]; rfl), hx]
  have hrc : ∀ x, rdP m o (Amcc.Gen.Smallstr.cntF f.c) = some x →
      rdP m' o (Amcc.Gen.Smallstr.cntF f.c) = some x := fun x hx => by
    unfold rdP at hx ⊢
    rw [h.2 _ (fun w hw => (hW w hw).2) (by rw [hx]; rfl), hx]
  unfold FldRep at hF ⊢
  cases hk : f.kind <;> rw [hk] at hF
  case str N =>
    obtain ⟨w, hv, bs, k, h1, h2, h3, h4⟩ := hF
    exact ⟨w, hv, bs, k, hrd _ h1, hrc _ h2, h3, h4⟩
  case tail N =>
    obtain ⟨w, hv, bs, k, h1, h2, h3, h4⟩ := hF
    exact ⟨w, hv, bs, k, hrd _ h1, hrc _ h2, h3, h4⟩
  case fixed N =>
    obtain ⟨w, hv, h1, h2, h3⟩ := hF
    exact ⟨w, hv, h1, h2, hrd _ h3⟩
  all_goals
    obtain ⟨hv, x, hx, hr⟩ := hF
    exact ⟨hv, x, hx, hrd _ hr⟩

theorem distinct_apart {fs : List Fld} (hD : Distinct fs) {i j : Nat} (hij : i ≠ j)
    (hi : i < fs.length) (hj : j < fs.length) {o : Path} :
    ∀ w, FFoot o fs[j] w → w.overlaps (fldPath o fs[i].c) = false ∧
      w.overlaps (fldPath o (Amcc.Gen.Smallstr.cntF fs[i].c)) = false := by
  have hnd := List.nodup_append.mp hD
  have hc : (fs.map Fld.c).Nodup := hnd.1
  have hcn : ((fs.map (fun f => Amcc.Gen.Smallstr.cntF f.c))).Nodup := hnd.2.1
  have hx : ∀ a ∈ fs.map Fld.c, ∀ b ∈ fs.map (fun f => Amcc.Gen.Smallstr.cntF f.c), a ≠ b :=
    fun a ha b hb => hnd.2.2 a ha b hb
  have hinj : ∀ a b (ha : a < fs.length) (hb : b < fs.length), a ≠ b → fs[a].c ≠ fs[b].c := by
    intro a b ha hb hab
    have hp := List.pairwise_iff_getElem.mp hc
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have := hp a b (by simpa using ha) (by simpa using hb) h
      simpa using this
    · have := hp b a (by simpa using hb) (by simpa using ha) h
      simpa using (Ne.symm this)
  have hne1 : fs[i].c ≠ fs[j].c := hinj i j hi hj hij
  have hcnt : ∀ x y : Ident, Amcc.Gen.Smallstr.cntF x = Amcc.Gen.Smallstr.cntF y → x = y := by
    intro x y e
    have := congrArg String.toList e
    simp [Amcc.Gen.Smallstr.cntF, String.toList_append] at this
    exact String.ext this
  have hne2 : Amcc.Gen.Smallstr.cntF fs[i].c ≠ Amcc.Gen.Smallstr.cntF fs[j].c :=
    fun e => hne1 (hcnt _ _ e)
  have hne3 : ∀ a b (ha : a < fs.length) (hb : b < fs.length),
      fs[a].c ≠ Amcc.Gen.Smallstr.cntF fs[b].c := fun a b ha hb =>
    hx _ (List.mem_map_of_mem (List.getElem_mem ha)) _
      (List.mem_map_of_mem (f := fun f => Amcc.Gen.Smallstr.cntF f.c) (List.getElem_mem hb))
  intro w hw
  rcases hw with rfl | rfl
  · exact ⟨fldPath_ne_disjoint (Ne.symm hne1), fldPath_ne_disjoint (hne3 j i hj hi)⟩
  · exact ⟨fldPath_ne_disjoint (Ne.symm (hne3 i j hi hj)), fldPath_ne_disjoint (Ne.symm hne2)⟩

theorem RowRep_set {fs : List Fld} (hD : Distinct fs) {m m' : Mem} {o : Path} {r : Row}
    (hR : RowRep fs m o r) {j : Nat} (hj : j < fs.length) (hW : PWrites (FFoot o fs[j]) m m')
    {v : Val} (hF : FldRep m' o fs[j] v) : RowRep fs m' o (r.set j v) := by
  refine ⟨by simp [hR.1], fun i f x hf hx => ?_⟩
  have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hf).1
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hf
  subst hf
  rw [List.getElem?_set] at hx
  by_cases hij : j = i
  · subst hij
    rw [if_pos rfl, if_pos (by rw [hR.1]; exact hj)] at hx
    cases hx; exact hF
  · rw [if_neg hij] at hx
    exact FldRep_frame hW (distinct_apart hD (Ne.symm hij) hi hj)
      (hR.2 i _ x (List.getElem?_eq_getElem hi) hx)

theorem RowRep_frame {fs : List Fld} {m m' : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {W : Path → Prop} (h : PWrites W m m')
    (hW : ∀ i (hi : i < fs.length), ∀ w, W w → w.overlaps (fldPath o fs[i].c) = false ∧
      w.overlaps (fldPath o (Amcc.Gen.Smallstr.cntF fs[i].c)) = false) : RowRep fs m' o r := by
  refine ⟨hR.1, fun i f x hf hx => ?_⟩
  have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hf).1
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hf
  subst hf
  exact FldRep_frame h (hW i hi) (hR.2 i _ x (List.getElem?_eq_getElem hi) hx)

/-! ## The dispatch -/

/-- What one attribute `name:value` sets: the first field of that name and
the value it reads. -/
def attrSet (fs : List Fld) (nm v : List UInt8) : Option (Nat × Val) :=
  match fs.findIdx? (fun f => f.name == nm) with
  | none => none
  | some i => match fs[i]? with
    | none => none
    | some f => (readVal f.kind v).map (fun x => (i, x))

theorem attrOf_eq (fs : List Fld) (tok : List UInt8) :
    attrOf fs tok = if findByte 58 tok = tok.length then none
      else attrSet fs (tok.take (findByte 58 tok)) (unquote (tok.drop (findByte 58 tok + 1))) := by
  unfold attrOf attrSet; rfl

def dFrame (o : Path) (sn sv rV : Value) : Env :=
  [("row", .ptr o), ("name", sn), ("val", sv), ("_r", rV)]

/-- What every generated reader of a format needs from the program. -/
structure Readers (q : Program) (owner : Ident) (fs : List Fld) : Prop where
  lib : Lib q
  field : ∀ f ∈ fs, lookupFun q (fieldReadName owner f) = .ok (fieldReadDef owner f)
  str : ∀ f ∈ fs, ∀ N, f.kind = .str N → N < 256 ∧
    lookupFun q (Templates.Smallstr.names owner f.c).setStrptr
      = .ok (Templates.Smallstr.setStrptrDef (Templates.Smallstr.names owner f.c) owner f.c N)
  names : ∀ f ∈ fs, f.name.length < 4294967296

theorem findIdx_pre {p : Fld → Bool} {pre suf : List Fld} {f : Fld} (hpre : ∀ g ∈ pre, p g = false)
    (hf : p f = true) : (pre ++ f :: suf).findIdx? p = some pre.length := by
  induction pre with
  | nil => simp [List.findIdx?_cons, hf]
  | cons g pre ih =>
    rw [List.cons_append, List.findIdx?_cons, hpre g List.mem_cons_self,
      ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))]
    rfl

theorem findIdx_none {p : Fld → Bool} {fs : List Fld} (h : ∀ g ∈ fs, p g = false) :
    fs.findIdx? p = none := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    rw [List.findIdx?_cons, h g List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem dispatch_ex {owner : Ident} {fs : List Fld} (hQ : Readers q owner fs) (hD : Distinct fs)
    {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {P : Path} {bs : List UInt8} {an nn av nv : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin1 : an + nn ≤ bs.length) (hn1 : nn < 4294967296)
    (hin2 : av + nv ≤ bs.length) (hn2 : nv < 4294967296) :
    ∀ (suf pre : List Fld), fs = pre ++ suf → (∀ f ∈ pre, f.name ≠ win bs an nn) →
    Ex q (cl q (d + 2)) (suf.map (dispatchArm owner) ++ [.ret (some (.lit (.bool false)))])
      (m.toStore (dFrame o (.span P an nn) (.span P av nv) (.bool false)))
      (fun σ out => outV out = some (.bool (attrSet fs (win bs an nn) (win bs av nv)).isSome) ∧
        match attrSet fs (win bs an nn) (win bs av nv) with
        | some (i, x) => RowRep fs σ.toMem o (r.set i x) ∧ PWrites (RowFoot fs o) m σ.toMem
        | none => σ.toMem = m) := by
  intro suf
  induction suf with
  | nil =>
    intro pre hfs hpre
    simp only [List.map_nil, List.nil_append, List.append_nil] at hfs ⊢
    have hn : attrSet fs (win bs an nn) (win bs av nv) = none := by
      unfold attrSet
      rw [findIdx_none (fun g hg => by
        simp only [beq_eq_false_iff_ne]; exact hpre g (hfs ▸ hg))]
    refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
    rw [hn]; exact ⟨rfl, rfl⟩
  | cons f suf ih =>
    intro pre hfs hpre
    have hfmem : f ∈ fs := by rw [hfs]; simp
    have hnm := me_isBytes (m := m) (loc := dFrame o (.span P an nn) (.span P av nv) (.bool false))
      (e := .rd (.var "name")) (ev_var rfl) hB hin1 hn1 f.name (hQ.names f hfmem)
    simp only [List.map_cons, List.cons_append]
    unfold dispatchArm
    by_cases he : win bs an nn = f.name
    · refine ex_cond (β := true) (hnm.trans (by rw [decide_eq_true he])) ?_
      simp only [if_true]
      refine ex_blk ?_
      have hidx : fs.findIdx? (fun g => g.name == win bs an nn) = some pre.length := by
        rw [hfs]
        exact findIdx_pre (fun g hg => by simp only [beq_eq_false_iff_ne]; exact hpre g hg)
          (by simp [he])
      have hlt : pre.length < fs.length := by rw [hfs]; simp
      have hget : fs[pre.length]? = some f := by rw [hfs]; simp
      have hrl : pre.length < r.length := by rw [hR.1]; exact hlt
      have hF := hR.2 pre.length f (r[pre.length]'hrl) hget (List.getElem?_eq_getElem hrl)
      obtain ⟨m', hc, hW, hpost⟩ := readField_spec (q := q) (d := d) hQ.lib (hQ.field f hfmem)
        (hQ.str f hfmem) hF hB hin2 hn2
      refine ex_cons (x_call_some (x := "_r") rfl (by simp [List.mapM]; rfl) hc) ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      have has : attrSet fs (win bs an nn) (win bs av nv)
          = (readVal f.kind (win bs av nv)).map (fun x => (pre.length, x)) := by
        unfold attrSet; rw [hidx]; simp only [hget]
      rw [has]
      refine ⟨by simp [outV, Option.isSome_map], ?_⟩
      cases e : readVal f.kind (win bs av nv) with
      | none => rw [e] at hpost; exact hpost
      | some x =>
        rw [e] at hpost
        simp only [Option.map_some]
        have hf' : fs[pre.length] = f := by
          rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        refine ⟨RowRep_set hD hR hlt (by rw [hf']; exact hW) (by rw [hf']; exact hpost), ?_⟩
        exact hW.mono (fun w hw => ⟨f, hfmem, hw⟩)
    · refine ex_cond (β := false) (hnm.trans (by rw [decide_eq_false he])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      exact ih (pre ++ [f]) (by rw [hfs]; simp) (fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · exact hpre g hg
        · simp only [List.mem_singleton] at hg; subst hg; exact fun e => he e.symm)

/-- **`C_ReadFieldMaybe`, as a call**: the field named `name` reads `val`
(`attrSet`); `false`, and nothing written, for an unknown name or a value
its field rejects. -/
theorem readFieldMaybe_spec {owner : Ident} {fs : List Fld} (hQ : Readers q owner fs)
    (hlk : lookupFun q (names owner).readField = .ok (readFieldDef owner fs)) (hD : Distinct fs)
    {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {P : Path} {bs : List UInt8} {an nn av nv : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin1 : an + nn ≤ bs.length) (hn1 : nn < 4294967296)
    (hin2 : av + nv ≤ bs.length) (hn2 : nv < 4294967296) :
    ∃ m', callAt q (d + 2) m (names owner).readField [.ptr o, .span P an nn, .span P av nv]
        = .ok (m', some (.bool (attrSet fs (win bs an nn) (win bs av nv)).isSome)) ∧
      match attrSet fs (win bs an nn) (win bs av nv) with
      | some (i, x) => RowRep fs m' o (r.set i x) ∧ PWrites (RowFoot fs o) m m'
      | none => m' = m := by
  obtain ⟨m', rv, hc, h1, h2⟩ := callAt_ex (d := d + 2) (args := [.ptr o, .span P an nn, .span P av nv])
    (fr := dFrame o (.span P an nn) (.span P av nv) (.bool false)) (R := fun m' rv =>
      rv = some (.bool (attrSet fs (win bs an nn) (win bs av nv)).isSome) ∧
      match attrSet fs (win bs an nn) (win bs av nv) with
      | some (i, x) => RowRep fs m' o (r.set i x) ∧ PWrites (RowFoot fs o) m m'
      | none => m' = m) hlk rfl rfl
    (dispatch_ex hQ hD hR hB hin1 hn1 hin2 hn2 fs [] rfl (by simp))
  exact ⟨m', by rw [hc, h1], h2⟩

/-! ## The line reader -/

theorem win_drop {bs : List UInt8} {a n i : Nat} (hi : i ≤ n) :
    win bs (a + i) (n - i) = (win bs a n).drop i := by
  simp only [win, List.drop_take, List.drop_drop]

theorem win_take {bs : List UInt8} {a n j : Nat} (hj : j ≤ n) :
    win bs a j = (win bs a n).take j := by
  simp only [win, List.take_take, Nat.min_eq_left hj]

/-- `amcc_span_sub(e, x, e.n - x)`: drop the first `x` bytes. -/
theorem me_drop {m : Mem} {loc : Env} {e : Expr} {x : Ident} {P : Path} {a n i : Nat}
    (he : ME m loc e (.span P a n)) (hx : loc.get? x = some (.u32 (UInt32.ofNat i)))
    (hi : i ≤ n) (hn : n < 4294967296) :
    ME m loc (.spanSub e (.rd (.var x)) (.bin .sub (.spanLen e) (.rd (.var x)))) (.span P (a + i) (n - i)) := by
  have hi32 : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
  have hn32 : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  have hs : (UInt32.ofNat n - UInt32.ofNat i).toNat = n - i := by
    rw [u32_sub_toNat (by omega), hi32, hn32]
  have := me_spanSub (a := UInt32.ofNat i) (b := UInt32.ofNat n - UInt32.ofNat i) he (ev_var hx)
    (me_bin (o := .sub) (by decide) (by decide) (me_spanLen he) (ev_var hx) rfl) (by omega)
  rw [hi32, hs] at this; exact this

theorem me_take {m : Mem} {loc : Env} {e : Expr} {x : Ident} {P : Path} {a n j : Nat}
    (he : ME m loc e (.span P a n)) (hx : loc.get? x = some (.u32 (UInt32.ofNat j)))
    (hj : j ≤ n) (hn : n < 4294967296) :
    ME m loc (.spanSub e (.lit (.u32 (UInt32.ofNat 0))) (.rd (.var x))) (.span P a j) := by
  have hj32 : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (show j < 4294967296 by omega)
  have := me_spanSub (a := UInt32.ofNat 0) (b := UInt32.ofNat j) he (ev_lit_u32 _) (ev_var hx) (by simp; omega)
  simpa [hj32] using this

/-- One round of the token loop, on the model: `go`, `ok`, the rest of the
line, the row. -/
def lstep (fs : List Fld) : Bool × Bool × List UInt8 × Row → Bool × Bool × List UInt8 × Row
  | (false, ok, t, r) => (false, ok, t, r)
  | (true, ok, t, r) =>
    if dropWs t = [] then (false, ok, dropWs t, r) else
    match readAttr fs r ((dropWs t).take (findP isWs (dropWs t))) with
    | none => (false, false, (dropWs t).drop (findP isWs (dropWs t)), r)
    | some r' => (true, ok, (dropWs t).drop (findP isWs (dropWs t)), r')

/-- `k` rounds. -/
def lsteps (fs : List Fld) : Nat → Bool × Bool × List UInt8 × Row → Bool × Bool × List UInt8 × Row
  | 0, x => x
  | k + 1, x => lsteps fs k (lstep fs x)

theorem lstep_false (fs : List Fld) (k : Nat) (ok : Bool) (t : List UInt8) (r : Row) :
    lsteps fs k (false, ok, t, r) = (false, ok, t, r) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- **The loop computes `readAttrs` of the tokens.** -/
theorem lstep_iter (fs : List Fld) (k : Nat) (w : List UInt8) (row : Row) :
    ((lsteps fs k (true, true, w, row)).2.1, (lsteps fs k (true, true, w, row)).2.2.2)
      = readAttrs fs row (tokF k w) := by
  induction k generalizing w row with
  | zero => rfl
  | succ k ih =>
    simp only [lsteps, lstep, tokF]
    by_cases h : dropWs w = []
    · rw [if_pos h, if_pos h, lstep_false]; rfl
    · rw [if_neg h, if_neg h]
      cases e : readAttr fs row ((dropWs w).take (findP isWs (dropWs w))) with
      | none => rw [lstep_false]; simp [readAttrs, e]
      | some r' => rw [ih]; simp [readAttrs, e]

/-- The line reader's frame. -/
def rFrame (o : Path) (s i j c n k t a v ok go r : Value) : Env :=
  [("row", .ptr o), ("s", s), ("_i", i), ("_j", j), ("_c", c), ("_n", n), ("_k", k), ("_t", t),
   ("_a", a), ("_v", v), ("_ok", ok), ("_go", go), ("_r", r)]

theorem rFrame_set_i (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_i" w = rFrame o s w j c n k t a v ok go r := rfl
theorem rFrame_set_j (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_j" w = rFrame o s i w c n k t a v ok go r := rfl
theorem rFrame_set_c (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_c" w = rFrame o s i j w n k t a v ok go r := rfl
theorem rFrame_set_n (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_n" w = rFrame o s i j c w k t a v ok go r := rfl
theorem rFrame_set_k (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_k" w = rFrame o s i j c n w t a v ok go r := rfl
theorem rFrame_set_t (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_t" w = rFrame o s i j c n k w a v ok go r := rfl
theorem rFrame_set_a (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_a" w = rFrame o s i j c n k t w v ok go r := rfl
theorem rFrame_set_v (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_v" w = rFrame o s i j c n k t a w ok go r := rfl
theorem rFrame_set_ok (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_ok" w = rFrame o s i j c n k t a v w go r := rfl
theorem rFrame_set_go (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_go" w = rFrame o s i j c n k t a v ok w r := rfl
theorem rFrame_set_r (o : Path) (s i j c n k t a v ok go r w : Value) :
    (rFrame o s i j c n k t a v ok go r).set "_r" w = rFrame o s i j c n k t a v ok go w := rfl

theorem rowfoot_apart {fs : List Fld} {o P : Path} (hap : o.overlaps P = false) :
    ∀ w, RowFoot fs o w → w.overlaps P = false := by
  rintro w ⟨f, -, rfl | rfl⟩ <;> exact fldPath_apart hap _

theorem readMem_keep {fs : List Fld} {o P : Path} (hap : o.overlaps P = false) {m m' : Mem}
    (h : PWrites (RowFoot fs o) m m') {v : Value} (hP : readMem m P = some v) : readMem m' P = some v := by
  rw [h.2 P (rowfoot_apart hap) (by rw [hP]; rfl), hP]

/-- What a round leaves: the frame with the model's next state. -/
def RoundPost (fs : List Fld) (o P : Path) (bs : List UInt8) (m : Mem) (S vn vk : Value)
    (x : Bool × Bool × List UInt8 × Row) (σ : CSubset.Store) : Prop :=
  ∃ m' ta' nt' vi vj vc va vv vr, σ = m'.toStore (rFrame o S vi vj vc vn vk (.span P ta' nt') va vv
      (.bool x.2.1) (.bool x.1) vr) ∧
    ta' + nt' ≤ bs.length ∧ nt' < 4294967296 ∧ win bs ta' nt' = x.2.2.1 ∧
    RowRep fs m' o x.2.2.2 ∧ PWrites (RowFoot fs o) m m'

theorem attrStep_ex {owner : Ident} {fs : List Fld} (hQ : Readers q owner fs)
    (hlkF : lookupFun q (names owner).readField = .ok (readFieldDef owner fs)) (hD : Distinct fs)
    {m : Mem} {o P : Path} {r : Row} {bs : List UInt8} {ta nt : Nat}
    (hR : RowRep fs m o r) (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : ta + nt ≤ bs.length) (hn : nt < 4294967296) (ok : Bool)
    (S vi vj vc vn vk va vv vr : Value) :
    Ex q (cl q (d + 3)) (attrStep owner)
      (m.toStore (rFrame o S vi vj vc vn vk (.span P ta nt) va vv (.bool ok) (.bool true) vr))
      (fun σ out => out = .normal ∧ RoundPost fs o P bs m S vn vk (lstep fs (true, ok, win bs ta nt, r)) σ) := by
  have hL := hQ.lib
  have htl : (win bs ta nt).length = nt := win_length hin
  unfold attrStep
  -- `_i = ssim_skip_ws(_t)`
  have hi1 := findP_le (fun c => !isWs c) (win bs ta nt)
  refine ex_cons (x_call_some (x := "_i") rfl (by simp [List.mapM]; rfl)
    (Amcc.Gen.SsimLibProof.skipWs_mspec (d := d + 2) hL.skip hB hin hn)) ?_
  rw [rFrame_set_i]
  -- `_t = sub(_t, _i, _t.n - _i)`
  refine ex_cons (x_set_var rfl (me_drop (ev_var rfl) rfl (by omega) hn)) ?_
  rw [rFrame_set_t]
  have hu : win bs (ta + findP (fun c => !isWs c) (win bs ta nt)) (nt - findP (fun c => !isWs c) (win bs ta nt))
      = dropWs (win bs ta nt) := by
    rw [win_drop (by omega)]; rfl
  have hin' : ta + findP (fun c => !isWs c) (win bs ta nt) + (nt - findP (fun c => !isWs c) (win bs ta nt))
      ≤ bs.length := by omega
  have hn' : nt - findP (fun c => !isWs c) (win bs ta nt) < 4294967296 := by omega
  have hul : (dropWs (win bs ta nt)).length = nt - findP (fun c => !isWs c) (win bs ta nt) := by
    rw [← hu, win_length hin']
  have hz : ∀ (k : Nat) (loc : Env) (x : Ident), loc.get? x = some (.span P (ta + k) (nt - k)) →
      ME m loc (.bin .eq (.spanLen (.rd (.var x))) (.lit (.u32 (UInt32.ofNat 0))))
      (.bool (decide (nt - k = 0))) := by
    intro k loc x hx
    refine me_bin (o := .eq) (by decide) (by decide) (me_spanLen (ev_var hx)) rfl ?_
    simp only [evalBin]
    congr 2
    by_cases h0 : nt - k = 0
    · simp [h0]
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro e
      have := congrArg UInt32.toNat e
      rw [UInt32.toNat_ofNat_of_lt' (show nt - k < 4294967296 by omega)] at this
      exact h0 (by simpa using this)
  by_cases h0 : nt - findP (fun c => !isWs c) (win bs ta nt) = 0
  · -- the end of the line
    have hd : dropWs (win bs ta nt) = [] := List.eq_nil_of_length_eq_zero (by rw [hul, h0])
    refine ex_cond (β := true) ((hz _ _ "_t" rfl).trans (by rw [decide_eq_true h0])) ?_
    simp only [if_true]
    refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
    rw [rFrame_set_go]
    refine ex_nil ⟨rfl, ?_⟩
    simp only [lstep, if_pos hd]
    exact ⟨m, _, _, _, _, _, _, _, _, rfl, hin', hn', by rw [hu, hd], hR, PWrites.refl _ _⟩
  · have hd : dropWs (win bs ta nt) ≠ [] := by
      intro e; have := congrArg List.length e; rw [hul] at this; simp at this; omega
    refine ex_cond (β := false) ((hz _ _ "_t" rfl).trans (by rw [decide_eq_false h0])) ?_
    simp only [Bool.false_eq_true, if_false]
    refine ex_blk ?_
    -- `_j = ssim_find_ws(_t)`
    have hj1 := findP_le isWs (dropWs (win bs ta nt))
    refine ex_cons (x_call_some (x := "_j") rfl (by simp [List.mapM]; rfl)
      (Amcc.Gen.SsimLibProof.findWs_mspec (d := d + 2) hL.fws hB hin' hn')) ?_
    rw [rFrame_set_j, hu]
    -- `_a = sub(_t, 0, _j)`
    refine ex_cons (x_set_var rfl (me_take (ev_var rfl) rfl (by omega) hn')) ?_
    rw [rFrame_set_a]
    -- `_t = sub(_t, _j, _t.n - _j)`
    refine ex_cons (x_set_var rfl (me_drop (ev_var rfl) rfl (by omega) hn')) ?_
    rw [rFrame_set_t]
    have htok : win bs (ta + findP (fun c => !isWs c) (win bs ta nt)) (findP isWs (dropWs (win bs ta nt)))
        = (dropWs (win bs ta nt)).take (findP isWs (dropWs (win bs ta nt))) := by
      rw [win_take (n := nt - findP (fun c => !isWs c) (win bs ta nt)) (by omega), hu]
    have hrest : win bs (ta + findP (fun c => !isWs c) (win bs ta nt) + findP isWs (dropWs (win bs ta nt)))
        (nt - findP (fun c => !isWs c) (win bs ta nt) - findP isWs (dropWs (win bs ta nt)))
        = (dropWs (win bs ta nt)).drop (findP isWs (dropWs (win bs ta nt))) := by
      rw [win_drop (by omega), hu]
    have htokl : ((dropWs (win bs ta nt)).take (findP isWs (dropWs (win bs ta nt)))).length
        = findP isWs (dropWs (win bs ta nt)) := by
      rw [← htok, win_length (by omega)]
    -- `_c = span_find_byte(_a, ':')`
    have hc1 := Amcc.Gen.SpanLib.findByte_le 58 ((dropWs (win bs ta nt)).take (findP isWs (dropWs (win bs ta nt))))
    refine ex_cons (x_call_some (x := "_c") rfl (by simp [List.mapM]; rfl)
      (Amcc.Gen.SpanLibMem.findByte_mspec (d := d + 2) (c := 58) hL.find hB (by omega)
        (by omega))) ?_
    rw [rFrame_set_c, htok]
    -- names for the scans' results
    generalize hKd : findP (fun c => !isWs c) (win bs ta nt) = K at *
    generalize hUd : dropWs (win bs ta nt) = U at *
    generalize hJd : findP isWs U = J at *
    generalize hTd : U.take J = T at *
    generalize hCd : findByte 58 T = C at *
    have hcmp : ∀ (loc : Env), loc.get? "_c" = some (.u32 (UInt32.ofNat C)) →
        loc.get? "_a" = some (.span P (ta + K) J) →
        ME m loc (.bin .eq (.rd (.var "_c")) (.spanLen (.rd (.var "_a")))) (.bool (decide (C = J))) := by
      intro loc h1 h2
      refine me_bin (o := .eq) (by decide) (by decide) (ev_var h1) (me_spanLen (ev_var h2)) ?_
      simp only [evalBin]
      congr 2
      by_cases hcj : C = J
      · simp [hcj]
      · simp only [hcj, decide_false, beq_eq_false_iff_ne]
        intro e
        have := congrArg UInt32.toNat e
        rw [UInt32.toNat_ofNat_of_lt' (show C < 4294967296 by omega),
          UInt32.toNat_ofNat_of_lt' (show J < 4294967296 by omega)] at this
        exact hcj this
    have hra : readAttr fs r T = (attrOf fs T).map (setp r) := readAttr_eq fs r T
    by_cases hcj : C = J
    · -- no `:`: stop
      refine ex_cond (β := true) ((hcmp _ rfl rfl).trans (by rw [decide_eq_true hcj])) ?_
      simp only [if_true]
      refine ex_blk ?_
      simp only [stop]
      refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
      refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
      rw [rFrame_set_ok, rFrame_set_go]
      refine ex_nil ⟨rfl, ?_⟩
      have hnone : readAttr fs r T = none := by
        rw [hra, attrOf_eq, if_pos (by rw [htokl]; exact hcj.symm ▸ hCd.symm ▸ rfl)]; rfl
      simp only [lstep, hUd, hJd, hTd, hnone]
      rw [if_neg hd]
      exact ⟨m, _, _, _, _, _, _, _, _, rfl, by omega, by omega, hrest, hR, PWrites.refl _ _⟩
    · have hCJ : C < J := by omega
      refine ex_cond (β := false) ((hcmp _ rfl rfl).trans (by rw [decide_eq_false hcj])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_blk ?_
      have hC32 : (UInt32.ofNat C + UInt32.ofNat 1).toNat = C + 1 := by
        rw [u32_add_toNat (by rw [UInt32.toNat_ofNat_of_lt' (show C < 4294967296 by omega)]; simp; omega),
          UInt32.toNat_ofNat_of_lt' (show C < 4294967296 by omega)]; rfl
      have hJ32 : (UInt32.ofNat J).toNat = J := UInt32.toNat_ofNat_of_lt' (show J < 4294967296 by omega)
      have hsub : (UInt32.ofNat J - (UInt32.ofNat C + UInt32.ofNat 1)).toNat = J - (C + 1) := by
        rw [u32_sub_toNat (by rw [hC32, hJ32]; omega), hC32, hJ32]
      -- `_v = sub(_a, _c + 1, _a.n - (_c + 1))`
      have e1 : ME m (rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
          (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J) vv (.bool ok) (.bool true) vr) (.rd (.var "_a")) (.span P (ta + K) J) := ev_var rfl
      have e2 : ME m (rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
          (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J) vv (.bool ok) (.bool true) vr) (.bin .add (.rd (.var "_c")) (.lit (.u32 (UInt32.ofNat 1))))
          (.u32 (UInt32.ofNat C + UInt32.ofNat 1)) :=
        me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl
      have e3 : ME m (rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
          (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J) vv (.bool ok) (.bool true) vr) (.bin .sub (.spanLen (.rd (.var "_a")))
          (.bin .add (.rd (.var "_c")) (.lit (.u32 (UInt32.ofNat 1)))))
          (.u32 (UInt32.ofNat J - (UInt32.ofNat C + UInt32.ofNat 1))) :=
        me_bin (o := .sub) (by decide) (by decide) (me_spanLen e1) e2 rfl
      have hv := me_spanSub e1 e2 e3 (by rw [hC32, hsub]; omega)
      rw [hC32, hsub] at hv
      refine ex_cons (x_set_var rfl hv) ?_
      rw [rFrame_set_v]
      have htT : win bs (ta + K) J = T := htok
      have hV : win bs (ta + K + (C + 1)) (J - (C + 1)) = T.drop (C + 1) := by
        rw [win_drop (by omega), htT]
      have hinV : ta + K + (C + 1) + (J - (C + 1)) ≤ bs.length := by omega
      have hnV : J - (C + 1) < 4294967296 := by omega
      have hattr : attrSet fs (T.take C) (unquote (T.drop (C + 1))) = attrOf fs T := by
        rw [attrOf_eq, if_neg (by rw [htokl, hCd]; exact hcj), hCd]
      -- the rest, from `_v` holding the unquoted value
      have cont : ∀ (av nv : Nat), win bs av nv = unquote (T.drop (C + 1)) → av + nv ≤ bs.length →
          nv < 4294967296 →
          Ex q (cl q (d + 3))
            [.call (some "_r") (names owner).readField
                [.rd (.var "row"), .spanSub (.rd (.var "_a")) (.lit (.u32 (UInt32.ofNat 0))) (.rd (.var "_c")),
                 .rd (.var "_v")],
              .cond (.rd (.var "_r")) .skip (Stmt.block stop)]
            (m.toStore (rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
              (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J) (.span P av nv) (.bool ok) (.bool true) vr))
            (fun σ out => out = .normal ∧
              RoundPost fs o P bs m S vn vk (lstep fs (true, ok, win bs ta nt, r)) σ) := by
        intro av nv hw hin2 hn2
        obtain ⟨m', hc, hpost⟩ := readFieldMaybe_spec (q := q) (d := d) hQ hlkF hD hR hB
          (an := ta + K) (nn := C) (av := av) (nv := nv) (by omega) (by omega) hin2 hn2
        have hnm : win bs (ta + K) C = T.take C := by rw [win_take (n := J) (by omega), htT]
        rw [hnm, hw, hattr] at hc hpost
        have hargs : [Expr.rd (.var "row"), .spanSub (.rd (.var "_a")) (.lit (.u32 (UInt32.ofNat 0)))
            (.rd (.var "_c")), .rd (.var "_v")].mapM (evalExpr (m.toStore (rFrame o S (.u32 (UInt32.ofNat K))
            (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk (.span P (ta + K + J) (nt - K - J))
            (.span P (ta + K) J) (.span P av nv) (.bool ok) (.bool true) vr)))
            = .ok [.ptr o, .span P (ta + K) C, .span P av nv] :=
          mapM_evalExpr_cons (ev_var rfl) (mapM_evalExpr_cons (me_take (ev_var rfl) rfl (by omega) (by omega))
            (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil))
        refine ex_cons (x_call_some (x := "_r") rfl hargs hc) ?_
        rw [rFrame_set_r]
        have hlst : ∀ r', readAttr fs r T = r' → lstep fs (true, ok, win bs ta nt, r) =
            match r' with
            | none => (false, false, U.drop J, r)
            | some r'' => (true, ok, U.drop J, r'') := by
          intro r' hr'
          simp only [lstep, hUd, hJd, hTd, hr']
          rw [if_neg hd]
        cases e : attrOf fs T with
        | none =>
          rw [e] at hpost
          simp only [Option.isSome_none] at hc ⊢
          rw [hpost]
          refine ex_cond (β := false) (ev_var rfl) ?_
          simp only [Bool.false_eq_true, if_false]
          refine ex_blk ?_
          simp only [stop]
          refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
          refine ex_cons (x_set_var rfl (ev_lit_bool false)) ?_
          rw [rFrame_set_ok, rFrame_set_go]
          refine ex_nil ⟨rfl, ?_⟩
          rw [hlst none (by rw [hra, e]; rfl)]
          exact ⟨m, _, _, _, _, _, _, _, _, rfl, by omega, by omega, hrest, hR, PWrites.refl _ _⟩
        | some p =>
          obtain ⟨i, x⟩ := p
          rw [e] at hpost
          simp only [Option.isSome_some] at hc ⊢
          refine ex_cond (β := true) (ev_var rfl) ?_
          simp only [if_true]
          refine ex_cons rfl ?_
          refine ex_nil ⟨rfl, ?_⟩
          rw [hlst (some (r.set i x)) (by rw [hra, e]; rfl)]
          exact ⟨m', _, _, _, _, _, _, _, _, rfl, by omega, by omega, hrest, hpost.1, hpost.2⟩
      -- `""` and `''` read as empty
      have hq := me_lor (me_isBytes (m := m) (e := .rd (.var "_v")) (ev_var rfl) hB hinV hnV [34, 34] (by decide))
        (me_isBytes (m := m) (e := .rd (.var "_v")) (ev_var rfl) hB hinV hnV [39, 39] (by decide))
        (loc := rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
          (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J)
          (.span P (ta + K + (C + 1)) (J - (C + 1))) (.bool ok) (.bool true) vr)
      by_cases hqq : T.drop (C + 1) = [34, 34] ∨ T.drop (C + 1) = [39, 39]
      · refine ex_cond (β := true) (hq.trans (by
          rw [hV]; rcases hqq with h | h <;> simp [h])) ?_
        simp only [if_true]
        have h0 := me_spanSub (m := m) (P := P) (o := ta + K + (C + 1)) (n := J - (C + 1))
          (e := .rd (.var "_v")) (eo := .lit (.u32 (UInt32.ofNat 0))) (en := .lit (.u32 (UInt32.ofNat 0)))
          (a := UInt32.ofNat 0) (b := UInt32.ofNat 0) (ev_var rfl) (ev_lit_u32 _) (ev_lit_u32 _) (by simp)
          (loc := rFrame o S (.u32 (UInt32.ofNat K)) (.u32 (UInt32.ofNat J)) (.u32 (UInt32.ofNat C)) vn vk
            (.span P (ta + K + J) (nt - K - J)) (.span P (ta + K) J)
            (.span P (ta + K + (C + 1)) (J - (C + 1))) (.bool ok) (.bool true) vr)
        have hz0 : (UInt32.ofNat 0).toNat = 0 := rfl
        rw [hz0, Nat.add_zero] at h0
        refine ex_cons (x_set_var rfl h0) ?_
        rw [rFrame_set_v]
        exact cont _ _ (by simp [win, unquote, hqq]) (by omega) (by decide)
      · refine ex_cond (β := false) (hq.trans (by
          rw [hV, decide_eq_false (fun h => hqq (Or.inl h)), decide_eq_false (fun h => hqq (Or.inr h))]
          rfl)) ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        exact cont _ _ (by rw [hV, unquote, if_neg hqq]) hinV hnV


/-! ### Reset -/

/-- card `ssim-arrays`: `amcc_span_of(row->c, 0, k)` over a byte array of the row. -/
theorem me_spanOfFld {m : Mem} {loc : Env} {o : Path} {c : Ident} {w : List UInt8} {k : Nat}
    (hrow : loc.get? "row" = some (.ptr o)) (h1 : rdP m o c = some (.arr (w.map .u8)))
    (hk : k ≤ w.length) (hk32 : k < 2 ^ 32) :
    ME m loc (.spanOf (.fld (.deref "row") c) (.lit (.u32 (UInt32.ofNat 0))) (.lit (.u32 (UInt32.ofNat k))))
      (.span (fldPath o c) 0 k) := by
  unfold ME
  rw [evalExpr_spanOf_ok (Amcc.View.resolve_fld_of_readPath (q := o) (by simpa [Store.getLocal, Mem.toStore] using hrow)
    (readPath_of_readMem h1)) rfl rfl]
  have := spanOfLoc_ok (σ := m.toStore loc) (o := UInt32.ofNat 0) (n := UInt32.ofNat k)
    (readPath_of_readMem h1) (by rw [UInt32.toNat_ofNat_of_lt' hk32]; simp; omega)
  rw [this, UInt32.toNat_ofNat_of_lt' hk32]
  rfl

theorem reset_one {owner : Ident} {f : Fld}
    (hinit : ∀ N, f.kind = .str N → lookupFun q (Templates.Smallstr.names owner f.c).init
      = .ok (Templates.Smallstr.initDef (Templates.Smallstr.names owner f.c) owner))
    (hL : Lib q) (hlk : lookupFun q (fieldReadName owner f) = .ok (fieldReadDef owner f))
    {m : Mem} {o : Path} {v0 : Val} (hF : FldRep m o f v0) {loc : Env}
    (hrow : loc.get? "row" = some (.ptr o)) :
    ∃ m', execAt q (cl q (d + 3)) (resetStmt owner f) (m.toStore loc) = .ok (m'.toStore loc, .normal) ∧
      FldRep m' o f (dflt f.kind) ∧ PWrites (FFoot o f) m m' := by
  unfold resetStmt
  cases hk : f.kind with
  | str N =>
    simp only [FldRep, hk] at hF
    obtain ⟨w, -, bs, k, h1, h2, h3, -⟩ := hF
    refine ⟨_, x_call_none (mapM_evalExpr_cons (ev_var hrow) mapM_evalExpr_nil)
      (Amcc.Gen.Smallstr.init_spec (hinit N hk) h2 (d + 2)), ?_, ?_⟩
    · simp only [FldRep, hk, dflt]
      exact ⟨[], rfl, Amcc.Gen.Smallstr.init_rep h1 h3.size h2⟩
    · exact Amcc.Gen.Smallstr.init_writes m o _
  | tail K =>
    -- card `ssim-arrays`: `row->n_f = 0`
    simp only [FldRep, hk] at hF
    obtain ⟨w, -, bs, k, h1, h2, h3, -⟩ := hF
    refine ⟨_, x_set_pq (x := "row") hrow h2 rfl, ?_, (PWrites.refl _ _).wrP (Or.inr rfl) _⟩
    simp only [FldRep, hk, dflt]
    exact ⟨[], rfl, Amcc.Gen.Varlen.init_rep h1 h3 h2⟩
  | fixed N =>
    -- card `ssim-arrays`: the array's own reader on an empty span of it
    have hF0 := hF
    simp only [FldRep, hk] at hF
    obtain ⟨w, -, hl, hN, h1⟩ := hF
    have hsp := me_spanOfFld (loc := loc) (k := 0) hrow h1 (by omega) (by omega)
    obtain ⟨m', hc, hW, hpost⟩ := readField_spec (q := q) (d := d + 1) hL hlk
      (fun N' h => by rw [hk] at h; cases h) hF0 (P := fldPath o f.c) (bs := w) (a := 0) (n := 0)
      h1 (by omega) (by decide)
    have he : readVal f.kind (win w 0 0) = some (.str (List.replicate N 0)) := by
      rw [hk]; simp [readVal, win, findP]
    refine ⟨m', x_call_none (mapM_evalExpr_cons (ev_var hrow) (mapM_evalExpr_cons hsp mapM_evalExpr_nil)) hc,
      ?_, hW⟩
    rw [he] at hpost
    simp only [dflt, hk] at hpost ⊢
    exact hpost
  | _ =>
    simp only [FldRep, hk] at hF
    obtain ⟨-, x, -, hx⟩ := hF
    refine ⟨_, x_set_pq (x := "row") hrow hx rfl, ?_, (PWrites.refl _ _).wrP (Or.inl rfl) _⟩
    simp only [FldRep, hk, dflt]
    refine ⟨by simp [ValidV], _, rfl, ?_⟩
    rw [rdP_wrP_self (by rw [hx]; rfl)]
    all_goals rfl

theorem reset_ex {owner : Ident} {fs : List Fld}
    (hinit : ∀ f ∈ fs, ∀ N, f.kind = .str N → lookupFun q (Templates.Smallstr.names owner f.c).init
      = .ok (Templates.Smallstr.initDef (Templates.Smallstr.names owner f.c) owner))
    (hL : Lib q) (hfld : ∀ f ∈ fs, lookupFun q (fieldReadName owner f) = .ok (fieldReadDef owner f))
    (hD : Distinct fs) {o : Path} {loc : Env} (hrow : loc.get? "row" = some (.ptr o))
    {as : List Stmt} {Q : CSubset.Store → Outcome → Prop} {m0 : Mem}
    (k : ∀ m', RowRep fs m' o (dflts fs) → PWrites (RowFoot fs o) m0 m' →
      Ex q (cl q (d + 3)) as (m'.toStore loc) Q) :
    ∀ (suf pre : List Fld) (m : Mem) (r : Row), fs = pre ++ suf → RowRep fs m o r →
      PWrites (RowFoot fs o) m0 m →
      (∀ i (hi : i < pre.length), r[i]? = some (dflt pre[i].kind)) →
      Ex q (cl q (d + 3)) (suf.map (resetStmt owner) ++ as) (m.toStore loc) Q := by
  intro suf
  induction suf with
  | nil =>
    intro pre m r hfs hR hW hpre
    simp only [List.append_nil] at hfs
    subst hfs
    have : r = dflts fs := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < fs.length
      · rw [hpre i hi]; simp [dflts, hi]
      · rw [List.getElem?_eq_none (by rw [hR.1]; omega), List.getElem?_eq_none (by simp [dflts]; omega)]
    subst this
    exact k m hR hW
  | cons f suf ih =>
    intro pre m r hfs hR hW hpre
    have hfmem : f ∈ fs := by rw [hfs]; simp
    have hlt : pre.length < fs.length := by rw [hfs]; simp
    have hget : fs[pre.length] = f := by
      have : fs[pre.length]? = some f := by rw [hfs]; simp
      rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
    have hrl : pre.length < r.length := by rw [hR.1]; exact hlt
    have hF := hR.2 pre.length f (r[pre.length]'hrl) (by rw [List.getElem?_eq_getElem hlt, hget])
      (List.getElem?_eq_getElem hrl)
    obtain ⟨m', hx, hF', hW'⟩ := reset_one (q := q) (d := d) (hinit f hfmem) hL (hfld f hfmem) hF hrow
    simp only [List.map_cons, List.cons_append]
    refine ex_cons hx ?_
    refine ih (pre ++ [f]) m' (r.set pre.length (dflt f.kind)) (by rw [hfs]; simp)
      (RowRep_set hD hR hlt (by rw [hget]; exact hW') (by rw [hget]; exact hF'))
      (hW.trans (hW'.mono (fun w hw => ⟨f, hfmem, hw⟩))) ?_
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.getElem?_set]
    by_cases hij : pre.length = i
    · subst hij
      rw [if_pos rfl, if_pos hrl]
      simp
    · rw [if_neg hij, hpre i (by omega)]
      simp [List.getElem_append_left (show i < pre.length by omega)]

/-! ### The line -/

theorem ex_weaken {c : Cl} {ss : List Stmt} {σ : CSubset.Store} {Q Q' : CSubset.Store → Outcome → Prop}
    (h : Ex q c ss σ Q) (hq : ∀ σ o, Q σ o → Q' σ o) : Ex q c ss σ Q' := by
  obtain ⟨σ', o, h1, h2⟩ := h
  exact ⟨σ', o, h1, hq _ _ h2⟩

theorem lsteps_succ (fs : List Fld) (k : Nat) (x : Bool × Bool × List UInt8 × Row) :
    lsteps fs (k + 1) x = lstep fs (lsteps fs k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (lstep fs x)

theorem lstep_go_false (fs : List Fld) (x : Bool × Bool × List UInt8 × Row) (h : x.1 = false) :
    lstep fs x = x := by
  obtain ⟨g, ok, t, r⟩ := x
  simp only at h; subst h; rfl

/-- **`C_ReadStrptrMaybe`, as a call**: the line `s` is read as `readLine`
says — the tag, then every attribute from the defaults, stopping at the first
that fails — and the row holds the result; only the readable fields are
written. The line is a span over any `u8` array apart from the row. -/
theorem readStrptr_spec {owner : Ident} {tag : List UInt8} {fs : List Fld} (hQ : Readers q owner fs)
    (hlkF : lookupFun q (names owner).readField = .ok (readFieldDef owner fs))
    (hlk : lookupFun q (names owner).readStrptr = .ok (readStrptrDef owner tag fs))
    (hinit : ∀ f ∈ fs, ∀ N, f.kind = .str N → lookupFun q (Templates.Smallstr.names owner f.c).init
      = .ok (Templates.Smallstr.initDef (Templates.Smallstr.names owner f.c) owner))
    (hD : Distinct fs) (htag : tag.length < 4294967296)
    {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) (hap : o.overlaps P = false) :
    ∃ m', callAt q (d + 3) m (names owner).readStrptr [.ptr o, .span P a n]
        = .ok (m', some (.bool (readLine tag fs (win bs a n) r).1)) ∧
      RowRep fs m' o (readLine tag fs (win bs a n) r).2 ∧ PWrites (RowFoot fs o) m m' := by
  have hL := hQ.lib
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d + 3) (args := [.ptr o, .span P a n])
    (fr := rFrame o (.span P a n) (.u32 0) (.u32 0) (.u32 0) (.u32 0) (.u32 0) (.span P a n)
      (.span P a n) (.span P a n) (.bool false) (.bool false) (.bool false))
    (R := fun m' rv => rv = some (.bool (readLine tag fs (win bs a n) r).1) ∧
      RowRep fs m' o (readLine tag fs (win bs a n) r).2 ∧ PWrites (RowFoot fs o) m m') hlk rfl rfl (by
    have htl : (win bs a n).length = n := win_length hin
    have hi1 := findP_le (fun c => !isWs c) (win bs a n)
    refine ex_cons (x_call_some (x := "_i") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
      (Amcc.Gen.SsimLibProof.skipWs_mspec (d := d + 2) hL.skip hB hin hn)) ?_
    rw [rFrame_set_i]
    refine ex_cons (x_set_var rfl (me_drop (ev_var rfl) rfl (by omega) hn)) ?_
    rw [rFrame_set_t]
    have hu : win bs (a + findP (fun c => !isWs c) (win bs a n)) (n - findP (fun c => !isWs c) (win bs a n))
        = dropWs (win bs a n) := by
      rw [win_drop (by omega)]; rfl
    have hin' : a + findP (fun c => !isWs c) (win bs a n) + (n - findP (fun c => !isWs c) (win bs a n))
        ≤ bs.length := by omega
    have hn' : n - findP (fun c => !isWs c) (win bs a n) < 4294967296 := by omega
    have hul : (dropWs (win bs a n)).length = n - findP (fun c => !isWs c) (win bs a n) := by
      rw [← hu, win_length hin']
    have hj1 := findP_le isWs (dropWs (win bs a n))
    refine ex_cons (x_call_some (x := "_j") rfl (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil)
      (Amcc.Gen.SsimLibProof.findWs_mspec (d := d + 2) hL.fws hB hin' hn')) ?_
    rw [rFrame_set_j, hu]
    refine ex_cons (x_set_var rfl (me_take (ev_var rfl) rfl (by omega) hn')) ?_
    rw [rFrame_set_a]
    have htg : win bs (a + findP (fun c => !isWs c) (win bs a n)) (findP isWs (dropWs (win bs a n)))
        = (dropWs (win bs a n)).take (findP isWs (dropWs (win bs a n))) := by
      rw [win_take (n := n - findP (fun c => !isWs c) (win bs a n)) (by omega), hu]
    have hcond := me_isBytes (m := m) (e := .rd (.var "_a")) (ev_var rfl) hB (by omega) (by omega) tag htag
      (loc := (rFrame o (.span P a n) (.u32 (UInt32.ofNat (findP (fun c => !isWs c) (win bs a n))))
          (.u32 (UInt32.ofNat (findP isWs (dropWs (win bs a n))))) (.u32 0) (.u32 0) (.u32 0)
          (.span P (a + findP (fun c => !isWs c) (win bs a n)) (n - findP (fun c => !isWs c) (win bs a n)))
          (.span P (a + findP (fun c => !isWs c) (win bs a n)) (findP isWs (dropWs (win bs a n))))
          (.span P a n) (.bool false) (.bool false) (.bool false)))
    rw [htg] at hcond
    by_cases ht : (dropWs (win bs a n)).take (findP isWs (dropWs (win bs a n))) = tag
    · refine ex_cond (β := true) (hcond.trans (by rw [decide_eq_true ht])) ?_
      simp only [if_true]
      refine ex_cons rfl ?_
      refine ex_cons (x_set_var rfl (me_drop (ev_var rfl) rfl (by omega) hn')) ?_
      rw [rFrame_set_t]
      have hrest : win bs (a + findP (fun c => !isWs c) (win bs a n) + findP isWs (dropWs (win bs a n)))
          (n - findP (fun c => !isWs c) (win bs a n) - findP isWs (dropWs (win bs a n)))
          = (dropWs (win bs a n)).drop (findP isWs (dropWs (win bs a n))) := by
        rw [win_drop (by omega), hu]
      have hrl : ((dropWs (win bs a n)).drop (findP isWs (dropWs (win bs a n)))).length
          = n - findP (fun c => !isWs c) (win bs a n) - findP isWs (dropWs (win bs a n)) := by
        rw [← hrest, win_length (by omega)]
      have hrl' : readLine tag fs (win bs a n) r = readAttrs fs (dflts fs)
          (tokF (n - findP (fun c => !isWs c) (win bs a n) - findP isWs (dropWs (win bs a n)))
            ((dropWs (win bs a n)).drop (findP isWs (dropWs (win bs a n))))) := by
        unfold readLine; simp only; rw [if_pos ht, hrl]
      rw [hrl']
      generalize hKd : findP (fun c => !isWs c) (win bs a n) = K at *
      generalize hJd : findP isWs (dropWs (win bs a n)) = J at *
      generalize hRd : (dropWs (win bs a n)).drop J = rest at *
      refine reset_ex (q := q) (d := d) hinit hL hQ.field hD rfl (m0 := m) (fun m1 hR1 hW1 => ?_) fs [] m r rfl hR
        (PWrites.refl _ _) (by simp)
      -- `_ok = true; _go = true; _n = _t.n`
      refine ex_cons (x_set_var rfl (ev_lit_bool true)) ?_
      refine ex_cons (x_set_var rfl (ev_lit_bool true)) ?_
      refine ex_cons (x_set_var rfl (me_spanLen (ev_var rfl))) ?_
      rw [rFrame_set_ok, rFrame_set_go, rFrame_set_n]
      have hN32 : (UInt32.ofNat (n - K - J)).toNat = n - K - J :=
        UInt32.toNat_ofNat_of_lt' (show n - K - J < 4294967296 by omega)
      refine ex_forN_inv (n := n - K - J) (by rw [evalIndex_var rfl, hN32])
        (fun i σ => ∃ vk, RoundPost fs o P bs m1 (.span P a n) (.u32 (UInt32.ofNat (n - K - J))) vk
          (lsteps fs i (true, true, rest, dflts fs)) σ)
        (fun i σ hi hI => ?_) ⟨.u32 0, m1, _, _, _, _, _, _, _, _, rfl, by omega, by omega, hrest, hR1,
          PWrites.refl _ _⟩ (fun σ hI => ?_)
      · obtain ⟨vk, m', ta', nt', vi, vj, vc, va, vv, vr, rfl, hb1, hb2, hwin, hRr, hWr⟩ := hI
        rw [toStore_setLocal, rFrame_set_k]
        have hB' : readMem m' P = some (.arr (bs.map .u8)) := readMem_keep hap (hW1.trans hWr) hB
        cases hx : lsteps fs i (true, true, rest, dflts fs) with
        | mk g rest2 =>
          obtain ⟨ok, t, rr⟩ := rest2
          rw [hx] at hwin hRr
          simp only at hwin hRr ⊢
          cases g with
          | true =>
            refine ex_cond (β := true) (ev_var rfl) ?_
            simp only [if_true]
            refine ex_blk ?_
            rw [List.append_nil]
            refine ex_weaken (attrStep_ex (q := q) (d := d) hQ hlkF hD hRr hB' hb1 hb2 ok _ _ _ _ _ _ _ _ _) ?_
            rintro σ1 o1 ⟨rfl, m'', ta'', nt'', vi', vj', vc', va', vv', vr', hσ1, hc1, hc2, hc3, hc4, hc5⟩
            refine ⟨rfl, .u32 (UInt32.ofNat i), m'', ta'', nt'', vi', vj', vc', va', vv', vr', ?_, hc1, hc2, ?_, ?_,
              hWr.trans hc5⟩
            · rw [hσ1, lsteps_succ, hx, ← hwin]
            · rw [lsteps_succ, hx, ← hwin]; exact hc3
            · rw [lsteps_succ, hx, ← hwin]; exact hc4
          | false =>
            refine ex_cond (β := false) (ev_var rfl) ?_
            simp only [Bool.false_eq_true, if_false]
            refine ex_cons rfl ?_
            refine ex_nil ⟨rfl, .u32 (UInt32.ofNat i), m', ta', nt', vi, vj, vc, va, vv, vr, ?_, hb1, hb2, ?_, ?_, hWr⟩
            · rw [lsteps_succ, hx]; rfl
            · rw [lsteps_succ, hx]; exact hwin
            · rw [lsteps_succ, hx]; exact hRr
      · obtain ⟨vk, m', ta', nt', vi, vj, vc, va, vv, vr, rfl, -, -, -, hRr, hWr⟩ := hI
        rw [toStore_setLocal, rFrame_set_k]
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
        have hit := lstep_iter fs (n - K - J) rest (dflts fs)
        simp only [Mem.toStore_toMem, outV]
        rw [← hit]
        exact ⟨rfl, hRr, hW1.trans hWr⟩
    · refine ex_cond (β := false) (hcond.trans (by rw [decide_eq_false ht])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      have hrl' : readLine tag fs (win bs a n) r = (false, r) := by
        unfold readLine; simp only; rw [if_neg ht]
      rw [hrl']
      exact ⟨rfl, hR, PWrites.refl _ _⟩)
  exact ⟨m', by rw [hc, h1], h2, h3⟩

end Amcc.Gen.SsimProof
