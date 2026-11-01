import Amcc.Gen.SsimLibProof
import Amcc.Gen.SmallstrStrptr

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
open Amcc.Gen.SsimLib (isSafe findP skipWsDef findWsDef findUnsafeDef)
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

end Amcc.Gen.SsimProof
