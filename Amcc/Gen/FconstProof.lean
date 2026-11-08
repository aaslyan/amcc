import Amcc.Gen.Fconst
import Amcc.Gen.SsimPrint

/-!
# `Fconst`'s call specifications (card `t5a`)

The field of the row at `o` holds `enc f.ty v`. Bottom-up:

* `getEnum_spec`, `setEnum_spec`: the field, read and written;
* `setStrptrMaybe_spec`: the value of the first constant named by the span's
  bytes (`valOf`), written with `true`; `false` and nothing written when no
  name is;
* `setStrptr_spec`: that value, or `dflt`;
* `readStrptrMaybe_spec`: a name, else the number within the field's width
  (`readM`);
* `toCstr_spec`: the first name of the value (`nameOf`) written into the line
  from `pos`, the position after it returned; nothing when it has none;
* `print_spec`: `printM`, the name or the number in decimal.

None needs the row apart from the span or the line: each function reads the
field before it writes anything.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Fconst

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Templates.Ssim (isBytes putBytes numBody Fld Kind fieldReadName)
open Amcc.Gen.SpanLib (win parseU64 parseU64OkDef parseU64Def)
open Amcc.Gen.SsimLib (lineTy wr decStr putU64Def)
open Amcc.Gen.SsimProof (me_isBytes numBody_ex castv nFrame ex_weaken)
open Amcc.Gen.SsimPrint (putBytes_ex AgreeP putU64_spec wr_nil)

variable {p : Program} (f : Fc)

/-- A value of the field's type. -/
def enc : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

/-- **The constants are ones the functions handle**: an unsigned integer
field, every value within its width, every name not empty and of a length a
`u32` holds. Decided per schema. -/
def Fc.Valid : Prop :=
  (f.ty = .u8 ∨ f.ty = .u32 ∨ f.ty = .u64) ∧
    ∀ c ∈ f.cs, c.1 ≠ [] ∧ c.1.length < 4294967296 ∧ c.2 < 2 ^ f.bits

instance : Decidable f.Valid := by unfold Fc.Valid; infer_instance

/-- What `ReadStrptrMaybe` reads: a name, else a number within the width. -/
def readM (w : List UInt8) : Option Nat :=
  match valOf f.cs w with
  | some k => some k
  | none => ((parseU64 w).filter (fun v => v.toNat ≤ f.lim)).map (·.toNat)

theorem ev_litOf {σ : CSubset.Store} (t : ScalarTy) (n : Nat) : evalExpr σ (litOf t n) = .ok (enc t n) := by
  cases t <;> rfl

theorem bits_pos (hv : f.Valid) : f.bits = 8 ∨ f.bits = 32 ∨ f.bits = 64 := by
  rcases hv.1 with h | h | h <;> simp [Fc.bits, h, Dmmeta.bitfldBits]

theorem u8_beq {a b : Nat} (ha : a < 256) (hb : b < 256) : (a.toUInt8 == b.toUInt8) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg UInt8.toNat e
  simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
  omega

theorem u32_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (a.toUInt32 == b.toUInt32) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg UInt32.toNat e
  simp only [Nat.toUInt32, UInt32.toNat_ofNat'] at this
  omega

theorem u64_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg UInt64.toNat e
  simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
  omega

/-- Two values of the field's type, compared. -/
theorem enc_eq (hv : f.Valid) {a b : Nat} (ha : a < 2 ^ f.bits) (hb : b < 2 ^ f.bits) :
    evalBin .eq (enc f.ty a) (enc f.ty b) = .ok (.bool (a == b)) := by
  rcases hv.1 with h | h | h <;> simp only [Fc.bits, h, Dmmeta.bitfldBits] at ha hb <;> rw [h] <;>
    simp only [enc, evalBin]
  · rw [u8_beq ha hb]
  · rw [u32_beq ha hb]
  · rw [u64_beq ha hb]

/-! ## `GetEnum`, `SetEnum` -/

/-- **`GetEnum(row)`**: the field; memory unchanged. -/
theorem getEnum_spec (hlk : lookupFun p (f.fn "GetEnum") = .ok (getEnumDef f))
    {m : Mem} {o : Path} {w : Value} (hw : rdP m o f.fld = some w) (d : Nat) :
    callAt p d m (f.fn "GetEnum") [.ptr o] = .ok (m, some w) :=
  callAt_val hlk rfl rfl (ex_ret (x_ret_some (ev_pq rfl hw)) ⟨rfl, rfl⟩)

/-- **`SetEnum(row, rhs)`**: the field becomes `rhs`; nothing else is written. -/
theorem setEnum_spec (hlk : lookupFun p (f.fn "SetEnum") = .ok (setEnumDef f))
    {m : Mem} {o : Path} {w0 : Value} (hw : rdP m o f.fld = some w0) (v : Value) (d : Nat) :
    callAt p d m (f.fn "SetEnum") [.ptr o, v] = .ok (wrP m o f.fld v, none) := by
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP m o f.fld v) (args := [.ptr o, v])
    (fr := [("row", .ptr o), ("rhs", v)]) hlk rfl rfl
    (ex_cons (x_set_pq rfl hw (ev_var rfl)) (ex_nil ⟨rfl, rfl⟩))
  exact hc

/-! ## `SetStrptrMaybe`, `SetStrptr` -/

theorem valOf_cons (c : List UInt8 × Nat) (cs : List (List UInt8 × Nat)) (w : List UInt8) :
    valOf (c :: cs) w = if w = c.1 then some c.2 else valOf cs w := by
  unfold valOf
  by_cases h : w = c.1
  · subst h; simp
  · simp only [List.find?_cons, h, if_false]
    have : (c.1 == w) = false := by simp; exact fun e => h e.symm
    rw [this]

/-- The name arms, from any tail of the constants. -/
theorem valArms_ex (hv : f.Valid) {c : Cl} {m : Mem} {o : Path} {w0 : Value} (hw : rdP m o f.fld = some w0)
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) :
    ∀ cs, (∀ x ∈ cs, x ∈ f.cs) →
      Ex p c (cs.map (valArm f) ++ [ret (bl false)]) (m.toStore [("row", .ptr o), ("s", .span P a n)])
        (fun σ out => match valOf cs (win bs a n) with
          | some k => σ.toMem = wrP m o f.fld (enc f.ty k) ∧ outV out = some (.bool true)
          | none => σ.toMem = m ∧ outV out = some (.bool false)) := by
  intro cs
  induction cs with
  | nil => intro _; exact ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩
  | cons x cs ih =>
    intro hsub
    have hx := (hv.2 x (hsub x (List.mem_cons_self ..))).2.1
    have hb := me_isBytes (m := m) (loc := [("row", .ptr o), ("s", .span P a n)]) (e := rv "s")
      (ev_var rfl) hB hin hn x.1 hx
    simp only [List.map_cons, List.cons_append]
    refine ex_when hb ?_
    rw [valOf_cons]
    by_cases e : win bs a n = x.1
    · simp only [e, decide_true, if_true, List.cons_append, List.nil_append]
      refine ex_cons (x_set_pq rfl hw (ev_litOf _ _)) (ex_ret (x_ret_some rfl) ⟨rfl, rfl⟩)
    · simp only [e, decide_false, Bool.false_eq_true, if_false, List.nil_append]
      exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))

/-- **`SetStrptrMaybe(row, s)`**, `s` the bytes `a … a + n - 1` of the array
at `P`: the field holds the value of the first constant named by them, and
the answer is `true`; when none is, `false`, memory unchanged. -/
theorem setStrptrMaybe_spec (hv : f.Valid) (hlk : lookupFun p (f.fn "SetStrptrMaybe") = .ok (setStrptrMaybeDef f))
    {m : Mem} {o : Path} {w0 : Value} (hw : rdP m o f.fld = some w0)
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) (d : Nat) :
    callAt p d m (f.fn "SetStrptrMaybe") [.ptr o, .span P a n] =
      .ok (match valOf f.cs (win bs a n) with
        | some k => (wrP m o f.fld (enc f.ty k), some (.bool true))
        | none => (m, some (.bool false))) := by
  obtain ⟨m', r, hc, hR⟩ := callAt_ex (d := d) (R := fun m' r => match valOf f.cs (win bs a n) with
      | some k => m' = wrP m o f.fld (enc f.ty k) ∧ r = some (.bool true)
      | none => m' = m ∧ r = some (.bool false)) (args := [.ptr o, .span P a n])
      (fr := [("row", .ptr o), ("s", .span P a n)]) hlk rfl rfl
    (valArms_ex f hv hw hB hin hn f.cs (fun _ h => h))
  rw [hc]
  cases e : valOf f.cs (win bs a n) <;> rw [e] at hR <;> rw [hR.1, hR.2]

/-- **`SetStrptr(row, s, dflt)`**: the field holds the value of the first
constant named by the span, or `dflt` when none is. -/
theorem setStrptr_spec (hv : f.Valid) (hlk : lookupFun p (f.fn "SetStrptr") = .ok (setStrptrDef f))
    (hlkM : lookupFun p (f.fn "SetStrptrMaybe") = .ok (setStrptrMaybeDef f))
    (hlkE : lookupFun p (f.fn "SetEnum") = .ok (setEnumDef f))
    {m : Mem} {o : Path} {w0 : Value} (hw : rdP m o f.fld = some w0)
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) (dflt : Value) (d : Nat) :
    callAt p (d + 1) m (f.fn "SetStrptr") [.ptr o, .span P a n, dflt] =
      .ok (wrP m o f.fld (match valOf f.cs (win bs a n) with
        | some k => enc f.ty k
        | none => dflt), none) := by
  let loc : Env := [("row", .ptr o), ("s", .span P a n), ("dflt", dflt), ("_ok", .bool false)]
  have hM := setStrptrMaybe_spec f hv hlkM hw hB hin hn d
  obtain ⟨m', hc, hm'⟩ := callAt_none (d := d + 1) (P := fun m' => m' = wrP m o f.fld (match valOf f.cs (win bs a n) with
      | some k => enc f.ty k
      | none => dflt)) (args := [.ptr o, .span P a n, dflt]) (fr := loc) hlk rfl rfl (by
    cases e : valOf f.cs (win bs a n) with
    | some k =>
      rw [e] at hM
      refine ex_call_to (x := "_ok") rfl (args2 (ev_var rfl) (ev_var rfl)) hM ?_
      refine ex_when (ev_lnot (ev_var rfl)) ?_
      exact ex_nil ⟨rfl, rfl⟩
    | none =>
      rw [e] at hM
      refine ex_call_to (x := "_ok") rfl (args2 (ev_var rfl) (ev_var rfl)) hM ?_
      refine ex_when (ev_lnot (ev_var rfl)) ?_
      simp only [Bool.not_false, if_true, List.cons_append, List.nil_append]
      exact ex_call (args2 (ev_var rfl) (ev_var rfl)) (setEnum_spec f hlkE hw dflt d) (ex_nil ⟨rfl, rfl⟩))
  rw [hc, hm']

/-! ## `ReadStrptrMaybe` -/

theorem castv_enc (hv : f.Valid) {v : UInt64} (hle : v.toNat ≤ f.lim) : castv f.ty v = enc f.ty v.toNat := by
  rcases hv.1 with h | h | h <;> rw [h]
  · rfl
  · rfl
  · simp only [castv, enc, Nat.toUInt64, UInt64.ofNat_toNat]

theorem lim_lt (hv : f.Valid) : f.lim < 2 ^ 64 := by
  rcases bits_pos f hv with h | h | h <;> simp [Fc.lim, h]

theorem filter_some {r : Option UInt64} {P : UInt64 → Bool} {v : UInt64} (h : r.filter P = some v) :
    P v = true := by
  cases r with
  | none => cases h
  | some u =>
    simp only [Option.filter] at h
    split at h
    · cases h; assumption
    · cases h

theorem filt_eq (hv : f.Valid) (r : Option UInt64) :
    r.filter (fun v => (if f.ty == .u64 then none else some f.lim).all (v.toNat ≤ ·)) =
      r.filter (fun v => v.toNat ≤ f.lim) := by
  cases r with
  | none => rfl
  | some v =>
    by_cases h : f.ty = .u64
    · have hl : f.lim = 2 ^ 64 - 1 := by simp [Fc.lim, Fc.bits, h, Dmmeta.bitfldBits]
      have := UInt64.toNat_lt v
      simp only [Option.filter, h, beq_self_eq_true, if_true, Option.all_none, hl]
      rw [if_pos (by simp; omega)]
    · simp only [Option.filter, beq_iff_eq, h, if_false, Option.all_some]

/-- **`ReadStrptrMaybe(row, s)`**: a constant's name (`SetStrptrMaybe`), else
a number in decimal within the field's width (`readM`); `true` with the field
holding it, or `false` with memory unchanged. -/
theorem readStrptrMaybe_spec (hv : f.Valid)
    (hok : lookupFun p "span_parse_u64_ok" = .ok parseU64OkDef)
    (hval : lookupFun p "span_parse_u64" = .ok parseU64Def)
    (hlk : lookupFun p (fieldReadName f.owner f.asFld) = .ok (readStrptrMaybeDef f))
    (hlkM : lookupFun p (f.fn "SetStrptrMaybe") = .ok (setStrptrMaybeDef f))
    {m : Mem} {o : Path} {w0 : Value} (hw : rdP m o f.fld = some w0)
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 4294967296) (d : Nat) :
    callAt p (d + 1) m (fieldReadName f.owner f.asFld) [.ptr o, .span P a n] =
      .ok (match readM f (win bs a n) with
        | some k => (wrP m o f.fld (enc f.ty k), some (.bool true))
        | none => (m, some (.bool false))) := by
  have hM := setStrptrMaybe_spec f hv hlkM hw hB hin hn d
  obtain ⟨m', r, hc, hR⟩ := callAt_ex (d := d + 1) (R := fun m' r => match readM f (win bs a n) with
      | some k => m' = wrP m o f.fld (enc f.ty k) ∧ r = some (.bool true)
      | none => m' = m ∧ r = some (.bool false)) (args := [.ptr o, .span P a n])
      (fr := nFrame o (.span P a n) (.bool false) (.u64 0)) hlk rfl rfl (by
    cases e : valOf f.cs (win bs a n) with
    | some k =>
      rw [e] at hM
      have hr : readM f (win bs a n) = some k := by simp [readM, e]
      refine ex_call_to (x := "_ok") rfl (args2 (ev_var rfl) (ev_var rfl)) hM ?_
      refine ex_when (ev_var rfl) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      refine ex_ret (x_ret_some (ev_var rfl)) ?_
      simp only [hr]; exact ⟨rfl, rfl⟩
    | none =>
      rw [e] at hM
      refine ex_call_to (x := "_ok") rfl (args2 (ev_var rfl) (ev_var rfl)) hM ?_
      refine ex_when (ev_var rfl) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      have hnb := numBody_ex (q := p) (d := d) (f := f.asFld) (okFn := "span_parse_u64_ok")
        (valFn := "span_parse_u64") (lim := if f.ty == .u64 then none else some f.lim) (t := f.ty) hv.1
        (fun l hl => by
          split at hl
          · cases hl
          · cases hl; exact lim_lt f hv)
        (Amcc.Gen.SpanLibMem.parseU64Ok_mspec hok hB hin hn) (Amcc.Gen.SpanLibMem.parseU64_mspec hval hB hin hn) hw
      refine ex_weaken hnb (fun σ out ⟨m'', h1, h2⟩ => ?_)
      have hr : readM f (win bs a n) = ((parseU64 (win bs a n)).filter (fun v => v.toNat ≤ f.lim)).map (·.toNat) := by
        simp [readM, e]
      rw [filt_eq f hv] at h2
      rw [hr]
      cases e2 : (parseU64 (win bs a n)).filter (fun v => v.toNat ≤ f.lim) with
      | none => rw [e2] at h2; exact ⟨h1.trans h2.1, h2.2⟩
      | some v =>
        rw [e2] at h2
        have hle : v.toNat ≤ f.lim := by
          have := filter_some e2; simpa using this
        refine ⟨h1.trans (h2.1.trans ?_), h2.2⟩
        show wrP m o f.fld (castv f.ty v) = _
        rw [castv_enc f hv hle])
  rw [hc]
  cases e : readM f (win bs a n) <;> rw [e] at hR <;> rw [hR.1, hR.2]

/-! ## `ToCstr`, `Print` -/

theorem nameOf_cons (c : List UInt8 × Nat) (cs : List (List UInt8 × Nat)) (v : Nat) :
    nameOf (c :: cs) v = if c.2 = v then some c.1 else nameOf cs v := by
  unfold nameOf
  by_cases h : c.2 = v
  · simp [h]
  · simp [h]

theorem nameOf_mem {cs : List (List UInt8 × Nat)} {v : Nat} {w : List UInt8} (h : nameOf cs v = some w) :
    ∃ c ∈ cs, c.1 = w := by
  induction cs with
  | nil => simp [nameOf] at h
  | cons x cs ih =>
    rw [nameOf_cons] at h
    split at h
    · cases h; exact ⟨x, List.mem_cons_self .., rfl⟩
    · obtain ⟨c, hc, e⟩ := ih h; exact ⟨c, List.mem_cons_of_mem _ hc, e⟩

theorem wr_take {bs : List UInt8} {pos : Nat} (h : pos ≤ bs.length) (w : List UInt8) :
    wr bs 0 (bs.take pos ++ w) = wr bs pos w := by
  simp only [wr, List.take_zero, List.nil_append, List.length_append, List.length_take, Nat.min_eq_left h,
    Nat.zero_add, List.append_assoc]

theorem wr_take_nil {bs : List UInt8} {pos : Nat} (h : pos ≤ bs.length) : wr bs 0 (bs.take pos) = bs := by
  have := wr_take h []
  rw [List.append_nil] at this
  rw [this, wr_nil]

/-- The frame of `ToCstr` and `Print` after `_p = pos`. -/
def tFrame (o Q : Path) (pv : Value) : Env := [("row", .ptr o), ("out", .ptr Q), ("pos", pv), ("_p", pv)]

/-- The name arms, from any tail of the constants. -/
theorem nameArms_ex (hv : f.Valid) {c : Cl} {m : Mem} {o : Path} {v : Nat} (hvl : v < 2 ^ f.bits)
    (hw : rdP m o f.fld = some (enc f.ty v)) {Q : Path} {bs : List UInt8}
    (hQ : readMem m Q = some (.arr (bs.map .u8))) (hb : bs.length < 4294967296) {pos : Nat} :
    ∀ cs, (∀ x ∈ cs, x ∈ f.cs) → pos + ((nameOf cs v).getD []).length ≤ bs.length →
      Ex p c (cs.map (nameArm f) ++ [ret (rv "pos")]) (m.toStore (tFrame o Q (.u32 (UInt32.ofNat pos))))
        (fun σ out => outV out = some (.u32 (UInt32.ofNat (pos + ((nameOf cs v).getD []).length))) ∧
          readMem σ.toMem Q = some (.arr ((wr bs pos ((nameOf cs v).getD [])).map .u8)) ∧
          PWrites (· = Q) m σ.toMem ∧ (nameOf cs v = none → σ.toMem = m)) := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    refine ex_ret (x_ret_some (ev_var rfl)) ⟨by simp [nameOf, outV], ?_, PWrites.refl _ _, fun _ => rfl⟩
    simp only [nameOf, List.find?_nil, Option.map_none, Option.getD_none, wr_nil]; exact hQ
  | cons x cs ih =>
    intro hsub hpos
    have hx := hv.2 x (hsub x (List.mem_cons_self ..))
    have hc : evalExpr (m.toStore (tFrame o Q (.u32 (UInt32.ofNat pos)))) (eq (.rd f.fL) (litOf f.ty x.2)) =
        .ok (.bool (v == x.2)) :=
      ev_bin_ok (by decide) (by decide) (ev_pq rfl hw) (ev_litOf _ _) (enc_eq f hv hvl hx.2.2)
    simp only [List.map_cons, List.cons_append]
    refine ex_when hc ?_
    rw [nameOf_cons] at hpos ⊢
    by_cases e : x.2 = v
    · subst e
      simp only [beq_self_eq_true, if_true, Option.getD_some] at hpos ⊢
      rw [List.append_assoc]
      have hle : pos ≤ bs.length := by omega
      refine putBytes_ex (q := p) hb x.1 (bs.take pos) m _ rfl
        (by rw [List.length_take_of_le hle]; rfl) (by rw [wr_take_nil hle]; exact hQ)
        (by rw [List.length_take_of_le hle]; exact hpos) ?_
      intro m' loc' h1 h2 _ h4
      refine ex_ret (x_ret_some (ev_var h4)) ⟨?_, ?_, h2, fun h => by cases h⟩
      · simp only [List.length_append, List.length_take_of_le hle]; rfl
      · rw [← wr_take hle]; exact h1
    · have e' : (v == x.2) = false := by simp; exact fun h => e h.symm
      simp only [e', e, Bool.false_eq_true, if_false, List.nil_append] at hpos ⊢
      exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hpos

/-- **`ToCstr(row, out, pos)`**, the field holding `v`: the first name of `v`
written into the line at `Q` from `pos`, and the position after it returned;
when `v` has no name, `pos`, memory unchanged. Only the line is written. -/
theorem toCstr_spec (hv : f.Valid) (hlk : lookupFun p (f.fn "ToCstr") = .ok (toCstrDef f))
    {m : Mem} {o : Path} {v : Nat} (hvl : v < 2 ^ f.bits) (hw : rdP m o f.fld = some (enc f.ty v))
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hb : bs.length < 4294967296)
    {pos : Nat} (hpos : pos + ((nameOf f.cs v).getD []).length ≤ bs.length) (d : Nat) :
    ∃ m', callAt p d m (f.fn "ToCstr") [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos)] =
        .ok (m', some (.u32 (UInt32.ofNat (pos + ((nameOf f.cs v).getD []).length)))) ∧
      readMem m' Q = some (.arr ((wr bs pos ((nameOf f.cs v).getD [])).map .u8)) ∧
      PWrites (· = Q) m m' ∧ (nameOf f.cs v = none → m' = m) := by
  obtain ⟨m', r, hc, h1, h2, h3, h4⟩ := callAt_ex (d := d) (R := fun m' r =>
      r = some (.u32 (UInt32.ofNat (pos + ((nameOf f.cs v).getD []).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos ((nameOf f.cs v).getD [])).map .u8)) ∧
      PWrites (· = Q) m m' ∧ (nameOf f.cs v = none → m' = m))
    (args := [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos)])
    (fr := [("row", .ptr o), ("out", .ptr Q), ("pos", .u32 (UInt32.ofNat pos)), ("_p", .u32 0)]) hlk rfl rfl
    (ex_cons (x_set_var rfl (ev_var rfl)) (nameArms_ex f hv hvl hw hQ hb f.cs (fun _ h => h) hpos))
  exact ⟨m', by rw [hc, h1], h2, h3, h4⟩

theorem ev_asU64 (hv : f.Valid) {m : Mem} {loc : Env} {o : Path} {v : Nat} (hvl : v < 2 ^ f.bits)
    (hrow : loc.get? "row" = some (.ptr o)) (hw : rdP m o f.fld = some (enc f.ty v)) :
    evalExpr (m.toStore loc) f.asU64 = .ok (.u64 (UInt64.ofNat v)) := by
  rcases hv.1 with h | h | h <;> simp only [Fc.bits, h, Dmmeta.bitfldBits] at hvl <;>
    simp only [Fc.asU64, h] at hw ⊢
  · rw [if_neg (by decide)]
    refine me_cast (ev_pq hrow hw) ?_
    simp only [enc, evalCast]
    congr 2; apply UInt64.toNat_inj.mp; simp [Nat.toUInt8]; omega
  · rw [if_neg (by decide)]
    refine me_cast (ev_pq hrow hw) ?_
    simp only [enc, evalCast]
    congr 2; apply UInt64.toNat_inj.mp; simp [Nat.toUInt32]; omega
  · rw [if_pos (by decide)]
    exact ev_pq hrow hw

/-- **`Print(row, out, pos)`**, the field holding `v`: `printM` (the first
name of `v`, else `v` in decimal) written into the line at `Q` from `pos`,
and the position after it returned. Only the line is written. -/
theorem print_spec (hv : f.Valid) (hlk : lookupFun p (f.fn "Print") = .ok (printDef f))
    (hlkT : lookupFun p (f.fn "ToCstr") = .ok (toCstrDef f))
    (hU : lookupFun p "ssim_put_u64" = .ok putU64Def)
    {m : Mem} {o : Path} {v : Nat} (hvl : v < 2 ^ f.bits) (hw : rdP m o f.fld = some (enc f.ty v))
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hb : bs.length < 4294967296)
    {pos : Nat} (hpos : pos + (printM f.cs v).length ≤ bs.length) (d : Nat) :
    ∃ m', callAt p (d + 1) m (f.fn "Print") [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos)] =
        .ok (m', some (.u32 (UInt32.ofNat (pos + (printM f.cs v).length)))) ∧
      readMem m' Q = some (.arr ((wr bs pos (printM f.cs v)).map .u8)) ∧ PWrites (· = Q) m m' := by
  have hv64 : v < 2 ^ 64 := by rcases bits_pos f hv with h | h | h <;> rw [h] at hvl <;> omega
  have hvn : (UInt64.ofNat v).toNat = v := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hv64
  let fr : Env := [("row", .ptr o), ("out", .ptr Q), ("pos", .u32 (UInt32.ofNat pos)), ("_p", .u32 0)]
  have hpos' : pos + ((nameOf f.cs v).getD []).length ≤ bs.length := by
    cases e : nameOf f.cs v with
    | none => simp; omega
    | some w => simp only [printM, e, Option.getD_some] at hpos; simpa using hpos
  obtain ⟨m1, hc1, hQ1, hW1, hm1⟩ := toCstr_spec f hv hlkT hvl hw hQ hb hpos' d
  obtain ⟨m', r, hc, h1, h2, h3⟩ := callAt_ex (d := d + 1) (R := fun m' r =>
      r = some (.u32 (UInt32.ofNat (pos + (printM f.cs v).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos (printM f.cs v)).map .u8)) ∧ PWrites (· = Q) m m')
    (args := [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos)]) (fr := fr) hlk rfl rfl (by
    cases e : nameOf f.cs v with
    | some w =>
      rw [e] at hc1
      simp only [Option.getD_some] at hc1
      refine ex_call_to (x := "_p") rfl (args3 (ev_var rfl) (ev_var rfl) (ev_var rfl)) hc1 ?_
      obtain ⟨c, hcm, hcw⟩ := nameOf_mem e
      have hne := (hv.2 c hcm).1
      rw [hcw] at hne
      have hpm : printM f.cs v = w := by simp [printM, e]
      have hp2 : pos + w.length ≤ bs.length := by have := hpos'; rw [e] at this; simpa using this
      have hwl : 0 < w.length := List.length_pos_iff.mpr hne
      rw [e] at hQ1
      simp only [Option.getD_some] at hQ1 ⊢
      have hcnd : evalExpr (m1.toStore (fr.set "_p" (.u32 (UInt32.ofNat (pos + w.length)))))
          (eq (rv "_p") (rv "pos")) = .ok (.bool false) := by
        refine ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) ?_
        simp only [evalBin]
        congr 2
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (show pos + w.length < 4294967296 by omega),
          UInt32.toNat_ofNat_of_lt' (show pos < 4294967296 by omega)] at this
        omega
      refine ex_when hcnd ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_ret (x_ret_some (ev_var rfl)) ⟨by rw [hpm]; rfl, by rw [hpm]; exact hQ1, hW1⟩
    | none =>
      have hm := hm1 e
      rw [hm] at hc1
      have hpm : printM f.cs v = decStr v := by simp [printM, e]
      refine ex_call_to (x := "_p") rfl (args3 (ev_var rfl) (ev_var rfl) (ev_var rfl)) hc1 ?_
      simp only [e, Option.getD_none, List.length_nil, Nat.add_zero]
      have hcnd : evalExpr (m.toStore (fr.set "_p" (.u32 (UInt32.ofNat pos))))
          (eq (rv "_p") (rv "pos")) = .ok (.bool true) :=
        ev_bin_ok (by decide) (by decide) (ev_var rfl) (ev_var rfl) (by simp [evalBin])
      refine ex_when hcnd ?_
      simp only [if_true, List.cons_append, List.nil_append]
      obtain ⟨m2, hc2, hQ2, hW2⟩ := putU64_spec (q := p) (d := d) hU hQ (pos := pos) (v := UInt64.ofNat v)
        (by rw [hvn, ← hpm]; exact hpos) hb
      rw [hvn] at hc2 hQ2
      refine ex_call_to (x := "_p") rfl (args3 (ev_var rfl) (ev_var rfl) (ev_asU64 f hv hvl rfl hw)) hc2 ?_
      refine ex_ret (x_ret_some (ev_var rfl)) ⟨by rw [hpm]; rfl, by rw [hpm]; exact hQ2, hW2⟩)
  exact ⟨m', by rw [hc, h1], h2, h3⟩

end Amcc.Gen.Fconst
