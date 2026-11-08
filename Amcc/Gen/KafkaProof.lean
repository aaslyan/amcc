import Amcc.Gen.Kafka
import Amcc.Gen.SsimPrint
import Amcc.Gen.MsgsProof

/-!
# The Kafka codec's call specifications, and the round trip (card `t6c`)

The row at `o` holds the values `r` of the ctype's wire fields (`KRep`, one
per field of `k.fs`). The model:

* `be w x`: `x` as `w` bytes, most significant first; `foldBE` reads them
  back (`foldBE_be`);
* `encM v ps`: the version-`v` encoding, the bytes of every field the version
  has, in order; `decM v ps bs`: the values read back from `bs`, a field the
  version does not have keeping its value;
* `decM_encM`: **the round trip**: decoding an encoding (followed by any
  bytes) gives back the values; `decM_encM2` into a row that held others
  (`mix`).

Call specifications: `encode_spec` (the encoding written into the line from
`pos`, the position after it returned; nothing written and `pos` returned
when the version is not valid or the bytes do not fit) and `decode_spec`
(`false`, nothing written, when the version is not valid or the span is
shorter than the encoding; else `true` and the row holds `decM`). The
memory-level round trip, `roundtrip`, composes them: what `Encode` writes,
`Decode` reads back.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Kafka

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.SsimLib (wr lineLen)
open Amcc.Gen.SpanLib (win)
open Amcc.Gen.Msgs (ev_lit64)
open Amcc.View (byteAt)

/-! ## The model -/

/-- A field's value in memory. -/
def kv : ScalarTy → Nat → Value
  | .u8, n => .u8 n.toUInt8
  | .u32, n => .u32 n.toUInt32
  | .u64, n => .u64 n.toUInt64
  | .bool, n => .bool (n != 0)

/-- The values a field holds: `0`/`1` for a `bool`. -/
def lim : ScalarTy → Nat
  | .u8 => 256 | .u32 => 2 ^ 32 | .u64 => 2 ^ 64 | .bool => 2

/-- `x` as `w` bytes, most significant first. -/
def be (w x : Nat) : List UInt8 := (List.range w).reverse.map (fun j => UInt8.ofNat (x / 256 ^ j))

/-- Bytes read big-endian. -/
def foldBE (bs : List UInt8) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- A field's value from its bytes: a `bool` is whether they are not zero. -/
def fromBE (t : ScalarTy) (bs : List UInt8) : Nat :=
  match t with
  | .bool => if foldBE bs = 0 then 0 else 1
  | _ => foldBE bs

/-- The version-`v` encoding of the fields and values `ps`. -/
def encM (v : Nat) (ps : List (Kf × Nat)) : List UInt8 :=
  ps.flatMap (fun p => if inV p.1.lo p.1.hi v then be (wd p.1.ty) p.2 else [])

/-- Its length, from the fields alone. -/
def encLen (v : Nat) (fs : List Kf) : Nat :=
  (fs.map (fun f => if inV f.lo f.hi v then wd f.ty else 0)).sum

/-- The values read back from `bs`; a field the version does not have keeps
its value. -/
def decM (v : Nat) : List (Kf × Nat) → List UInt8 → List Nat
  | [], _ => []
  | (f, x) :: ps, bs =>
    if inV f.lo f.hi v then fromBE f.ty (bs.take (wd f.ty)) :: decM v ps (bs.drop (wd f.ty))
    else x :: decM v ps bs

/-- **The row at `o` holds the values**: each field its value, within its
type. -/
def KRep (m : Mem) (o : Path) (ps : List (Kf × Nat)) : Prop :=
  ∀ p ∈ ps, rdP m o p.1.c = some (kv p.1.ty p.2) ∧ p.2 < lim p.1.ty

/-! ## The round trip, on the model -/

theorem be_length (w x : Nat) : (be w x).length = w := by simp [be]

theorem be_succ (w x : Nat) : be (w + 1) x = UInt8.ofNat (x / 256 ^ w) :: be w x := by
  simp [be, List.range_succ]

theorem foldl_be (w x a : Nat) :
    (be w x).foldl (fun a b => a * 256 + b.toNat) a = a * 256 ^ w + x % 256 ^ w := by
  induction w generalizing a with
  | zero => simp [be, Nat.mod_one]
  | succ w ih =>
    rw [be_succ, List.foldl_cons, ih, UInt8.toNat_ofNat']
    have key : x % 256 ^ (w + 1) = x % 256 ^ w + 256 ^ w * (x / 256 ^ w % 256) := by
      rw [Nat.pow_succ]; exact Nat.mod_mul
    have hp : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ ..
    have h8 : (2 : Nat) ^ 8 = 256 := rfl
    rw [key, hp, h8]
    generalize 256 ^ w = P
    generalize x / P % 256 = B
    generalize x % P = R
    have : (a * 256 + B) * P = a * (P * 256) + P * B := by
      rw [Nat.add_mul, Nat.mul_comm B P, Nat.mul_assoc, Nat.mul_comm 256 P]
    omega

theorem foldBE_be {w x : Nat} (h : x < 256 ^ w) : foldBE (be w x) = x := by
  simp only [foldBE, foldl_be, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem lim_le (t : ScalarTy) : lim t ≤ 256 ^ wd t := by cases t <;> decide

theorem fromBE_be {t : ScalarTy} {x : Nat} (h : x < lim t) : fromBE t (be (wd t) x) = x := by
  have hb := foldBE_be (Nat.lt_of_lt_of_le h (lim_le t))
  cases t <;> simp only [fromBE, hb]
  simp only [lim] at h
  split <;> omega

theorem encLen_eq (v : Nat) (ps : List (Kf × Nat)) : (encM v ps).length = encLen v (ps.map Prod.fst) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [encM, List.flatMap_cons, List.length_append, encLen, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> simp [be_length]

/-- **The round trip**: decoding an encoding, followed by any bytes, gives
back the values. -/
theorem decM_encM (v : Nat) (ps : List (Kf × Nat)) (hps : ∀ p ∈ ps, p.2 < lim p.1.ty) (rest : List UInt8) :
    decM v ps (encM v ps ++ rest) = ps.map Prod.snd := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨f, x⟩ := p
    have hx := hps (f, x) (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    simp only [encM, List.flatMap_cons] at ih' ⊢
    simp only [decM, List.map_cons]
    by_cases hv : inV f.lo f.hi v = true
    · simp only [hv, if_true, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [be_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [be_length]; exact Nat.le_refl _),
        List.drop_append_of_le_length (by rw [be_length]; exact Nat.le_refl _), List.drop_of_length_le (by rw [be_length]; exact Nat.le_refl _),
        List.nil_append, fromBE_be hx, ih']
    · simp only [hv, Bool.false_eq_true, if_false, List.nil_append, ih']

/-! ## Expressions -/

/-- Locals that agree except at `xs`. -/
def Agree (xs : List Ident) (loc loc' : Env) : Prop := ∀ y, y ∉ xs → loc'.get? y = loc.get? y

theorem Agree.refl (xs : List Ident) (loc : Env) : Agree xs loc loc := fun _ _ => rfl

theorem Agree.trans {xs : List Ident} {a b c : Env} (h1 : Agree xs a b) (h2 : Agree xs b c) : Agree xs a c :=
  fun y hy => (h2 y hy).trans (h1 y hy)

theorem Agree.set {xs : List Ident} (loc : Env) {x : Ident} (hx : x ∈ xs) (v : Value) : Agree xs loc (loc.set x v) :=
  fun y hy => Env.get?_set_ne loc (fun e => hy (by rw [e]; exact hx)) v

theorem u32_add_ofNat {a b : Nat} (h : a + b < 2 ^ 32) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem u32_le_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UInt32.ofNat a ≤ UInt32.ofNat b) = (a ≤ b) := by
  apply propext
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem u32_lt_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (UInt32.ofNat a < UInt32.ofNat b) = (a < b) := by
  apply propext
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ev_lit32 {m : Mem} {loc : Env} (a : Nat) : ME m loc (u32l a) (.u32 (UInt32.ofNat a)) := rfl

theorem ev_le32 {m : Mem} {loc : Env} {x y : Expr} {a b : Nat} (hx : ME m loc x (.u32 (UInt32.ofNat a)))
    (hy : ME m loc y (.u32 (UInt32.ofNat b))) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ME m loc (le x y) (.bool (decide (a ≤ b))) := by
  refine me_bin (by decide) (by decide) hx hy ?_
  simp only [evalBin, u32_le_ofNat ha hb]

theorem ev_lt32 {m : Mem} {loc : Env} {x y : Expr} {a b : Nat} (hx : ME m loc x (.u32 (UInt32.ofNat a)))
    (hy : ME m loc y (.u32 (UInt32.ofNat b))) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ME m loc (lt x y) (.bool (decide (a < b))) := by
  refine me_bin (by decide) (by decide) hx hy ?_
  simp only [evalBin, u32_lt_ofNat ha hb]

theorem ev_add32 {m : Mem} {loc : Env} {x y : Expr} {a b : Nat} (hx : ME m loc x (.u32 (UInt32.ofNat a)))
    (hy : ME m loc y (.u32 (UInt32.ofNat b))) (h : a + b < 2 ^ 32) :
    ME m loc (add x y) (.u32 (UInt32.ofNat (a + b))) := by
  refine me_bin (by decide) (by decide) hx hy ?_
  simp only [evalBin, u32_add_ofNat h]

/-- Versions that fit a `u32`. -/
def VOk (lo : Nat) (hi : Option Nat) : Prop := lo < 2 ^ 32 ∧ ∀ h, hi = some h → h < 2 ^ 32

/-- The version test is `inV`. -/
theorem ev_verE {m : Mem} {loc : Env} {v : Nat} (hx : loc.get? "version" = some (.u32 (UInt32.ofNat v)))
    (hv : v < 2 ^ 32) {lo : Nat} {hi : Option Nat} (hok : VOk lo hi) :
    ME m loc (verE lo hi) (.bool (inV lo hi v)) := by
  have hver : ME m loc (rv "version") (.u32 (UInt32.ofNat v)) := ev_var hx
  rcases lo with _ | lo <;> rcases hi with _ | h
  · simp only [verE, inV, Nat.zero_le, decide_true, Bool.and_self]; rfl
  · have := ev_le32 hver (ev_lit32 (m := m) (loc := loc) h) hv (hok.2 h rfl)
    simpa [verE, inV] using this
  · have := ev_le32 (ev_lit32 (m := m) (loc := loc) (lo + 1)) hver hok.1 hv
    simpa [verE, inV] using this
  · have := me_land (ev_le32 (ev_lit32 (m := m) (loc := loc) (lo + 1)) hver hok.1 hv)
      (ev_le32 hver (ev_lit32 (m := m) (loc := loc) h) hv (hok.2 h rfl))
    simpa [verE, inV] using this

/-! ## The encoding's length -/

theorem encLen_cons (v : Nat) (f : Kf) (fs : List Kf) :
    encLen v (f :: fs) = (if inV f.lo f.hi v then wd f.ty else 0) + encLen v fs := by
  simp [encLen]

theorem wd_le (t : ScalarTy) : wd t ≤ 8 := by cases t <;> decide

theorem encLen_le (v : Nat) (fs : List Kf) : encLen v fs ≤ 8 * fs.length := by
  induction fs with
  | nil => simp [encLen]
  | cons f fs ih =>
    rw [encLen_cons]
    have := wd_le f.ty
    simp only [List.length_cons]
    split <;> omega

/-- `sizeSS`: `_n` grows by the encoding's length. -/
theorem sizeSS_ex {q : Program} {c : Cl} {m : Mem} {v : Nat} (hv : v < 2 ^ 32)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (fs : List Kf) (n0 : Nat) (loc : Env), (∀ f ∈ fs, VOk f.lo f.hi) →
      loc.get? "version" = some (.u32 (UInt32.ofNat v)) →
      loc.get? "_n" = some (.u32 (UInt32.ofNat n0)) → n0 + encLen v fs < 2 ^ 32 →
      (∀ loc', Agree ["_n"] loc loc' → loc'.get? "_n" = some (.u32 (UInt32.ofNat (n0 + encLen v fs))) →
        Ex q c rest (m.toStore loc') Qp) →
      Ex q c (fs.map sizeS ++ rest) (m.toStore loc) Qp := by
  intro fs
  induction fs with
  | nil =>
    intro n0 loc _ _ hn _ k
    exact k loc (Agree.refl _ _) (by simpa [encLen] using hn)
  | cons f fs ih =>
    intro n0 loc hok hx hn hlt k
    rw [encLen_cons] at hlt k
    simp only [List.map_cons, List.cons_append, sizeS]
    refine ex_when (ev_verE hx hv (hok f (List.mem_cons_self ..))) ?_
    have hok' : ∀ g ∈ fs, VOk g.lo g.hi := fun g hg => hok g (List.mem_cons_of_mem _ hg)
    cases hin : inV f.lo f.hi v
    · simp only [hin, if_false, Bool.false_eq_true, List.nil_append] at hlt k ⊢
      exact ih n0 loc hok' hx hn (by omega) (fun loc' h1 h2 => k loc' h1 (by simpa using h2))
    · simp only [hin, if_true, List.cons_append, List.nil_append] at hlt k ⊢
      refine ex_cons (x_set_var hn (ev_add32 (ev_var hn) (ev_lit32 _) (by omega))) ?_
      refine ih (n0 + wd f.ty) _ hok' (by rw [Env.get?_set_ne _ (by decide)]; exact hx)
        (by rw [Env.get?_set_self, hn]; rfl) (by omega) (fun loc' h1 h2 => k loc'
          ((Agree.set loc (List.mem_singleton_self _) _).trans h1) (by rw [h2]; congr 3; omega))

/-! ## `Encode` -/

open Amcc.Gen.SsimPrint (x_set_didx readMem_wrM_self pwrites_wrM wr_length wr_snoc rdP_keepQ wr_nil)

/-- **Computed bytes into the line**: each `(e, b)` of `es`, `e` evaluating
to `b` wherever the line alone has changed, written at `_p`, which advances.
`putBytes_ex` with expressions, from any `pos`. -/
theorem putE_ex {q : Program} {c : Cl} {Q : Path} {bs : List UInt8} {pos : Nat} (hbl : bs.length < 4294967296)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} (m0 : Mem) (loc0 : Env) :
    ∀ (es : List (Expr × UInt8)) (acc : List UInt8) (m : Mem) (loc : Env),
      PWrites (· = Q) m0 m → Agree ["_p"] loc0 loc →
      loc.get? "out" = some (.ptr Q) →
      loc.get? "_p" = some (.u32 (UInt32.ofNat (pos + acc.length))) →
      readMem m Q = some (.arr ((wr bs pos acc).map .u8)) → pos + acc.length + es.length ≤ bs.length →
      (∀ e ∈ es, ∀ m' loc', PWrites (· = Q) m0 m' → Agree ["_p"] loc0 loc' → ME m' loc' e.1 (.u8 e.2)) →
      (∀ m' loc', readMem m' Q = some (.arr ((wr bs pos (acc ++ es.map Prod.snd)).map .u8)) →
        PWrites (· = Q) m0 m' → Agree ["_p"] loc0 loc' →
        loc'.get? "_p" = some (.u32 (UInt32.ofNat (pos + (acc ++ es.map Prod.snd).length))) →
        Ex q c rest (m'.toStore loc') Qp) →
      Ex q c (es.flatMap (fun e => putB e.1) ++ rest) (m.toStore loc) Qp := by
  intro es
  induction es with
  | nil =>
    intro acc m loc hW hA hout hp hQ _ _ k
    simp only [List.flatMap_nil, List.nil_append]
    exact k m loc (by simpa using hQ) hW hA (by simpa using hp)
  | cons e es ih =>
    intro acc m loc hW hA hout hp hQ hlen hev k
    simp only [List.flatMap_cons, putB, List.cons_append, List.nil_append] at ih ⊢
    have ha32 : (UInt32.ofNat (pos + acc.length)).toNat = pos + acc.length :=
      UInt32.toNat_ofNat_of_lt' (show pos + acc.length < 4294967296 by simp at hlen; omega)
    have hlt : pos + acc.length < bs.length := by simp at hlen; omega
    have he := hev e (List.mem_cons_self ..) m loc hW hA
    have hk : (UInt32.ofNat (pos + acc.length)).toNat < ((wr bs pos acc).map Value.u8).length := by
      rw [ha32, List.length_map, wr_length (by omega)]; omega
    refine ex_cons (x_set_didx (x := "out") (i := "_p") hout hQ hp hk he) ?_
    refine ex_cons (x_set_var hp (me_bin (o := .add) (by decide) (by decide) (ev_var hp) rfl rfl)) ?_
    rw [Amcc.Gen.SsimPrint.u32_succ (by simp at hlen; omega)]
    have hset : ((wr bs pos acc).map Value.u8).set (UInt32.ofNat (pos + acc.length)).toNat (.u8 e.2)
        = (wr bs pos (acc ++ [e.2])).map Value.u8 := by
      rw [ha32, ← List.map_set, wr_snoc hlt]
    rw [hset]
    have hQ1 := readMem_wrM_self hQ (.arr ((wr bs pos (acc ++ [e.2])).map Value.u8))
    have hW1 : PWrites (· = Q) m0 (Amcc.Gen.SsimPrint.wrM m Q (.arr ((wr bs pos (acc ++ [e.2])).map Value.u8))) :=
      pwrites_wrM hW rfl _
    have hA1 : Agree ["_p"] loc0 (loc.set "_p" (.u32 (UInt32.ofNat (pos + acc.length + 1)))) :=
      hA.trans (Agree.set loc (List.mem_singleton_self _) _)
    exact ih (acc ++ [e.2]) _ _ hW1 hA1 (by rw [Env.get?_set_ne _ (by decide)]; exact hout)
      (by rw [Env.get?_set_self, hp]; simp only [Option.map_some, List.length_append, List.length_singleton, Nat.add_assoc]) hQ1 (by simp at hlen ⊢; omega)
      (fun x hx => hev x (List.mem_cons_of_mem _ hx))
      (fun m' loc' h1 h2 h3 h4 => k m' loc' (by simpa using h1) h2 h3 (by simpa using h4))

theorem toUInt8_ofNat (x : Nat) : x.toUInt8 = UInt8.ofNat x := rfl

/-- Byte `j` of a field holding `x`. -/
theorem ev_byteE {m : Mem} {loc : Env} {o : Path} (hx : loc.get? "row" = some (.ptr o)) {f : Kf} {x : Nat}
    (hr : rdP m o f.c = some (kv f.ty x)) (hlim : x < lim f.ty) {j : Nat} (hj : j < wd f.ty) :
    ME m loc (byteE f j) (.u8 (UInt8.ofNat (x / 256 ^ j))) := by
  have hrd : ME m loc (rf "row" f.c) (kv f.ty x) := ev_pq hx hr
  unfold byteE
  cases ht : f.ty <;> rw [ht] at hrd hlim hj <;> simp only [wd] at hj
  · -- u8
    have : j = 0 := by omega
    subst this
    simpa [kv] using hrd
  · -- u32
    have hp : 256 ^ j ≤ 256 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 256 ^ j := Nat.pos_of_ne_zero (by simp)
    simp only [lim] at hlim
    have hne : (256 ^ j).toUInt32 ≠ 0 := by
      intro e; have := congrArg UInt32.toNat e
      simp only [Nat.toUInt32, UInt32.toNat_ofNat', UInt32.toNat_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hd : ME m loc (.bin .div (rf "row" f.c) (u32l (256 ^ j))) (.u32 (x.toUInt32 / (256 ^ j).toUInt32)) := by
      refine me_bin (by decide) (by decide) hrd rfl ?_
      simp only [kv, evalBin, evalDivMod, hne, if_false, if_true]
    refine me_cast hd ?_
    simp only [evalCast]
    congr 2
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_div, Nat.toUInt32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hlim, Nat.mod_eq_of_lt (by omega : 256 ^ j < 2 ^ 32)]
  · -- u64
    have hp : 256 ^ j ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 256 ^ j := Nat.pos_of_ne_zero (by simp)
    simp only [lim] at hlim
    have hne : (256 ^ j).toUInt64 ≠ 0 := by
      intro e; have := congrArg UInt64.toNat e
      simp only [Nat.toUInt64, UInt64.toNat_ofNat', UInt64.toNat_zero] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hd : ME m loc (.bin .div (rf "row" f.c) (u64l (256 ^ j))) (.u64 (x.toUInt64 / (256 ^ j).toUInt64)) := by
      refine me_bin (by decide) (by decide) hrd rfl ?_
      simp only [kv, evalBin, evalDivMod, hne, if_false, if_true]
    refine me_cast hd ?_
    simp only [evalCast]
    congr 2
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_div, Nat.toUInt64, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hlim, Nat.mod_eq_of_lt (by omega : 256 ^ j < 2 ^ 64)]
  · -- bool
    have : j = 0 := by omega
    subst this
    simp only [lim] at hlim
    refine me_cast hrd ?_
    simp only [kv, evalCast]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl

theorem encM_cons (v : Nat) (p : Kf × Nat) (ps : List (Kf × Nat)) :
    encM v (p :: ps) = (if inV p.1.lo p.1.hi v then be (wd p.1.ty) p.2 else []) ++ encM v ps := by
  simp [encM]

/-- The fields' bytes, written from `_p`. -/
theorem encFs_ex {q : Program} {c : Cl} {o Q : Path} {bs : List UInt8} {pos v : Nat}
    (hbl : bs.length < 4294967296) (hv : v < 2 ^ 32) (hap : o.overlaps Q = false)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} (m0 : Mem) (loc0 : Env)
    (hrow : loc0.get? "row" = some (.ptr o)) (hver : loc0.get? "version" = some (.u32 (UInt32.ofNat v)))
    (hout : loc0.get? "out" = some (.ptr Q)) :
    ∀ (ps : List (Kf × Nat)) (acc : List UInt8) (m : Mem) (loc : Env),
      (∀ p ∈ ps, VOk p.1.lo p.1.hi) → KRep m0 o ps →
      PWrites (· = Q) m0 m → Agree ["_p"] loc0 loc →
      loc.get? "_p" = some (.u32 (UInt32.ofNat (pos + acc.length))) →
      readMem m Q = some (.arr ((wr bs pos acc).map .u8)) →
      pos + acc.length + encLen v (ps.map Prod.fst) ≤ bs.length →
      (∀ m' loc', readMem m' Q = some (.arr ((wr bs pos (acc ++ encM v ps)).map .u8)) →
        PWrites (· = Q) m0 m' → Agree ["_p"] loc0 loc' →
        loc'.get? "_p" = some (.u32 (UInt32.ofNat (pos + (acc ++ encM v ps).length))) →
        Ex q c rest (m'.toStore loc') Qp) →
      Ex q c ((ps.map Prod.fst).map encF ++ rest) (m.toStore loc) Qp := by
  intro ps
  induction ps with
  | nil =>
    intro acc m loc _ _ hW hA hp hQ _ k
    simp only [List.map_nil, List.nil_append]
    exact k m loc (by simpa [encM] using hQ) hW hA (by simpa [encM] using hp)
  | cons p ps ih =>
    intro acc m loc hok hR hW hA hp hQ hlen k
    obtain ⟨f, x⟩ := p
    simp only [List.map_cons, List.cons_append, encF]
    simp only [List.map_cons, encLen_cons] at hlen
    have hok' : ∀ p ∈ ps, VOk p.1.lo p.1.hi := fun p hp => hok p (List.mem_cons_of_mem _ hp)
    have hR' : KRep m0 o ps := fun p hp => hR p (List.mem_cons_of_mem _ hp)
    have hfx := hR (f, x) (List.mem_cons_self ..)
    have hvl : loc.get? "version" = some (.u32 (UInt32.ofNat v)) := by rw [hA _ (by decide)]; exact hver
    refine ex_when (ev_verE hvl hv (hok (f, x) (List.mem_cons_self ..))) ?_
    cases hin : inV f.lo f.hi v
    · simp only [hin, if_false, Bool.false_eq_true, List.nil_append] at hlen ⊢
      refine ih acc m loc hok' hR' hW hA hp hQ (by omega) (fun m' loc' h1 h2 h3 h4 => k m' loc' ?_ h2 h3 ?_)
      · simpa [encM_cons, hin] using h1
      · simpa [encM_cons, hin] using h4
    · simp only [hin, if_true, List.append_assoc] at hlen ⊢
      let es : List (Expr × UInt8) := (List.range (wd f.ty)).reverse.map (fun j => (byteE f j, UInt8.ofNat (x / 256 ^ j)))
      have hes : (List.range (wd f.ty)).reverse.flatMap (fun j => putB (byteE f j)) = es.flatMap (fun e => putB e.1) := by
        simp only [es, List.flatMap_map]
      have hsnd : es.map Prod.snd = be (wd f.ty) x := by simp only [es, List.map_map]; rfl
      have hesl : es.length = wd f.ty := by simp [es]
      rw [hes]
      refine putE_ex hbl m0 loc0 es acc m loc hW hA (by rw [hA _ (by decide)]; exact hout) hp hQ (by omega)
        (fun e he m' loc' hW' hA' => ?_) (fun m1 loc1 hQ1 hW1 hA1 hp1 => ?_)
      · simp only [es, List.mem_map, List.mem_reverse, List.mem_range] at he
        obtain ⟨j, hj, rfl⟩ := he
        exact ev_byteE (by rw [hA' _ (by decide)]; exact hrow) (rdP_keepQ hW' hap hfx.1) hfx.2 hj
      · rw [hsnd] at hQ1 hp1
        refine ih (acc ++ be (wd f.ty) x) m1 loc1 hok' hR' hW1 hA1 hp1 hQ1
          (by simp only [List.length_append, be_length]; omega) (fun m' loc' h1 h2 h3 h4 => k m' loc' ?_ h2 h3 ?_)
        · simpa [encM_cons, hin] using h1
        · simpa [encM_cons, hin] using h4

theorem Kc.ok_facts {k : Kc} (h : k.Valid) :
    VOk k.lo k.hi ∧ (∀ f ∈ k.fs, VOk f.lo f.hi) ∧ (k.fs.map (·.c)).Nodup ∧ k.fs.length * 8 < 1024 := by
  simp only [Kc.Valid, Kc.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.all_eq_true_iff_get] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨h1, fun x hx => ?_⟩, fun f hf => ⟨(h3 f hf).1, fun x hx => ?_⟩, h4, h5⟩
  · rw [hx] at h2; exact h2 rfl
  · have := (h3 f hf).2; rw [hx] at this; exact this rfl

theorem ev_lt32' {m : Mem} {loc : Env} {x y : Expr} {a b : UInt32} (hx : ME m loc x (.u32 a))
    (hy : ME m loc y (.u32 b)) : ME m loc (lt x y) (.bool (decide (a < b))) :=
  me_bin (by decide) (by decide) hx hy rfl

/-- The fit test of `Encode`: `pos + n` past the line. -/
theorem ev_ovf {m : Mem} {loc : Env} {pos n : Nat} (hp : loc.get? "pos" = some (.u32 (UInt32.ofNat pos)))
    (hn : loc.get? "_n" = some (.u32 (UInt32.ofNat n))) (hpos : pos < 2 ^ 32) (hn32 : n < 2 ^ 32) :
    ME m loc (lor (lt (u32l lineLen) (rv "pos")) (lt (sub (u32l lineLen) (rv "pos")) (rv "_n")))
      (.bool (!decide (pos + n ≤ lineLen))) := by
  have h1 := ev_lt32 (ev_lit32 (m := m) (loc := loc) lineLen) (ev_var hp) (by decide) hpos
  have hs : ME m loc (sub (u32l lineLen) (rv "pos")) (.u32 (UInt32.ofNat lineLen - UInt32.ofNat pos)) :=
    me_bin (by decide) (by decide) (ev_lit32 _) (ev_var hp) rfl
  have h2 := ev_lt32' hs (ev_var hn)
  have := me_lor h1 h2
  have e : (decide (lineLen < pos) || decide (UInt32.ofNat lineLen - UInt32.ofNat pos < UInt32.ofNat n))
      = !decide (pos + n ≤ lineLen) := by
    by_cases hle : pos ≤ lineLen
    · have e : UInt32.ofNat lineLen - UInt32.ofNat pos = UInt32.ofNat (lineLen - pos) := by
        apply UInt32.toNat_inj.mp
        rw [u32_sub_toNat (by simp only [UInt32.toNat_ofNat', lineLen] at hle ⊢; omega)]
        simp only [UInt32.toNat_ofNat', lineLen] at hle ⊢; omega
      simp only [e, u32_lt_ofNat (by simp [lineLen]; omega : lineLen - pos < 2 ^ 32) hn32]
      simp only [lineLen] at hle ⊢
      by_cases h : pos + n ≤ 1024 <;> simp [h] <;> omega
    · simp only [lineLen] at hle ⊢
      have : (1024 < pos) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩
      simp [this]; omega
  rw [← e]; exact this

/-- `Encode` writes: the version is valid and the bytes fit the line from `pos`. -/
def encOk (k : Kc) (v pos : Nat) : Bool := inV k.lo k.hi v && decide (pos + encLen v k.fs ≤ lineLen)

theorem map_fst_zip {fs : List Kf} {r : List Nat} (hl : r.length = fs.length) : (fs.zip r).map Prod.fst = fs :=
  List.map_fst_zip (by omega)

/-- **`Encode(row, out, pos, version)`**: when the version is valid and the
encoding fits, `encM` written into the line at `Q` from `pos`, the position
after it returned; else nothing written and `pos` returned. Only `Q` is
written. -/
theorem encode_spec {p : Program} {k : Kc} (hv : k.Valid) (hlk : lookupFun p (k.fn "KafkaEncode") = .ok (encodeDef k))
    {m : Mem} {o : Path} {r : List Nat} (hl : r.length = k.fs.length) (hR : KRep m o (k.fs.zip r))
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hbl : bs.length = lineLen)
    (hap : o.overlaps Q = false) {pos ver : Nat} (hpos : pos < 2 ^ 32) (hver : ver < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p d m (k.fn "KafkaEncode") [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos), .u32 (UInt32.ofNat ver)]
        = .ok (m', some (.u32 (UInt32.ofNat (if encOk k ver pos then pos + (encM ver (k.fs.zip r)).length else pos)))) ∧
      readMem m' Q = some (.arr ((if encOk k ver pos then wr bs pos (encM ver (k.fs.zip r)) else bs).map .u8)) ∧
      PWrites (· = Q) m m' := by
  obtain ⟨hvk, hvf, -, hlen⟩ := Kc.ok_facts hv
  have hfst := map_fst_zip hl
  have hel : encLen ver k.fs ≤ 8 * k.fs.length := encLen_le ver k.fs
  let fr : Env := [("row", .ptr o), ("out", .ptr Q), ("pos", .u32 (UInt32.ofNat pos)), ("version", .u32 (UInt32.ofNat ver)),
    ("_n", .u32 0), ("_p", .u32 0)]
  obtain ⟨m', rv, hc, h1⟩ := callAt_ex (d := d) (m := m) (fr := fr)
    (args := [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos), .u32 (UInt32.ofNat ver)])
    (R := fun m' rv => rv = some (.u32 (UInt32.ofNat (if encOk k ver pos then pos + (encM ver (k.fs.zip r)).length else pos))) ∧
      readMem m' Q = some (.arr ((if encOk k ver pos then wr bs pos (encM ver (k.fs.zip r)) else bs).map .u8)) ∧
      PWrites (· = Q) m m') hlk rfl rfl (by
    simp only [List.cons_append, List.nil_append]
    refine ex_when (me_lnot (ev_verE (m := m) (loc := fr) rfl hver hvk)) ?_
    cases hin : inV k.lo k.hi ver
    · simp only [Bool.not_false, if_true, List.cons_append, List.nil_append]
      have : encOk k ver pos = false := by simp [encOk, hin]
      exact ex_ret (x_ret_some (ev_var rfl)) ⟨by simp [this, outV], by simpa [this] using hQ, PWrites.refl _ _⟩
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append, sizeSS, List.append_assoc,
        List.cons_append]
      refine sizeSS_ex hver k.fs 0 fr (fun f hf => hvf f hf) rfl rfl (by omega) (fun loc1 hA1 hn1 => ?_)
      simp only [Nat.zero_add] at hn1
      have hp1 : loc1.get? "pos" = some (.u32 (UInt32.ofNat pos)) := by rw [hA1 _ (by decide)]; rfl
      refine ex_when (ev_ovf hp1 hn1 hpos (by omega)) ?_
      by_cases hfit : pos + encLen ver k.fs ≤ lineLen
      · simp only [hfit, decide_true, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
        have hok : encOk k ver pos = true := by simp [encOk, hin, hfit]
        have hpl : loc1.get? "_p" = some (.u32 0) := by rw [hA1 _ (by decide)]; rfl
        refine ex_cons (x_set_var hpl (ev_var hp1)) ?_
        let loc0 := loc1.set "_p" (.u32 (UInt32.ofNat pos))
        have hrow : loc0.get? "row" = some (.ptr o) := by
          simp only [loc0]; rw [Env.get?_set_ne _ (by decide), hA1 _ (by decide)]; rfl
        have hvr : loc0.get? "version" = some (.u32 (UInt32.ofNat ver)) := by
          simp only [loc0]; rw [Env.get?_set_ne _ (by decide), hA1 _ (by decide)]; rfl
        have hout : loc0.get? "out" = some (.ptr Q) := by
          simp only [loc0]; rw [Env.get?_set_ne _ (by decide), hA1 _ (by decide)]; rfl
        have hp0 : loc0.get? "_p" = some (.u32 (UInt32.ofNat (pos + ([] : List UInt8).length))) := by
          simp only [loc0]; rw [Env.get?_set_self, hpl]; rfl
        have hfs := encFs_ex (q := p) (c := cl p d) (rest := [ret (rv "_p")])
          (Qp := fun σ o => (fun m' rv => rv = some (.u32 (UInt32.ofNat (if encOk k ver pos then pos + (encM ver (k.fs.zip r)).length else pos))) ∧
            readMem m' Q = some (.arr ((if encOk k ver pos then wr bs pos (encM ver (k.fs.zip r)) else bs).map .u8)) ∧
            PWrites (· = Q) m m') σ.toMem (outV o))
          (by rw [hbl]; decide) hver hap m loc0 hrow hvr hout (k.fs.zip r) [] m loc0
          (fun q hq => hvf q.1 (by rw [← hfst]; exact List.mem_map_of_mem hq)) hR (PWrites.refl _ _) (Agree.refl _ _) hp0
          (by rw [wr_nil]; exact hQ) (by rw [hfst, hbl]; simpa using hfit)
          (fun m2 loc2 hQ2 hW2 hA2 hp2 => ex_ret (x_ret_some (ev_var hp2))
            ⟨by simp [hok, outV], by simpa [hok, Mem.toStore_toMem] using hQ2, by simpa [Mem.toStore_toMem] using hW2⟩)
        rw [hfst] at hfs
        exact hfs
      · simp only [hfit, decide_false, Bool.not_false, if_true, List.cons_append, List.nil_append]
        have : encOk k ver pos = false := by simp [encOk, hfit]
        refine ex_ret (x_ret_some (ev_var hp1)) ⟨by simp [this, outV], by simpa [this] using hQ, PWrites.refl _ _⟩)
  exact ⟨m', by rw [hc, h1.1], h1.2⟩

/-! ## `Decode` -/

/-- The big-endian step. -/
abbrev bstep : Nat → UInt8 → Nat := fun a b => a * 256 + b.toNat

theorem foldl_lt : ∀ (L : List UInt8) (acc : Nat), L.foldl bstep acc < (acc + 1) * 256 ^ L.length
  | [], acc => by simp
  | b :: L, acc => by
    rw [List.foldl_cons, List.length_cons]
    show L.foldl bstep (acc * 256 + b.toNat) < _
    have ih := foldl_lt L (acc * 256 + b.toNat)
    have hb := b.toNat_lt
    have h1 : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by rw [Nat.add_mul]; omega
    have h2 := Nat.mul_le_mul_right (256 ^ L.length) h1
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ L.length) 256, ← Nat.mul_assoc]
    omega

theorem u64_toNat_lt (x : UInt8) : x.toNat < 256 := x.toNat_lt

/-- `_w = _w * 256 + s.p[_i]; _i = _i + 1;`, `xs.length` times. -/
theorem getBs_ex {q : Program} {c : Cl} {m : Mem} {P : Path} {bs : List UInt8} {a n : Nat}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : a + n ≤ bs.length) (hn : n < 2 ^ 32)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (xs : List Nat) (acc i : Nat) (loc : Env), loc.get? "s" = some (.span P a n) →
      loc.get? "_w" = some (.u64 (UInt64.ofNat acc)) → loc.get? "_i" = some (.u32 (UInt32.ofNat i)) →
      i + xs.length ≤ n → (acc + 1) * 256 ^ xs.length ≤ 2 ^ 64 →
      (∀ loc', Agree ["_w", "_i"] loc loc' →
        loc'.get? "_w" = some (.u64 (UInt64.ofNat ((win bs (a + i) xs.length).foldl bstep acc))) →
        loc'.get? "_i" = some (.u32 (UInt32.ofNat (i + xs.length))) → Ex q c rest (m.toStore loc') Qp) →
      Ex q c (xs.flatMap (fun _ => getB) ++ rest) (m.toStore loc) Qp := by
  intro xs
  induction xs with
  | nil =>
    intro acc i loc _ hw hi _ _ k
    refine k loc (Agree.refl _ _) ?_ (by simpa using hi)
    simp [win, hw]
  | cons x xs ih =>
    intro acc i loc hs hw hi hle hbd k
    simp only [List.flatMap_cons, getB, List.cons_append, List.nil_append, List.length_cons] at hle hbd ⊢
    have hpow : 1 ≤ 256 ^ xs.length := Nat.one_le_pow _ _ (by decide)
    have hacc : (acc + 1) * 256 ≤ 2 ^ 64 := by
      have : (acc + 1) * 256 * 1 ≤ (acc + 1) * 256 * 256 ^ xs.length := Nat.mul_le_mul_left _ hpow
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ xs.length) 256, ← Nat.mul_assoc] at hbd
      omega
    have hi32 : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hat := me_spanAt (m := m) (loc := loc) (ev_var hs) (ev_var hi) hB hin (by rw [hi32]; omega)
    rw [hi32] at hat
    have hb := (byteAt bs (a + i)).toNat_lt
    have hcast : ME m loc (.cast .u64 (.spanAt (rv "s") (rv "_i"))) (.u64 (UInt64.ofNat (byteAt bs (a + i)).toNat)) :=
      me_cast hat (by
        simp only [evalCast]; congr 2; apply UInt64.toNat_inj.mp
        rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat']; omega)
    have hmul : ME m loc (.bin .mul (rv "_w") (u64l 256)) (.u64 (UInt64.ofNat (acc * 256))) := by
      refine me_bin (by decide) (by decide) (ev_var hw) rfl ?_
      simp only [evalBin, Nat.toUInt64]; rw [Amcc.Gen.Msgs.u64_mul_ofNat (by omega)]
    have hsum : ME m loc (add (.bin .mul (rv "_w") (u64l 256)) (.cast .u64 (.spanAt (rv "s") (rv "_i"))))
        (.u64 (UInt64.ofNat (acc * 256 + (byteAt bs (a + i)).toNat))) := by
      refine me_bin (by decide) (by decide) hmul hcast ?_
      simp only [evalBin]; rw [Amcc.Gen.Msgs.u64_add_ofNat (by omega)]
    have hwc : win bs (a + i) (xs.length + 1) = byteAt bs (a + i) :: win bs (a + i + 1) (xs.length + 1 - 1) :=
      Amcc.View.SpanLib.win_cons (by omega) (by omega)
    refine ex_cons (x_set_var hw hsum) ?_
    let loc1 := loc.set "_w" (.u64 (UInt64.ofNat (acc * 256 + (byteAt bs (a + i)).toNat)))
    have hi1 : loc1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      simp only [loc1]; rw [Env.get?_set_ne _ (by decide)]; exact hi
    refine ex_cons (x_set_var hi1 (ev_add32 (ev_var hi1) (ev_lit32 1) (by omega))) ?_
    have hbd' : (acc * 256 + (byteAt bs (a + i)).toNat + 1) * 256 ^ xs.length ≤ 2 ^ 64 := by
      have h1 : acc * 256 + (byteAt bs (a + i)).toNat + 1 ≤ (acc + 1) * 256 := by rw [Nat.add_mul]; omega
      have h2 := Nat.mul_le_mul_right (256 ^ xs.length) h1
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ xs.length) 256, ← Nat.mul_assoc] at hbd
      omega
    refine ih (acc * 256 + (byteAt bs (a + i)).toNat) (i + 1) _
      (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs)
      (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, hw]; rfl)
      (by rw [Env.get?_set_self, hi1]; rfl) (by omega) hbd' (fun loc' hA hw' hi' => k loc' ?_ ?_ ?_)
    · exact ((Agree.set loc (by simp) _).trans (Agree.set _ (by simp) _)).trans hA
    · rw [hw']
      simp only [List.length_cons]
      rw [hwc, List.foldl_cons, Nat.add_sub_cancel, Nat.add_assoc a i 1]
    · rw [hi']; simp only [List.length_cons]; congr 3; omega

theorem foldBE_eq (L : List UInt8) : foldBE L = L.foldl bstep 0 := rfl

theorem lim_eq {t : ScalarTy} (h : t ≠ .bool) : lim t = 256 ^ wd t := by cases t <;> simp_all [lim, wd]

/-- The decoded word, stored at the field's type. -/
theorem cast_fromBE {t : ScalarTy} {L : List UInt8} (hL : L.length = wd t) :
    evalCast t (.u64 (UInt64.ofNat (L.foldl bstep 0))) = .ok (kv t (fromBE t L)) ∧ fromBE t L < lim t := by
  have hF := foldl_lt L 0
  rw [Nat.zero_add, Nat.one_mul, hL] at hF
  generalize hFe : L.foldl bstep 0 = F at hF
  have hfb : foldBE L = F := by rw [foldBE_eq, hFe]
  cases t <;> simp only [wd] at hF <;> simp only [evalCast, fromBE, hfb, kv, lim]
  · refine ⟨?_, by omega⟩
    congr 2; apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt8, UInt64.toNat_ofNat', Nat.toUInt8, UInt8.toNat_ofNat']; try omega
  · refine ⟨?_, by omega⟩
    congr 2; apply UInt32.toNat_inj.mp
    simp [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', Nat.toUInt32, UInt32.toNat_ofNat']; try omega
  · exact ⟨trivial, by omega⟩
  · refine ⟨?_, by split <;> omega⟩
    congr 2
    have : (UInt64.ofNat F != 0) = (F != 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro h e; exact h (by rw [e]; rfl)
      · intro h e; apply h
        have := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat', UInt64.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; exact this
    rw [this]
    split <;> simp_all

/-- Every field written from the span, from byte `_i = i`. -/
theorem decFs_ex {q : Program} {c : Cl} {o P : Path} {bs : List UInt8} {a n v : Nat}
    (hin : a + n ≤ bs.length) (hn : n < 2 ^ 32) (hv : v < 2 ^ 32) (hap : o.overlaps P = false)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (ps : List (Kf × Nat)) (i : Nat) (m : Mem) (loc : Env),
      (ps.map (·.1.c)).Nodup → (∀ p ∈ ps, VOk p.1.lo p.1.hi) → KRep m o ps →
      readMem m P = some (.arr (bs.map .u8)) →
      loc.get? "row" = some (.ptr o) → loc.get? "s" = some (.span P a n) →
      loc.get? "version" = some (.u32 (UInt32.ofNat v)) →
      (∃ w, loc.get? "_w" = some (.u64 w)) → loc.get? "_i" = some (.u32 (UInt32.ofNat i)) →
      i + encLen v (ps.map Prod.fst) ≤ n →
      (∀ m' loc', KRep m' o ((ps.map Prod.fst).zip (decM v ps (win bs (a + i) (n - i)))) →
        PWrites (fun q => ∃ p ∈ ps, q = fldPath o p.1.c) m m' → Agree ["_w", "_i"] loc loc' →
        Ex q c rest (m'.toStore loc') Qp) →
      Ex q c ((ps.map Prod.fst).map decF ++ rest) (m.toStore loc) Qp := by
  intro ps
  induction ps with
  | nil =>
    intro i m loc _ _ _ _ _ _ _ _ _ _ k
    exact k m loc (by simp [KRep]) (PWrites.refl _ _) (Agree.refl _ _)
  | cons p ps ih =>
    intro i m loc hnd hok hR hB hrow hs hver hw hi hle k
    obtain ⟨f, x⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.map_cons, encLen_cons] at hle
    simp only [List.map_cons, List.cons_append, decF]
    have hok' : ∀ p ∈ ps, VOk p.1.lo p.1.hi := fun p hp => hok p (List.mem_cons_of_mem _ hp)
    have hR' : KRep m o ps := fun p hp => hR p (List.mem_cons_of_mem _ hp)
    have hfx := hR (f, x) (List.mem_cons_self ..)
    have hne : ∀ p ∈ ps, p.1.c ≠ f.c := fun p hp e => hnd.1 ⟨p, hp, e⟩
    -- the field keeps its value through the rest's writes
    have keep : ∀ {m1 m2 : Mem} {w : Value}, rdP m1 o f.c = some w →
        PWrites (fun q => ∃ p ∈ ps, q = fldPath o p.1.c) m1 m2 → rdP m2 o f.c = some w := by
      intro m1 m2 w h1 h2
      unfold rdP at h1 ⊢
      rw [h2.2 _ (fun q ⟨p, hp, hq⟩ => by subst hq; exact CSubset.fldPath_ne_disjoint (hne p hp)) (by rw [h1]; rfl), h1]
    refine ex_when (ev_verE hver hv (hok (f, x) (List.mem_cons_self ..))) ?_
    cases hinv : inV f.lo f.hi v
    · simp only [hinv, if_false, Bool.false_eq_true, List.nil_append, Nat.zero_add] at hle ⊢
      refine ih i m loc hnd.2 hok' hR' hB hrow hs hver hw hi hle (fun m' loc' hR2 hW2 hA2 => k m' loc' ?_ ?_ hA2)
      · intro q hq
        simp only [decM, hinv, Bool.false_eq_true, if_false, List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨keep hfx.1 hW2, hfx.2⟩
        · exact hR2 q hq
      · exact PWrites.mono (fun q ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩) hW2
    · simp only [hinv, if_true, List.cons_append, List.nil_append, List.append_assoc] at hle ⊢
      obtain ⟨w0, hw0⟩ := hw
      refine ex_cons (x_set_var hw0 (ev_lit64 0)) ?_
      have hw8 := wd_le f.ty
      have hpow : 256 ^ wd f.ty ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hw8
      refine getBs_ex hB hin hn (List.range (wd f.ty)) 0 i _
        (by rw [Env.get?_set_ne _ (by decide)]; exact hs) (by rw [Env.get?_set_self, hw0]; rfl)
        (by rw [Env.get?_set_ne _ (by decide)]; exact hi) (by simp only [List.length_range]; omega)
        (by simp only [List.length_range, Nat.zero_add, Nat.one_mul]; omega) (fun loc2 hA2 hw2 hi2 => ?_)
      simp only [List.length_range] at hw2 hi2
      have hrow2 : loc2.get? "row" = some (.ptr o) := by
        rw [hA2 _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
      let L := win bs (a + i) (wd f.ty)
      have hL : L.length = wd f.ty := by
        simp only [L]; rw [Amcc.View.SpanLib.win_length (by omega)]
      obtain ⟨hcast, hlim⟩ := cast_fromBE hL
      refine ex_cons (x_set_pq hrow2 hfx.1 (me_cast (ev_var hw2) hcast)) ?_
      let m1 := wrP m o f.c (kv f.ty (fromBE f.ty L))
      have hR1 : KRep m1 o ps := fun p hp => by
        refine ⟨?_, (hR' p hp).2⟩
        rw [rdP_wrP_fld _ _ (hne p hp)]; exact (hR' p hp).1
      have hB1 : readMem m1 P = some (.arr (bs.map .u8)) := by
        rw [readMem_wrP_of (Amcc.Gen.SsimProof.fldPath_apart hap f.c)]; exact hB
      have hf1 : rdP m1 o f.c = some (kv f.ty (fromBE f.ty L)) := by
        have := rdP_wrP_self (m := m) (q := o) (f := f.c) (by rw [hfx.1]; rfl) (kv f.ty (fromBE f.ty L))
        exact this
      refine ih (i + wd f.ty) m1 loc2 hnd.2 hok' hR1 hB1 hrow2
        (by rw [hA2 _ (by decide), Env.get?_set_ne _ (by decide)]; exact hs)
        (by rw [hA2 _ (by decide), Env.get?_set_ne _ (by decide)]; exact hver)
        ⟨_, hw2⟩ hi2 (by omega) (fun m' loc' hR2 hW2 hA3 => k m' loc' ?_ ?_ ?_)
      · intro q hq
        have hdec : decM v ((f, x) :: ps) (win bs (a + i) (n - i))
            = fromBE f.ty L :: decM v ps (win bs (a + (i + wd f.ty)) (n - (i + wd f.ty))) := by
          simp only [decM, hinv, if_true, L]
          rw [← Amcc.Gen.SsimProof.win_take (by omega)]
          have := Amcc.Gen.SsimProof.win_drop (bs := bs) (a := a + i) (n := n - i) (i := wd f.ty) (by omega)
          rw [← this, Nat.add_assoc, Nat.sub_sub]
        rw [hdec] at hq
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨keep hf1 hW2, hlim⟩
        · exact hR2 q hq
      · refine ((PWrites.refl (fun q => ∃ p ∈ (f, x) :: ps, q = fldPath o p.1.c) m).wrP
          (q := o) (f := f.c) ⟨(f, x), List.mem_cons_self .., rfl⟩ (kv f.ty (fromBE f.ty L))).trans ?_
        exact PWrites.mono (fun q ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩) hW2
      · exact ((Agree.set loc (by simp) _).trans hA2).trans hA3

/-- `Decode` writes: the version is valid and the span holds the encoding. -/
def decOk (k : Kc) (v n : Nat) : Bool := inV k.lo k.hi v && decide (encLen v k.fs ≤ n)

/-- **`Decode(row, s, version)`**, `s` the bytes `a … a + n - 1` of the
array at `P`, apart from the row: when the version is valid and the span
holds the encoding, `true`, and the row holds `decM` of the span's bytes;
else `false` and the row as it was. Only the wire fields are written. -/
theorem decode_spec {p : Program} {k : Kc} (hv : k.Valid) (hlk : lookupFun p (k.fn "KafkaDecode") = .ok (decodeDef k))
    {m : Mem} {o : Path} {r : List Nat} (hl : r.length = k.fs.length) (hR : KRep m o (k.fs.zip r))
    {P : Path} {bs : List UInt8} {a n : Nat} (hB : readMem m P = some (.arr (bs.map .u8)))
    (hin : a + n ≤ bs.length) (hn : n < 2 ^ 32) (hap : o.overlaps P = false) {ver : Nat} (hver : ver < 2 ^ 32) (d : Nat) :
    ∃ m', callAt p d m (k.fn "KafkaDecode") [.ptr o, .span P a n, .u32 (UInt32.ofNat ver)]
        = .ok (m', some (.bool (decOk k ver n))) ∧
      KRep m' o (k.fs.zip (if decOk k ver n then decM ver (k.fs.zip r) (win bs a n) else r)) ∧
      PWrites (fun q => ∃ f ∈ k.fs, q = fldPath o f.c) m m' := by
  obtain ⟨hvk, hvf, hnd, hlen⟩ := Kc.ok_facts hv
  have hfst := map_fst_zip hl
  have hel : encLen ver k.fs ≤ 8 * k.fs.length := encLen_le ver k.fs
  let fr : Env := [("row", .ptr o), ("s", .span P a n), ("version", .u32 (UInt32.ofNat ver)),
    ("_n", .u32 0), ("_i", .u32 0), ("_w", .u64 0)]
  have hW0 : ∀ {m'}, PWrites (fun q => ∃ p ∈ k.fs.zip r, q = fldPath o p.1.c) m m' →
      PWrites (fun q => ∃ f ∈ k.fs, q = fldPath o f.c) m m' := fun h =>
    PWrites.mono (fun q ⟨p, hp, h⟩ => ⟨p.1, by rw [← hfst]; exact List.mem_map_of_mem hp, h⟩) h
  obtain ⟨m', rv, hc, h1⟩ := callAt_ex (d := d) (m := m) (fr := fr)
    (args := [.ptr o, .span P a n, .u32 (UInt32.ofNat ver)])
    (R := fun m' rv => rv = some (.bool (decOk k ver n)) ∧
      KRep m' o (k.fs.zip (if decOk k ver n then decM ver (k.fs.zip r) (win bs a n) else r)) ∧
      PWrites (fun q => ∃ f ∈ k.fs, q = fldPath o f.c) m m') hlk rfl rfl (by
    simp only [List.cons_append, List.nil_append]
    refine ex_when (me_lnot (ev_verE (m := m) (loc := fr) rfl hver hvk)) ?_
    cases hinv : inV k.lo k.hi ver
    · simp only [Bool.not_false, if_true, List.cons_append, List.nil_append]
      have : decOk k ver n = false := by simp [decOk, hinv]
      exact ex_ret (x_ret_some rfl) ⟨by simp [this, outV], by simpa [this] using hR, PWrites.refl _ _⟩
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append, sizeSS, List.append_assoc,
        List.cons_append]
      refine sizeSS_ex hver k.fs 0 fr (fun f hf => hvf f hf) rfl rfl (by omega) (fun loc1 hA1 hn1 => ?_)
      simp only [Nat.zero_add] at hn1
      have hs1 : loc1.get? "s" = some (.span P a n) := by rw [hA1 _ (by decide)]; rfl
      refine ex_when (ev_lt32 (me_spanLen (ev_var hs1)) (ev_var hn1) hn (by omega)) ?_
      by_cases hfit : encLen ver k.fs ≤ n
      · have hlt : decide (n < encLen ver k.fs) = false := by simp; omega
        simp only [hlt, Bool.false_eq_true, if_false, List.nil_append]
        have hok : decOk k ver n = true := by simp [decOk, hinv, hfit]
        have hfs := decFs_ex (q := p) (c := cl p d) (rest := [ret (bl true)])
          (Qp := fun σ oc => (fun m' rv => rv = some (.bool (decOk k ver n)) ∧
            KRep m' o (k.fs.zip (if decOk k ver n then decM ver (k.fs.zip r) (win bs a n) else r)) ∧
            PWrites (fun q => ∃ f ∈ k.fs, q = fldPath o f.c) m m') σ.toMem (outV oc))
          hin hn hver hap (k.fs.zip r) 0 m loc1 (by
            have := congrArg (List.map (fun x : Kf => x.c)) hfst
            rw [List.map_map] at this
            have e : (k.fs.zip r).map (·.1.c) = k.fs.map (·.c) := this
            rw [e]; exact hnd)
          (fun q hq => hvf q.1 (by rw [← hfst]; exact List.mem_map_of_mem hq)) hR hB
          (by rw [hA1 _ (by decide)]; rfl) hs1 (by rw [hA1 _ (by decide)]; rfl) ⟨0, by rw [hA1 _ (by decide)]; rfl⟩
          (by rw [hA1 _ (by decide)]; rfl) (by rw [hfst]; omega)
          (fun m2 loc2 hR2 hW2 _ => ex_ret (x_ret_some rfl)
            ⟨by simp [hok, outV], by
              simp only [Mem.toStore_toMem, hok, if_true]
              rw [hfst] at hR2; simpa using hR2, by simpa [Mem.toStore_toMem] using hW0 hW2⟩)
        rw [hfst] at hfs
        exact hfs
      · have hlt : decide (n < encLen ver k.fs) = true := by simp; omega
        simp only [hlt, if_true, List.cons_append, List.nil_append]
        have : decOk k ver n = false := by simp [decOk, hfit]
        exact ex_ret (x_ret_some rfl) ⟨by simp [this, outV], by simpa [this] using hR, PWrites.refl _ _⟩)
  exact ⟨m', by rw [hc, h1.1], h1.2⟩

/-- The values a decoding into a row holding `r0` leaves, from an encoding
of `r`: `r`'s for the fields the version has, `r0`'s for the others. -/
def mix (v : Nat) : List Kf → List Nat → List Nat → List Nat
  | f :: fs, x0 :: r0, x :: r => (if inV f.lo f.hi v then x else x0) :: mix v fs r0 r
  | _, _, _ => []

theorem mix_self (v : Nat) : ∀ (fs : List Kf) (r : List Nat), r.length = fs.length → mix v fs r r = r
  | [], [], _ => rfl
  | f :: fs, x :: r, h => by
    simp only [mix, ite_self, List.length_cons] at h ⊢
    rw [mix_self v fs r (by omega)]

/-- **The round trip, into another row**: decoding an encoding of `r` into
a row holding `r0`. -/
theorem decM_encM2 (v : Nat) (rest : List UInt8) :
    ∀ (fs : List Kf) (r0 r : List Nat), r0.length = fs.length → r.length = fs.length →
      (∀ p ∈ fs.zip r, p.2 < lim p.1.ty) →
      decM v (fs.zip r0) (encM v (fs.zip r) ++ rest) = mix v fs r0 r
  | [], [], [], _, _, _ => rfl
  | f :: fs, x0 :: r0, x :: r, h0, h1, hps => by
    simp only [List.length_cons] at h0 h1
    have hx := hps (f, x) (List.mem_cons_self ..)
    have ih := decM_encM2 v rest fs r0 r (by omega) (by omega) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    simp only [List.zip_cons_cons, encM, List.flatMap_cons] at ih ⊢
    simp only [decM, mix]
    by_cases hv : inV f.lo f.hi v = true
    · simp only [hv, if_true, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [be_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [be_length]; exact Nat.le_refl _),
        List.drop_append_of_le_length (by rw [be_length]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [be_length]; exact Nat.le_refl _),
        List.nil_append, fromBE_be hx, ih]
    · simp only [hv, Bool.false_eq_true, if_false, List.nil_append, ih]

/-! ## The round trip, in memory -/

theorem win_wr {bs e : List UInt8} {pos : Nat} (h : pos + e.length ≤ bs.length) :
    win (wr bs pos e) pos e.length = e := by
  have hp : (bs.take pos).length = pos := by rw [List.length_take]; omega
  simp only [win, wr, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]

theorem krep_keepQ {m m' : Mem} {Q o : Path} (h : PWrites (· = Q) m m') (hap : o.overlaps Q = false)
    {ps : List (Kf × Nat)} (hR : KRep m o ps) : KRep m' o ps :=
  fun p hp => ⟨rdP_keepQ h hap (hR p hp).1, (hR p hp).2⟩

/-- **The round trip**: `Encode` from the row at `o` into the line at `Q`
from `pos`, then `Decode` from the bytes it wrote into any row `o'`, at
the same version: `Decode` succeeds, and `o'` holds `o`'s values for every
field the version has and its own for the others (`mix`; all of `o`'s when
`o'` held them, `mix_self`). -/
theorem roundtrip {p : Program} {k : Kc} (hv : k.Valid)
    (hlkE : lookupFun p (k.fn "KafkaEncode") = .ok (encodeDef k))
    (hlkD : lookupFun p (k.fn "KafkaDecode") = .ok (decodeDef k))
    {m : Mem} {o : Path} {r : List Nat} (hl : r.length = k.fs.length) (hR : KRep m o (k.fs.zip r))
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hbl : bs.length = lineLen)
    (hap : o.overlaps Q = false)
    {o' : Path} {r0 : List Nat} (hl0 : r0.length = k.fs.length) (hR0 : KRep m o' (k.fs.zip r0))
    (hap' : o'.overlaps Q = false)
    {pos ver : Nat} (hpos : pos < 2 ^ 32) (hver : ver < 2 ^ 32) (hok : encOk k ver pos = true) (d : Nat) :
    ∃ m1 m2, callAt p d m (k.fn "KafkaEncode") [.ptr o, .ptr Q, .u32 (UInt32.ofNat pos), .u32 (UInt32.ofNat ver)]
        = .ok (m1, some (.u32 (UInt32.ofNat (pos + encLen ver k.fs)))) ∧
      callAt p d m1 (k.fn "KafkaDecode") [.ptr o', .span Q pos (encLen ver k.fs), .u32 (UInt32.ofNat ver)]
        = .ok (m2, some (.bool true)) ∧
      KRep m2 o' (k.fs.zip (mix ver k.fs r0 r)) := by
  have hfst := map_fst_zip hl
  have hel : (encM ver (k.fs.zip r)).length = encLen ver k.fs := by rw [encLen_eq, hfst]
  have hok' := hok
  simp only [encOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨m1, hc1, hQ1, hW1⟩ := encode_spec hv hlkE hl hR hQ hbl hap hpos hver d
  simp only [hok, if_true, hel] at hc1 hQ1
  have hlenw : (wr bs pos (encM ver (k.fs.zip r))).length = bs.length := by
    rw [Amcc.Gen.SsimPrint.wr_length (by rw [hel, hbl]; omega)]
  obtain ⟨m2, hc2, hR2, -⟩ := decode_spec (a := pos) (n := encLen ver k.fs) hv hlkD hl0 (krep_keepQ hW1 hap' hR0) hQ1
    (by rw [hlenw, hbl]; omega) (by simp only [lineLen] at hok'; omega) hap' hver d
  have hd : decOk k ver (encLen ver k.fs) = true := by simp [decOk, hok'.1]
  simp only [hd, if_true] at hc2 hR2
  refine ⟨m1, m2, hc1, hc2, ?_⟩
  have hw : win (wr bs pos (encM ver (k.fs.zip r))) pos (encLen ver k.fs) = encM ver (k.fs.zip r) := by
    rw [← hel]; exact win_wr (by rw [hel, hbl]; omega)
  rw [hw] at hR2
  have := decM_encM2 ver [] k.fs r0 r hl0 hl (fun q hq => (hR q hq).2)
  rw [List.append_nil] at this
  rw [this] at hR2
  exact hR2

end Amcc.Gen.Kafka
