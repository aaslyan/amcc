import Amcc.Gen.SsimProof

/-!
# The ssim printers' call specifications (card `ssim-read`)

Memory level: the writers of the ssim library (`ssim_put_u64`,
`ssim_put_i64`, `ssim_put_str`) write the model's bytes (`decStr`, `i64Str`,
`strOut`) into the caller's line from `pos`; `C_Print` writes `printLine`
from the line's start and returns its length, or returns `0` when
`printLine` refuses the row. The line is a `u8` array at any path `Q`
apart from the row; only `Q` is written.
-/

namespace Amcc.Gen.SsimPrint

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen.MemStep
open Templates.Ssim
open Amcc.Gen.SsimModel
open Amcc.Gen.SsimProof
open Amcc.Gen.SsimLib

/-! ## Writing a whole path -/

/-- Write the value at path `Q` (unchanged when there is none). -/
def wrM (m : Mem) (Q : Path) (w : Value) : Mem :=
  match (m.toStore []).writePath Q w with
  | some σ => σ.toMem
  | none => m

theorem wrM_next (m : Mem) (Q : Path) (w : Value) : (wrM m Q w).next = m.next := by
  unfold wrM
  cases hw : (m.toStore []).writePath Q w with
  | none => rfl
  | some σ =>
    have := Store.writePath_next hw
    simp only
    exact this

theorem readMem_wrM_of {m : Mem} {Q : Path} {w : Value} {p : Path} (h : Q.overlaps p = false) :
    readMem (wrM m Q w) p = readMem m p := by
  unfold wrM
  cases hw : (m.toStore []).writePath Q w with
  | none => rfl
  | some σ =>
    simp only
    have := Store.readPath_writePath_disjoint hw h
    simp only [readMem] at this ⊢
    split
    · rfl
    · rw [← this]
      simp only [Mem.toStore, Store.toMem]
      have hl := Store.writePath_loc hw
      simp only [Mem.toStore] at hl
      rcases σ with ⟨_, loc, _, _, _, _, _, _, _⟩
      simp only at hl
      subst hl
      rfl

theorem readMem_wrM_self {m : Mem} {Q : Path} {v : Value} (h : readMem m Q = some v) (w : Value) :
    readMem (wrM m Q w) Q = some w := by
  have hro : Q.root.isRo = false := readMem_not_isRo h
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := w) (readPath_of_readMem h)
  unfold wrM
  rw [hσ]
  simp only [readMem, hro, Bool.false_eq_true, ↓reduceIte]
  have := Store.readPath_writePath_self hσ
  rw [← this]
  have hl := Store.writePath_loc hσ
  simp only [Mem.toStore] at hl
  rcases σ with ⟨_, loc, _, _, _, _, _, _, _⟩
  simp only at hl
  subst hl
  rfl

theorem pwrites_wrM {W : Path → Prop} {m m' : Mem} (h : PWrites W m m') {Q : Path} (hQ : W Q) (w : Value) :
    PWrites W m (wrM m' Q w) := by
  refine ⟨by rw [wrM_next]; exact h.1, fun r hr hs => ?_⟩
  rw [readMem_wrM_of (hr _ hQ)]
  exact h.2 r hr hs

/-- `(*out)[i] = e`, into the array at `Q`. -/
theorem x_set_didx {p : Program} {c : Stmt → Store → Except Err (Store × Outcome)} {m : Mem} {loc : Env}
    {x i : Ident} {Q : Path} {vs : List Value} {k : UInt32} {e : Expr} {w : Value}
    (hx : loc.get? x = some (.ptr Q)) (hQ : readMem m Q = some (.arr vs))
    (hi : loc.get? i = some (.u32 k)) (hk : k.toNat < vs.length)
    (he : evalExpr (m.toStore loc) e = .ok w) :
    execAt p c (.assign (.idx (.deref x) (.var i)) e) (m.toStore loc)
      = .ok ((wrM m Q (.arr (vs.set k.toNat w))).toStore loc, .normal) := by
  have hro : Q.root.isRo = false := readMem_not_isRo hQ
  have hr : (m.toStore loc).readPath Q = some (.arr vs) := readPath_of_readMem hQ
  obtain ⟨v, hv⟩ : ∃ v, (m.toStore loc).rootVal Q.root = some v := by
    simp only [Store.readPath] at hr
    cases h : (m.toStore loc).rootVal Q.root with
    | none => simp [h] at hr
    | some v => exact ⟨v, rfl⟩
  have hgp : v.getPath Q.steps = some (.arr vs) := by
    simp only [Store.readPath, hv] at hr; exact hr
  have hset : (Value.arr vs).setStep (.idx k.toNat) w = some (.arr (vs.set k.toNat w)) := by
    simp [Value.setStep, hk]
  obtain ⟨σ, hσ⟩ := Store.writePath_isSome (w := .arr (vs.set k.toNat w))
    (readPath_of_readMem hQ)
  have hw := writePath_toStore (loc := loc) hσ
  have hwrM : wrM m Q (.arr (vs.set k.toNat w)) = σ.toMem := by unfold wrM; rw [hσ]
  have hw2 : (m.toStore loc).writePath ⟨Q.root, Q.steps ++ [.idx k.toNat]⟩ w =
      some (σ.toMem.toStore loc) := by
    rw [← hw]; simp only [Store.writePath, hv, Amcc.Gen.Smallstr.setPath_snoc hgp hset]
  rw [execAt_assign']
  simp only [Mem.toStore] at hv hr he hw2
  simp only [resolve, evalIndex, Store.getLocal, Mem.toStore, hx, hi, bind, Except.bind]
  rw [hv]; simp only
  rw [hr]; simp only [hk, if_true]
  rw [he]; simp only [writeLoc, hro, Bool.false_eq_true, ↓reduceIte]
  rw [hw2, hwrM]

/-! ## Bytes written into the line -/

theorem wr_length {bs : List UInt8} {pos : Nat} {w : List UInt8} (h : pos + w.length ≤ bs.length) :
    (wr bs pos w).length = bs.length := by
  simp [wr]; omega

theorem wr_nil {bs : List UInt8} {pos : Nat} : wr bs pos [] = bs := by simp [wr]

theorem wr_snoc {bs : List UInt8} {pos : Nat} {w : List UInt8} (h : pos + w.length < bs.length) (b : UInt8) :
    (wr bs pos w).set (pos + w.length) b = wr bs pos (w ++ [b]) := by
  obtain ⟨x, B, hB⟩ : ∃ x B, bs.drop (pos + w.length) = x :: B := by
    cases e : bs.drop (pos + w.length) with
    | nil => have := congrArg List.length e; simp at this; omega
    | cons x B => exact ⟨x, B, rfl⟩
  have hB' : bs.drop (pos + (w ++ [b]).length) = B := by
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← List.drop_drop, hB]; rfl
  unfold wr
  rw [hB, hB', List.set_append_right _ _ (by simp; omega)]
  have : pos + w.length - (List.take pos bs ++ w).length = 0 := by simp; omega
  rw [this]
  simp

theorem decNZ_zero : decNZ 0 = [] := by rw [decNZ_eq]; simp

theorem decNZ_div_len (n : Nat) : (decNZ (n / 10)).length ≤ (decNZ n).length := by
  by_cases h : n = 0
  · subst h; simp [decNZ_zero]
  · rw [decNZ_eq n, if_neg h]; simp

theorem decNZ_div_pow_len (n k : Nat) : (decNZ (n / 10 ^ k)).length ≤ (decNZ n).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.le_trans (decNZ_div_len _) ih

theorem decNZ_le_decStr (n : Nat) : (decNZ n).length ≤ (decStr n).length := by
  unfold decStr; split
  · next h => subst h; simp [decNZ_zero]
  · exact Nat.le_refl _

/-! ## `ssim_put_u64` -/

/-- The digits written after `j` rounds. -/
def dig (v j : Nat) : List UInt8 := if j = 20 then decStr v else decNZ (v / 10 ^ (20 - j))

/-- `st` after `j` rounds. -/
def stv (v j : Nat) : Bool := decide (v / 10 ^ (20 - j) ≠ 0) || decide (j = 20)

def uFrame (Q : Path) (posV vV pV dV jV stV : Value) : Env :=
  [("out", .ptr Q), ("pos", posV), ("v", vV), ("p", pV), ("d", dV), ("j", jV), ("st", stV)]

theorem dig_len (v : Nat) {j : Nat} (hj : j ≤ 20) : (dig v j).length ≤ (decStr v).length := by
  unfold dig; split
  · exact Nat.le_refl _
  · exact Nat.le_trans (decNZ_div_pow_len v _) (decNZ_le_decStr v)

theorem dig_zero {v : Nat} (hv : v < 2 ^ 64) : dig v 0 = [] := by
  simp only [dig]
  rw [if_neg (by decide), Nat.div_eq_of_lt (by omega), decNZ_zero]

theorem pow_div_eq {j : Nat} (hj : j ≤ 19) : 10 ^ 19 / 10 ^ j = 10 ^ (19 - j) := Nat.pow_div hj (by decide)

theorem u64_bne_zero (x : UInt64) : (x != 0) = decide (x.toNat ≠ 0) := by
  by_cases h : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.mp (by simpa using h)
    subst this; rfl
  · have : x ≠ 0 := fun e => h (by subst e; rfl)
    simp [this, h]

theorem u64_beq_one (x : UInt64) : (x == 1) = decide (x.toNat = 1) := by
  by_cases h : x.toNat = 1
  · have : x = 1 := UInt64.toNat_inj.mp (by simpa using h)
    subst this; rfl
  · have : x ≠ 1 := fun e => h (by subst e; rfl)
    simp [this, h]

theorem div_pow_succ (v j : Nat) (hj : j ≤ 19) : v / 10 ^ (20 - j) = v / 10 ^ (19 - j) / 10 := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega

/-- One round of `ssim_put_u64` on the digits: a digit is written exactly
when the number so far is nonzero, or at the last power. -/
theorem dig_succ {v j : Nat} (hj : j < 20) :
    dig v (j + 1) = if v / 10 ^ (19 - j) ≠ 0 ∨ j = 19
      then dig v j ++ [UInt8.ofNat (v / 10 ^ (19 - j) % 10 + 48)] else dig v j := by
  have hn := div_pow_succ v j (by omega)
  by_cases h19 : j = 19
  · subst h19
    simp only [dig, show (19 : Nat) + 1 = 20 from rfl, if_true, show ¬ (19 : Nat) = 20 by decide, if_false,
      Nat.sub_self, Nat.pow_zero, Nat.div_one, or_true]
    unfold decStr
    by_cases hv : v = 0
    · subst hv; simp [decNZ_zero]
    · rw [if_neg hv, decNZ_eq v, if_neg hv]
  · have h20 : ¬ j + 1 = 20 := by omega
    have h20' : ¬ j = 20 := by omega
    simp only [dig, h20, h20', if_false, h19, or_false]
    rw [show 20 - (j + 1) = 19 - j by omega, hn]
    by_cases hz : v / 10 ^ (19 - j) = 0
    · rw [if_neg (by simpa using hz), hz]
    · rw [decNZ_eq (v / 10 ^ (19 - j)), if_neg hz, if_pos hz]

theorem stv_succ {v j : Nat} (hj : j < 20) :
    stv v (j + 1) = decide (v / 10 ^ (19 - j) ≠ 0 ∨ j = 19) := by
  simp only [stv, show 20 - (j + 1) = 19 - j by omega]
  by_cases h : j = 19
  · subst h; simp
  · simp [h, show ¬ j + 1 = 20 by omega]

variable {q : Program}

/-- **`ssim_put_u64`, as a call**: `v` in decimal written at `pos`, the
position after it returned; only the line written. -/
theorem putU64_spec {d : Nat} (hlk : lookupFun q "ssim_put_u64" = .ok putU64Def)
    {m : Mem} {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8)))
    {pos : Nat} {v : UInt64} (hpos : pos + (decStr v.toNat).length ≤ bs.length) (hb : bs.length < 4294967296) :
    ∃ m', callAt q d m "ssim_put_u64" [.ptr Q, .u32 (UInt32.ofNat pos), .u64 v]
        = .ok (m', some (.u32 (UInt32.ofNat (pos + (decStr v.toNat).length)))) ∧
      readMem m' Q = some (.arr ((wr bs pos (decStr v.toNat)).map .u8)) ∧ PWrites (· = Q) m m' := by
  have hv := UInt64.toNat_lt v
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d) (args := [.ptr Q, .u32 (UInt32.ofNat pos), .u64 v])
    (fr := uFrame Q (.u32 (UInt32.ofNat pos)) (.u64 v) (.u64 p19) (.u64 0) (.u32 0) (.bool false))
    (R := fun m' rv => rv = some (.u32 (UInt32.ofNat (pos + (decStr v.toNat).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos (decStr v.toNat)).map .u8)) ∧ PWrites (· = Q) m m')
    hlk rfl rfl (by
    refine ex_forN_inv (n := 20) rfl
      (fun j σ => ∃ m' dV jV, σ = m'.toStore (uFrame Q (.u32 (UInt32.ofNat (pos + (dig v.toNat j).length)))
          (.u64 v) (.u64 (UInt64.ofNat (10 ^ 19 / 10 ^ j))) dV jV (.bool (stv v.toNat j))) ∧
        readMem m' Q = some (.arr ((wr bs pos (dig v.toNat j)).map .u8)) ∧ PWrites (· = Q) m m')
      (fun j σ hj hI => ?_)
      ⟨m, .u64 0, .u32 0, by
        rw [dig_zero hv]
        simp only [List.length_nil, Nat.add_zero, Nat.pow_zero, Nat.div_one, stv]
        rw [Nat.div_eq_of_lt (show v.toNat < 10 ^ 20 by omega)]
        rfl, by rw [dig_zero hv, wr_nil]; exact hQ, PWrites.refl _ _⟩
      (fun σ hI => ?_)
    · obtain ⟨m', dV, jV, rfl, hQ', hW⟩ := hI
      rw [toStore_setLocal]
      have hj19 : j ≤ 19 := by omega
      have hp19 : 10 ^ (19 - j) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos1 : 0 < 10 ^ (19 - j) := Nat.pow_pos (by decide)
      have hP : (UInt64.ofNat (10 ^ 19 / 10 ^ j)).toNat = 10 ^ (19 - j) := by
        rw [pow_div_eq hj19, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hPne : UInt64.ofNat (10 ^ 19 / 10 ^ j) ≠ 0 := by
        intro e; have := congrArg UInt64.toNat e; rw [hP] at this; simp at this <;> omega
      have hn := div_pow_succ v.toNat j hj19
      have hdv : ((v / UInt64.ofNat (10 ^ 19 / 10 ^ j)) % 10).toNat = v.toNat / 10 ^ (19 - j) % 10 := by
        simp [UInt64.toNat_div, UInt64.toNat_mod, hP]
      -- `d = (v / p) % 10`
      refine ex_cons (x_set_var rfl (me_bin (o := .mod) (w := .u64 ((v / UInt64.ofNat (10 ^ 19 / 10 ^ j)) % 10))
        (by decide) (by decide)
        (me_bin (o := .div) (w := .u64 (v / UInt64.ofNat (10 ^ 19 / 10 ^ j))) (by decide) (by decide)
          (ev_var rfl) (ev_var rfl) (by simp [evalBin, evalDivMod, hPne])) rfl
        (by simp [evalBin, evalDivMod]))) ?_
      generalize hdd : (v / UInt64.ofNat (10 ^ 19 / 10 ^ j)) % 10 = dd at hdv
      -- the condition
      have hcond : (stv v.toNat j || ((dd != 0) || (UInt64.ofNat (10 ^ 19 / 10 ^ j) == 1)))
          = decide (v.toNat / 10 ^ (19 - j) ≠ 0 ∨ j = 19) := by
        rw [u64_bne_zero, u64_beq_one, hdv, hP]
        simp only [stv, hn, show ¬ j = 20 by omega, decide_false, Bool.or_false]
        have h1 : 10 ^ (19 - j) = 1 ↔ j = 19 := by
          constructor
          · intro h
            refine Classical.byContradiction fun hne => ?_
            have := Nat.one_lt_pow (n := 19 - j) (a := 10) (by omega) (by decide); omega
          · intro h; subst h; rfl
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [h1]; omega
      have hcv : ME m' ((uFrame Q (.u32 (UInt32.ofNat (pos + (dig v.toNat j).length))) (.u64 v)
          (.u64 (UInt64.ofNat (10 ^ 19 / 10 ^ j))) dV (.u32 (UInt32.ofNat j)) (.bool (stv v.toNat j))).set
          "d" (.u64 dd))
          (.bin .lor (.rd (.var "st")) (.bin .lor (.bin .ne (.rd (.var "d")) (.lit (.u64 0)))
            (.bin .eq (.rd (.var "p")) (.lit (.u64 1)))))
          (.bool (decide (v.toNat / 10 ^ (19 - j) ≠ 0 ∨ j = 19))) := by
        rw [← hcond]
        exact me_lor (ev_var rfl) (me_lor (me_bin (o := .ne) (by decide) (by decide) (ev_var rfl) rfl rfl)
          (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl) rfl rfl))
      have hpd : (UInt64.ofNat (10 ^ 19 / 10 ^ j) / 10) = UInt64.ofNat (10 ^ 19 / 10 ^ (j + 1)) := by
        apply UInt64.toNat_inj.mp
        have e1 : (UInt64.ofNat (10 ^ 19 / 10 ^ j) / 10).toNat = 10 ^ (19 - j) / 10 := by
          rw [UInt64.toNat_div, hP]; rfl
        have e2 : (UInt64.ofNat (10 ^ 19 / 10 ^ (j + 1))).toNat = 10 ^ 19 / 10 ^ (j + 1) := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
        rw [e1, e2, show 10 ^ (j + 1) = 10 ^ j * 10 from Nat.pow_succ _ _, ← Nat.div_div_eq_div_mul,
          pow_div_eq hj19]
      have hlen := dig_len v.toNat (show j + 1 ≤ 20 by omega)
      by_cases hc : v.toNat / 10 ^ (19 - j) ≠ 0 ∨ j = 19
      · refine ex_cond (β := true) (hcv.trans (by rw [decide_eq_true hc])) ?_
        simp only [if_true]
        refine ex_blk ?_
        simp only [put1, List.cons_append, List.nil_append]
        have hds := dig_succ (v := v.toNat) hj
        rw [if_pos hc] at hds
        have hl1 : (dig v.toNat (j + 1)).length = (dig v.toNat j).length + 1 := by rw [hds]; simp
        have hlj : pos + (dig v.toNat j).length < bs.length := by omega
        have hk32 : (UInt32.ofNat (pos + (dig v.toNat j).length)).toNat = pos + (dig v.toNat j).length :=
          UInt32.toNat_ofNat_of_lt' (show pos + (dig v.toNat j).length < 4294967296 by omega)
        have hbyte : ((dd + 48 : UInt64)).toUInt8 = UInt8.ofNat (v.toNat / 10 ^ (19 - j) % 10 + 48) := by
          apply UInt8.toNat_inj.mp
          have : dd.toNat < 10 := by rw [hdv]; omega
          simp; omega
        refine ex_cons (x_set_didx (x := "out") (i := "pos") rfl hQ' rfl
          (by rw [hk32, List.length_map, wr_length (by omega)]; exact hlj)
          (me_cast (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl)
            (show evalCast .u8 (.u64 (dd + 48)) = .ok (.u8 (UInt8.ofNat (v.toNat / 10 ^ (19 - j) % 10 + 48)))
              by rw [← hbyte]; rfl))) ?_
        refine ex_cons (x_set_var rfl (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
        refine ex_cons (x_set_var rfl rfl) ?_
        refine ex_cons (x_set_var rfl (me_bin (o := .div) (w := .u64 (UInt64.ofNat (10 ^ 19 / 10 ^ j) / 10))
          (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin, evalDivMod]))) ?_
        refine ex_nil ⟨rfl, wrM m' Q (.arr (((wr bs pos (dig v.toNat j)).map Value.u8).set
          (UInt32.ofNat (pos + (dig v.toNat j).length)).toNat
          (.u8 (UInt8.ofNat (v.toNat / 10 ^ (19 - j) % 10 + 48))))), .u64 dd, .u32 (UInt32.ofNat j),
          ?_, ?_, pwrites_wrM hW rfl _⟩
        · rw [hpd, stv_succ hj, decide_eq_true hc, hds]
          simp only [List.length_append, List.length_singleton]
          have : UInt32.ofNat (pos + (dig v.toNat j).length) + UInt32.ofNat 1 = UInt32.ofNat (pos + ((dig v.toNat j).length + 1)) := by
            apply UInt32.toNat_inj.mp
            rw [u32_add_toNat (by rw [hk32]; simp; omega), hk32]
            simp; omega
          rw [this]; rfl
        · rw [readMem_wrM_self hQ', hds, ← wr_snoc hlj, ← List.map_set, hk32]
      · refine ex_cond (β := false) (hcv.trans (by rw [decide_eq_false hc])) ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        refine ex_cons (x_set_var rfl (me_bin (o := .div) (w := .u64 (UInt64.ofNat (10 ^ 19 / 10 ^ j) / 10))
          (by decide) (by decide) (ev_var rfl) rfl (by simp [evalBin, evalDivMod]))) ?_
        have hds := dig_succ (v := v.toNat) hj
        rw [if_neg hc] at hds
        refine ex_nil ⟨rfl, m', .u64 dd, .u32 (UInt32.ofNat j), ?_, by rw [hds]; exact hQ', hW⟩
        rw [hpd, stv_succ hj, hds]
        have hs : stv v.toNat j = decide (v.toNat / 10 ^ (19 - j) ≠ 0 ∨ j = 19) := by
          simp only [stv, hn, show ¬ j = 20 by omega, decide_false, Bool.or_false]
          have : v.toNat / 10 ^ (19 - j) = 0 := by omega
          simp [this, show ¬ j = 19 by omega]
        rw [← hs]; rfl
    · obtain ⟨m', dV, jV, rfl, hQ', hW⟩ := hI
      rw [toStore_setLocal]
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      simp only [dig, if_true] at hQ' ⊢
      exact ⟨rfl, hQ', hW⟩)
  exact ⟨m', by rw [hc, h1], h2, h3⟩

/-- Writing `u` then `w` right after it is writing `u ++ w`. -/
theorem wr_wr {bs : List UInt8} {pos : Nat} {u w : List UInt8} (h : pos + u.length + w.length ≤ bs.length) :
    wr (wr bs pos u) (pos + u.length) w = wr bs pos (u ++ w) := by
  unfold wr
  have hT : (bs.take pos ++ u).length = pos + u.length := by simp; omega
  have e1 : (bs.take pos ++ u ++ bs.drop (pos + u.length)).take (pos + u.length) = bs.take pos ++ u :=
    List.take_left' hT
  have e2 : (bs.take pos ++ u ++ bs.drop (pos + u.length)).drop (pos + u.length + w.length)
      = bs.drop (pos + u.length + w.length) := by
    rw [← List.drop_drop, List.drop_left' hT, List.drop_drop]
  rw [e1, e2]
  simp [List.append_assoc, Nat.add_assoc]

def iFrame (Q : Path) (posV vV rV : Value) : Env :=
  [("out", .ptr Q), ("pos", posV), ("v", vV), ("r", rV)]

/-- **`ssim_put_i64`, as a call**: the two's complement `v` in signed
decimal (`i64Str`) at `pos`; only the line written. -/
theorem putI64_spec {d : Nat} (hlk : lookupFun q "ssim_put_i64" = .ok putI64Def)
    (hlk64 : lookupFun q "ssim_put_u64" = .ok putU64Def)
    {m : Mem} {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8)))
    {pos : Nat} {v : UInt64} (hpos : pos + (i64Str v).length ≤ bs.length) (hb : bs.length < 4294967296) :
    ∃ m', callAt q (d + 1) m "ssim_put_i64" [.ptr Q, .u32 (UInt32.ofNat pos), .u64 v]
        = .ok (m', some (.u32 (UInt32.ofNat (pos + (i64Str v).length)))) ∧
      readMem m' Q = some (.arr ((wr bs pos (i64Str v)).map .u8)) ∧ PWrites (· = Q) m m' := by
  have hv := UInt64.toNat_lt v
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d + 1) (args := [.ptr Q, .u32 (UInt32.ofNat pos), .u64 v])
    (fr := iFrame Q (.u32 (UInt32.ofNat pos)) (.u64 v) (.u32 0))
    (R := fun m' rv => rv = some (.u32 (UInt32.ofNat (pos + (i64Str v).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos (i64Str v)).map .u8)) ∧ PWrites (· = Q) m m')
    hlk rfl rfl (by
    have hcmp : decide ((9223372036854775808 : UInt64) ≤ v) = decide (2 ^ 63 ≤ v.toNat) := by
      simp [UInt64.le_iff_toNat_le]
    by_cases hneg : 2 ^ 63 ≤ v.toNat
    · have hi : i64Str v = 45 :: decStr (2 ^ 64 - v.toNat) := by
        unfold i64Str; rw [if_neg (by omega)]
      rw [hi] at hpos ⊢
      simp only [List.length_cons] at hpos ⊢
      refine ex_cond (β := true) (me_bin (o := .le) (by decide) (by decide) rfl (ev_var rfl)
        (by simp only [evalBin]; rw [hcmp, decide_eq_true hneg])) ?_
      simp only [if_true]
      refine ex_blk ?_
      simp only [put1, List.cons_append, List.nil_append]
      have hp32 : (UInt32.ofNat pos).toNat = pos := UInt32.toNat_ofNat_of_lt' (show pos < 4294967296 by omega)
      refine ex_cons (x_set_didx (x := "out") (i := "pos") rfl hQ rfl
        (by rw [hp32, List.length_map]; omega) rfl) ?_
      refine ex_cons (x_set_var rfl (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
      refine ex_cons (x_set_var rfl (me_bin (o := .sub) (by decide) (by decide) rfl (ev_var rfl) rfl)) ?_
      have hpos1 : UInt32.ofNat pos + UInt32.ofNat 1 = UInt32.ofNat (pos + 1) := by
        apply UInt32.toNat_inj.mp
        rw [u32_add_toNat (by rw [hp32]; simp; omega), hp32]; simp; omega
      have hneg' : (0 - v).toNat = 2 ^ 64 - v.toNat := by
        rw [UInt64.toNat_sub, UInt64.toNat_zero]; omega
      have hbs1 : (bs.map Value.u8).set pos (.u8 (UInt8.ofNat 45)) = (wr bs pos [45]).map Value.u8 := by
        have := wr_snoc (bs := bs) (pos := pos) (w := []) (by simp; omega) 45
        simp only [List.length_nil, Nat.add_zero, wr_nil, List.nil_append] at this
        rw [← this, List.map_set]; rfl
      rw [hp32, hbs1]
      have hQ1 := readMem_wrM_self hQ (.arr ((wr bs pos [45]).map Value.u8))
      have hl1 : (wr bs pos [45]).length = bs.length := wr_length (by simp; omega)
      obtain ⟨m2, hc2, hQ2, hW2⟩ := putU64_spec (q := q) (d := d) hlk64 hQ1 (pos := pos + 1) (v := 0 - v)
        (by rw [hneg', hl1]; omega) (by omega)
      refine ex_cons (x_call_some (x := "r") rfl
        (mapM_evalExpr_cons (ev_var rfl) (mapM_evalExpr_cons (by rw [hpos1]; exact ev_var rfl)
          (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil))) hc2) ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      simp only [Mem.toStore_toMem]
      refine ⟨?_, ?_, (pwrites_wrM (PWrites.refl (fun x => x = Q) m) rfl _).trans hW2⟩
      · simp only [outV]; rw [hneg', Nat.add_assoc, Nat.add_comm 1]
      · rw [hQ2, hneg', show pos + 1 = pos + [(45 : UInt8)].length from rfl,
          wr_wr (by simp only [List.length_singleton]; omega)]; rfl
    · have hi : i64Str v = decStr v.toNat := by unfold i64Str; rw [if_pos (by omega)]
      rw [hi] at hpos ⊢
      refine ex_cond (β := false) (me_bin (o := .le) (by decide) (by decide) rfl (ev_var rfl)
        (by simp only [evalBin]; rw [hcmp, decide_eq_false hneg])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      obtain ⟨m2, hc2, hQ2, hW2⟩ := putU64_spec (q := q) (d := d) hlk64 hQ (pos := pos) (v := v) hpos hb
      refine ex_cons (x_call_some (x := "r") rfl
        (mapM_evalExpr_cons (ev_var rfl) (mapM_evalExpr_cons (ev_var rfl)
          (mapM_evalExpr_cons (ev_var rfl) mapM_evalExpr_nil))) hc2) ?_
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      exact ⟨rfl, hQ2, hW2⟩)
  exact ⟨m', by rw [hc, h1], h2, h3⟩

def sFrame' (Q : Path) (posV sV nV iV kV : Value) : Env :=
  [("out", .ptr Q), ("pos", posV), ("s", sV), ("n", nV), ("i", iV), ("k", kV)]

theorem readMem_keepQ {m m' : Mem} {Q P : Path} (h : PWrites (· = Q) m m') (hap : Q.overlaps P = false)
    {v : Value} (hP : readMem m P = some v) : readMem m' P = some v := by
  rw [h.2 P (fun w hw => hw ▸ hap) (by rw [hP]; rfl), hP]

/-- **`ssim_put_str`, as a call**: the span's bytes at `pos`, or `""` for
an empty span (`strOut`); only the line written. The span's array is apart
from the line. -/
theorem putStr_spec {d : Nat} (hlk : lookupFun q "ssim_put_str" = .ok putStrDef)
    {m : Mem} {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8)))
    {P : Path} {src : List UInt8} {a n : Nat} (hS : readMem m P = some (.arr (src.map .u8)))
    (hin : a + n ≤ src.length) (hn : n < 4294967296) (hap : Q.overlaps P = false)
    {pos : Nat} (hpos : pos + (strOut (Amcc.Gen.SpanLib.win src a n)).length ≤ bs.length)
    (hb : bs.length < 4294967296) :
    ∃ m', callAt q d m "ssim_put_str" [.ptr Q, .u32 (UInt32.ofNat pos), .span P a n]
        = .ok (m', some (.u32 (UInt32.ofNat (pos + (strOut (Amcc.Gen.SpanLib.win src a n)).length)))) ∧
      readMem m' Q = some (.arr ((wr bs pos (strOut (Amcc.Gen.SpanLib.win src a n))).map .u8)) ∧
      PWrites (· = Q) m m' := by
  have hwl := Amcc.View.SpanLib.win_length hin
  have hp32 : (UInt32.ofNat pos).toNat = pos := UInt32.toNat_ofNat_of_lt' (show pos < 4294967296 by omega)
  have hn32 : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d) (m := m) (args := [.ptr Q, .u32 (UInt32.ofNat pos), .span P a n])
    (fr := sFrame' Q (.u32 (UInt32.ofNat pos)) (.span P a n) (.u32 0) (.u32 0) (.u32 0))
    (R := fun m' rv => rv = some (.u32 (UInt32.ofNat (pos + (strOut (Amcc.Gen.SpanLib.win src a n)).length))) ∧
      readMem m' Q = some (.arr ((wr bs pos (strOut (Amcc.Gen.SpanLib.win src a n))).map .u8)) ∧
      PWrites (· = Q) m m')
    hlk rfl rfl (by
    refine ex_cons (x_set_var rfl (me_spanLen (ev_var rfl))) ?_
    by_cases h0 : n = 0
    · subst h0
      have hw0 : Amcc.Gen.SpanLib.win src a 0 = [] := by simp [Amcc.Gen.SpanLib.win]
      rw [hw0] at hpos ⊢
      simp only [strOut, if_true, List.length_cons, List.length_nil] at hpos ⊢
      have hq1 : pos + 1 < 4294967296 := by omega
      have hq1' : (UInt32.ofNat (pos + 1)).toNat = pos + 1 := UInt32.toNat_ofNat_of_lt' hq1
      refine ex_cond (β := true) (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl) rfl rfl) ?_
      simp only [if_true]
      refine ex_blk ?_
      simp only [put1, List.cons_append, List.nil_append]
      refine ex_cons (x_set_didx (x := "out") (i := "pos") rfl hQ rfl
        (by rw [hp32, List.length_map]; omega) rfl) ?_
      refine ex_cons (x_set_var rfl (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
      have hpos1 : UInt32.ofNat pos + UInt32.ofNat 1 = UInt32.ofNat (pos + 1) := by
        apply UInt32.toNat_inj.mp
        rw [u32_add_toNat (by rw [hp32]; simp; omega), hp32]; simp; omega
      have hpos2 : UInt32.ofNat (pos + 1) + UInt32.ofNat 1 = UInt32.ofNat (pos + 2) := by
        apply UInt32.toNat_inj.mp
        rw [u32_add_toNat (by rw [hq1']; simp; omega), hq1']; simp; omega
      have hQ1 := readMem_wrM_self hQ (.arr ((bs.map Value.u8).set (UInt32.ofNat pos).toNat (.u8 (UInt8.ofNat 34))))
      rw [hpos1]
      have hl1 : (UInt32.ofNat (pos + 1)).toNat < ((bs.map Value.u8).set (UInt32.ofNat pos).toNat
          (.u8 (UInt8.ofNat 34))).length := by
        rw [hq1']; simp; omega
      refine ex_cons (x_set_didx (x := "out") (i := "pos") rfl hQ1 rfl hl1 rfl) ?_
      refine ex_cons (x_set_var rfl (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) rfl rfl)) ?_
      rw [hpos2]
      refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
      simp only [Mem.toStore_toMem]
      refine ⟨rfl, ?_, pwrites_wrM (pwrites_wrM (PWrites.refl (fun x => x = Q) m) rfl _) rfl _⟩
      rw [readMem_wrM_self hQ1, hp32, hq1']
      have e1 := wr_snoc (bs := bs) (pos := pos) (w := []) (by simp; omega) (UInt8.ofNat 34)
      have e2 := wr_snoc (bs := bs) (pos := pos) (w := [UInt8.ofNat 34]) (by simp; omega) (UInt8.ofNat 34)
      simp only [List.length_nil, Nat.add_zero, wr_nil, List.nil_append, List.length_singleton,
        List.singleton_append] at e1 e2
      rw [← List.map_set, e1, ← List.map_set, e2]; rfl
    · have hne : Amcc.Gen.SpanLib.win src a n ≠ [] := by
        intro e; rw [e] at hwl; simp at hwl; omega
      have hso : strOut (Amcc.Gen.SpanLib.win src a n) = Amcc.Gen.SpanLib.win src a n := by
        simp [strOut, hne]
      rw [hso] at hpos ⊢
      rw [hwl] at hpos
      have hne32 : (UInt32.ofNat n == UInt32.ofNat 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; have := congrArg UInt32.toNat e; rw [hn32] at this; simp at this; omega
      refine ex_cond (β := false) (me_bin (o := .eq) (by decide) (by decide) (ev_var rfl) rfl
        (by simp only [evalBin, hne32])) ?_
      simp only [Bool.false_eq_true, if_false]
      refine ex_cons rfl ?_
      refine ex_forN_inv (n := n) (by rw [evalIndex_var rfl, hn32])
        (fun i σ => ∃ m' iV kV, σ = m'.toStore (sFrame' Q (.u32 (UInt32.ofNat pos)) (.span P a n)
            (.u32 (UInt32.ofNat n)) iV kV) ∧
          readMem m' Q = some (.arr ((wr bs pos ((Amcc.Gen.SpanLib.win src a n).take i)).map .u8)) ∧
          PWrites (· = Q) m m')
        (fun i σ hi hI => ?_) ⟨m, .u32 0, .u32 0, rfl, by simp [wr_nil, hQ], PWrites.refl _ _⟩
        (fun σ hI => ?_)
      · obtain ⟨m', iV, kV, rfl, hQ', hW⟩ := hI
        rw [toStore_setLocal]
        have hS' := readMem_keepQ hW hap hS
        have hi32 : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
        have hk : UInt32.ofNat pos + UInt32.ofNat i = UInt32.ofNat (pos + i) := by
          apply UInt32.toNat_inj.mp
          rw [u32_add_toNat (by rw [hp32, hi32]; omega), hp32, hi32]
          exact (UInt32.toNat_ofNat_of_lt' (show pos + i < 4294967296 by omega)).symm
        have hk32 : (UInt32.ofNat (pos + i)).toNat = pos + i :=
          UInt32.toNat_ofNat_of_lt' (show pos + i < 4294967296 by omega)
        refine ex_cons (x_set_var rfl (me_bin (o := .add) (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl)) ?_
        rw [hk]
        have htl : ((Amcc.Gen.SpanLib.win src a n).take i).length = i := by simp [hwl]; omega
        have hlt : pos + ((Amcc.Gen.SpanLib.win src a n).take i).length < bs.length := by rw [htl]; omega
        refine ex_cons (x_set_didx (x := "out") (i := "k") rfl hQ' rfl
          (by rw [hk32, List.length_map, wr_length (by omega)]; omega)
          (me_spanAt (ev_var rfl) (ev_var rfl) hS' hin (by rw [hi32]; omega))) ?_
        refine ex_nil ⟨rfl, _, .u32 (UInt32.ofNat i), .u32 (UInt32.ofNat (pos + i)), rfl, ?_,
          pwrites_wrM hW rfl _⟩
        rw [readMem_wrM_self hQ', hk32, hi32]
        have hget : (Amcc.Gen.SpanLib.win src a n)[i]? = some (Amcc.View.byteAt src (a + i)) :=
          Amcc.View.SpanLib.win_getElem? hin hi
        rw [List.take_add_one, hget, Option.toList_some, ← wr_snoc hlt, htl, ← List.map_set]
      · obtain ⟨m', iV, kV, rfl, hQ', hW⟩ := hI
        rw [toStore_setLocal]
        refine ex_ret (by simp only [execAt, bind, Except.bind]; rfl) ?_
        simp only [Mem.toStore_toMem]
        rw [List.take_of_length_le (Nat.le_of_eq hwl)] at hQ'
        refine ⟨?_, hQ', hW⟩
        have : UInt32.ofNat pos + UInt32.ofNat n = UInt32.ofNat (pos + n) := by
          apply UInt32.toNat_inj.mp
          rw [u32_add_toNat (by rw [hp32, hn32]; omega), hp32, hn32]
          exact (UInt32.toNat_ofNat_of_lt' (show pos + n < 4294967296 by omega)).symm
        simp only [outV, hwl, this])
  exact ⟨m', by rw [hc, h1], h2, h3⟩

/-! ## `C_Print` -/

/-- Locals that agree except at `_p`. -/
def AgreeP (loc loc' : Env) : Prop := ∀ y, y ≠ "_p" → loc'.get? y = loc.get? y

theorem AgreeP.refl (loc : Env) : AgreeP loc loc := fun _ _ => rfl

theorem AgreeP.trans {a b c : Env} (h1 : AgreeP a b) (h2 : AgreeP b c) : AgreeP a c :=
  fun y hy => (h2 y hy).trans (h1 y hy)

theorem AgreeP.set (loc : Env) (v : Value) : AgreeP loc (loc.set "_p" v) :=
  fun _ hy => Env.get?_set_ne loc hy v

theorem u32_succ {k : Nat} (hk : k + 1 < 4294967296) :
    UInt32.ofNat k + UInt32.ofNat 1 = UInt32.ofNat (k + 1) := by
  apply UInt32.toNat_inj.mp
  rw [u32_add_toNat (by rw [UInt32.toNat_ofNat_of_lt' (show k < 4294967296 by omega)]; simp; omega),
    UInt32.toNat_ofNat_of_lt' (show k < 4294967296 by omega),
    UInt32.toNat_ofNat_of_lt' hk]
  rfl

/-- **Fixed bytes into the line**: `putBytes bytes` writes them at `_p` and
advances it. -/
theorem putBytes_ex {c : Cl} {Q : Path} {bs : List UInt8} (hbl : bs.length < 4294967296)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (bytes acc : List UInt8) (m : Mem) (loc : Env), loc.get? "out" = some (.ptr Q) →
      loc.get? "_p" = some (.u32 (UInt32.ofNat acc.length)) →
      readMem m Q = some (.arr ((wr bs 0 acc).map .u8)) → acc.length + bytes.length ≤ bs.length →
      (∀ m' loc', readMem m' Q = some (.arr ((wr bs 0 (acc ++ bytes)).map .u8)) → PWrites (· = Q) m m' →
        AgreeP loc loc' → loc'.get? "_p" = some (.u32 (UInt32.ofNat (acc ++ bytes).length)) →
        Ex q c rest (m'.toStore loc') Qp) →
      Ex q c (putBytes bytes ++ rest) (m.toStore loc) Qp := by
  intro bytes
  induction bytes with
  | nil =>
    intro acc m loc hout hp hQ _ k
    simp only [putBytes, List.flatMap_nil, List.nil_append]
    exact k m loc (by simpa using hQ) (PWrites.refl _ _) (AgreeP.refl _) (by simpa using hp)
  | cons b bytes ih =>
    intro acc m loc hout hp hQ hlen k
    simp only [putBytes, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    have ha32 : (UInt32.ofNat acc.length).toNat = acc.length :=
      UInt32.toNat_ofNat_of_lt' (show acc.length < 4294967296 by simp at hlen; omega)
    have hlt : 0 + acc.length < bs.length := by simp at hlen; omega
    refine ex_cons (x_set_didx (x := "out") (i := "_p") hout hQ hp
      (by rw [ha32, List.length_map, wr_length (by omega)]; omega) rfl) ?_
    refine ex_cons (x_set_var hp (me_bin (o := .add) (by decide) (by decide) (ev_var hp) rfl rfl)) ?_
    rw [u32_succ (by simp at hlen; omega)]
    have hset : ((wr bs 0 acc).map Value.u8).set (UInt32.ofNat acc.length).toNat (.u8 b)
        = (wr bs 0 (acc ++ [b])).map Value.u8 := by
      rw [ha32, ← List.map_set, show acc.length = 0 + acc.length by omega, wr_snoc hlt]
    rw [hset]
    have hQ1 := readMem_wrM_self hQ (.arr ((wr bs 0 (acc ++ [b])).map Value.u8))
    exact ih (acc ++ [b]) _ _ (by rw [Env.get?_set_ne _ (by decide)]; exact hout)
      (by rw [Env.get?_set_self, hp]; simp) hQ1 (by simp at hlen ⊢; omega)
      (fun m' loc' h1 h2 h3 h4 => k m' loc' (by simpa using h1)
        ((pwrites_wrM (PWrites.refl (fun x => x = Q) m) rfl _).trans h2)
        ((AgreeP.set loc _).trans h3) (by simpa using h4))

/-- The library functions the generated printers call. -/
structure Printers (q : Program) : Prop where
  u64 : lookupFun q "ssim_put_u64" = .ok putU64Def
  i64 : lookupFun q "ssim_put_i64" = .ok putI64Def
  str : lookupFun q "ssim_put_str" = .ok putStrDef
  unsafeF : lookupFun q "ssim_find_unsafe" = .ok findUnsafeDef

theorem rdP_keepQ {m m' : Mem} {Q o : Path} (h : PWrites (· = Q) m m') (hap : o.overlaps Q = false)
    {c : Ident} {v : Value} (hr : rdP m o c = some v) : rdP m' o c = some v := by
  unfold rdP at hr ⊢
  refine readMem_keepQ h ?_ hr
  rw [CSubset.overlaps_symm]; exact fldPath_apart hap c

theorem Rep_keepQ {m m' : Mem} {Q o : Path} (h : PWrites (· = Q) m m') (hap : o.overlaps Q = false)
    {c : Ident} {N : Nat} {w : List UInt8} (hR : Amcc.Gen.Smallstr.Rep c N m o w) :
    Amcc.Gen.Smallstr.Rep c N m' o w := by
  obtain ⟨bs, k, h1, h2, h3, h4⟩ := hR
  exact ⟨bs, k, rdP_keepQ h hap h1, rdP_keepQ h hap h2, h3, h4⟩

/-- The string field `c` as a span: its array, from `0`, its count. -/
theorem me_strSpan {m : Mem} {loc : Env} {o : Path} {owner c : Ident} {N : Nat} {w : List UInt8}
    (hrow : loc.get? "row" = some (.ptr o)) (hR : Amcc.Gen.Smallstr.Rep c N m o w) :
    ∃ bsf, rdP m o c = some (.arr (bsf.map .u8)) ∧ bsf.length = N + 1 ∧ w.length ≤ N ∧
      Amcc.Gen.SpanLib.win bsf 0 w.length = w ∧
      ME m loc (strSpan owner c) (.span (fldPath o c) 0 w.length) := by
  obtain ⟨bsf, k, h1, h2, h3, rfl⟩ := hR
  have hwl : (Templates.Smallstr.absRpascal bsf k.toNat).length = k.toNat := by
    simp [Templates.Smallstr.absRpascal]; have := h3.count; have := h3.size; omega
  refine ⟨bsf, h1, h3.size, by rw [hwl]; exact h3.count, ?_, ?_⟩
  · rw [hwl]; simp [Amcc.Gen.SpanLib.win, Templates.Smallstr.absRpascal]
  · have hss : strSpan owner c = .spanOf (.fld (.deref "row") c) (.lit (.u32 (UInt32.ofNat 0)))
        (.cast .u32 (.rd (.fld (.deref "row") (Templates.Smallstr.names owner c).count))) := rfl
    rw [hss]
    have hk : ME m loc (.cast .u32 (.rd (.fld (.deref "row") (Templates.Smallstr.names owner c).count)))
        (.u32 (UInt32.ofNat k.toNat)) := by
      refine me_cast (ev_pq hrow h2) ?_
      simp only [evalCast]; congr 2
      exact UInt32.toNat_inj.mp (by simp)
    unfold ME
    rw [evalExpr_spanOf_ok (Amcc.View.resolve_fld_of_readPath (q := o) (by simpa [Store.getLocal, Mem.toStore] using hrow)
      (readPath_of_readMem h1)) rfl hk, hwl]
    have := spanOfLoc_ok (σ := m.toStore loc) (o := UInt32.ofNat 0) (n := UInt32.ofNat k.toNat)
      (readPath_of_readMem h1) (by
        rw [UInt32.toNat_ofNat_of_lt' (show k.toNat < 4294967296 by have := UInt8.toNat_lt k; omega)]
        simp; have := h3.count; have := h3.size; omega)
    rw [this, UInt32.toNat_ofNat_of_lt' (show k.toNat < 4294967296 by have := UInt8.toNat_lt k; omega)]
    rfl

/-- card `ssim-arrays`: the tail `c` as a span: its array, from `0`, its count. -/
theorem me_tailSpan {m : Mem} {loc : Env} {o : Path} {c : Ident} {K : Nat} {w : List UInt8}
    (hrow : loc.get? "row" = some (.ptr o)) (hR : Amcc.Gen.Varlen.Rep c K m o w) :
    ∃ bsf, rdP m o c = some (.arr (bsf.map .u8)) ∧ bsf.length = K ∧ w.length ≤ K ∧
      Amcc.Gen.SpanLib.win bsf 0 w.length = w ∧
      rdP m o (Amcc.Gen.Smallstr.cntF c) = some (.u32 (UInt32.ofNat w.length)) ∧
      ME m loc (tailSpan c) (.span (fldPath o c) 0 w.length) := by
  obtain ⟨bsf, k, h1, h2, hl, hk, rfl⟩ := hR
  have hwl : (bsf.take k.toNat).length = k.toNat := by simp; omega
  refine ⟨bsf, h1, hl, by rw [hwl]; exact hk, ?_, by rw [hwl, UInt32.ofNat_toNat]; exact h2, ?_⟩
  · rw [hwl]; simp [Amcc.Gen.SpanLib.win]
  · have hss : tailSpan c = .spanOf (.fld (.deref "row") c) (.lit (.u32 (UInt32.ofNat 0)))
        (.rd (.fld (.deref "row") (Amcc.Gen.Smallstr.cntF c))) := rfl
    rw [hss]
    unfold ME
    rw [evalExpr_spanOf_ok (Amcc.View.resolve_fld_of_readPath (q := o) (by simpa [Store.getLocal, Mem.toStore] using hrow)
      (readPath_of_readMem h1)) rfl (ev_pq hrow h2), hwl]
    have := spanOfLoc_ok (σ := m.toStore loc) (o := UInt32.ofNat 0) (n := k)
      (readPath_of_readMem h1) (by simp; omega)
    rw [this]
    rfl

theorem FldRep_keepQ {m m' : Mem} {Q o : Path} (h : PWrites (· = Q) m m') (hap : o.overlaps Q = false)
    {f : Fld} {v : Val} (hF : FldRep m o f v) : FldRep m' o f v := by
  unfold FldRep at hF ⊢
  split at hF
  · obtain ⟨w, hv, hR⟩ := hF; exact ⟨w, hv, Rep_keepQ h hap hR⟩
  · obtain ⟨w, hv, bs, k, h1, h2, h3, h4⟩ := hF
    exact ⟨w, hv, bs, k, rdP_keepQ h hap h1, rdP_keepQ h hap h2, h3, h4⟩
  · obtain ⟨w, hv, h1, h2, h3⟩ := hF; exact ⟨w, hv, h1, h2, rdP_keepQ h hap h3⟩
  · obtain ⟨hv, x, hx, hr⟩ := hF; exact ⟨hv, x, hx, rdP_keepQ h hap hr⟩

theorem me_condE {m : Mem} {loc : Env} {c a b : Expr} {β : Bool} {va vb : Value}
    (hc : ME m loc c (.bool β)) (ha : ME m loc a va) (hb : ME m loc b vb) :
    ME m loc (.cond c a b) (if β then va else vb) := by
  unfold ME at *
  cases β <;> simp only [evalExpr, hc, bind, Except.bind, ha, hb] <;> rfl

/-- A number field's printing: `ssim_put_u64` on the field's value as `u64`. -/
theorem putNum_ex (hP : Printers q) {d : Nat} {m : Mem} {Q : Path} {bs : List UInt8} {loc : Env}
    {acc : List UInt8} {e : Expr} {n : Nat} (hn : n < 2 ^ 64)
    (he : ME m loc e (.u64 (UInt64.ofNat n)))
    (hout : loc.get? "out" = some (.ptr Q)) (hp : loc.get? "_p" = some (.u32 (UInt32.ofNat acc.length)))
    (hQ : readMem m Q = some (.arr ((wr bs 0 acc).map .u8)))
    (hlen : acc.length + (decStr n).length ≤ bs.length) (hbl : bs.length < 4294967296)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop}
    (k : ∀ m' loc', readMem m' Q = some (.arr ((wr bs 0 (acc ++ decStr n)).map .u8)) → PWrites (· = Q) m m' →
      AgreeP loc loc' → loc'.get? "_p" = some (.u32 (UInt32.ofNat (acc ++ decStr n).length)) →
      Ex q (cl q (d + 2)) rest (m'.toStore loc') Qp) :
    Ex q (cl q (d + 2)) (.call (some "_p") "ssim_put_u64" [.rd (.var "out"), .rd (.var "_p"), e] :: rest)
      (m.toStore loc) Qp := by
  have hnn : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  have hl1 : (wr bs 0 acc).length = bs.length := wr_length (by simp at hlen ⊢; omega)
  obtain ⟨m', hc, hQ', hW⟩ := putU64_spec (q := q) (d := d + 1) hP.u64 hQ (pos := acc.length)
    (v := UInt64.ofNat n) (by rw [hnn, hl1]; exact hlen) (by rw [hl1]; exact hbl)
  refine ex_cons (x_call_some (x := "_p") hp (mapM_evalExpr_cons (ev_var hout)
    (mapM_evalExpr_cons (ev_var hp) (mapM_evalExpr_cons he mapM_evalExpr_nil))) hc) ?_
  rw [hnn] at hQ' ⊢
  rw [show acc.length = 0 + acc.length by omega, wr_wr (by simp; omega)] at hQ'
  exact k m' _ hQ' hW (AgreeP.set loc _) (by rw [Env.get?_set_self, hp]; simp)

/-- `  name:` and the field's value. -/
def piece (f : Fld) (v : Val) : List UInt8 := [32, 32] ++ f.name ++ [58] ++ printVal v

/-- **One field printed**: `  name:value` at `_p`, `_p` advanced. -/
theorem printField_ex (hP : Printers q) {d : Nat} {owner : Ident} {f : Fld} {v : Val} {m : Mem} {o Q : Path}
    {bs : List UInt8} {loc : Env} {acc : List UInt8} (hF : FldRep m o f v) (hsafe : unsafeVal v = false)
    (hap : o.overlaps Q = false) (hbl : bs.length < 4294967296)
    (hrow : loc.get? "row" = some (.ptr o)) (hout : loc.get? "out" = some (.ptr Q))
    (hp : loc.get? "_p" = some (.u32 (UInt32.ofNat acc.length)))
    (hQ : readMem m Q = some (.arr ((wr bs 0 acc).map .u8)))
    (hlen : acc.length + (piece f v).length ≤ bs.length)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop}
    (k : ∀ m' loc', readMem m' Q = some (.arr ((wr bs 0 (acc ++ piece f v)).map .u8)) → PWrites (· = Q) m m' →
      AgreeP loc loc' → loc'.get? "_p" = some (.u32 (UInt32.ofNat (acc ++ piece f v).length)) →
      Ex q (cl q (d + 2)) rest (m'.toStore loc') Qp) :
    Ex q (cl q (d + 2)) (printField owner f ++ rest) (m.toStore loc) Qp := by
  unfold printField
  rw [List.append_assoc]
  refine putBytes_ex hbl ([32, 32] ++ f.name ++ [58]) acc m loc hout hp hQ
    (by simp [piece] at hlen ⊢; omega) (fun m1 loc1 hQ1 hW1 hA1 hp1 => ?_)
  have hF1 := FldRep_keepQ hW1 hap hF
  have hrow1 : loc1.get? "row" = some (.ptr o) := by rw [hA1 _ (by decide)]; exact hrow
  have hout1 : loc1.get? "out" = some (.ptr Q) := by rw [hA1 _ (by decide)]; exact hout
  have hpc : piece f v = ([32, 32] ++ f.name ++ [58]) ++ printVal v := rfl
  have hlen1 : (acc ++ ([32, 32] ++ f.name ++ [58])).length + (printVal v).length ≤ bs.length := by
    simp [piece] at hlen ⊢; omega
  have kk : ∀ m' loc', readMem m' Q = some (.arr ((wr bs 0 ((acc ++ ([32, 32] ++ f.name ++ [58])) ++
      printVal v)).map .u8)) → PWrites (· = Q) m1 m' → AgreeP loc1 loc' →
      loc'.get? "_p" = some (.u32 (UInt32.ofNat ((acc ++ ([32, 32] ++ f.name ++ [58])) ++ printVal v).length)) →
      Ex q (cl q (d + 2)) rest (m'.toStore loc') Qp := fun m' loc' h1 h2 h3 h4 =>
    k m' loc' (by rw [hpc, ← List.append_assoc]; exact h1) (hW1.trans h2) (hA1.trans h3)
      (by rw [hpc, ← List.append_assoc]; exact h4)
  generalize hH : acc ++ ([32, 32] ++ f.name ++ [58]) = H at hQ1 hp1 hlen1 kk
  cases hk : f.kind with
  | u8 =>
    simp only [FldRep, hk] at hF1
    obtain ⟨hv, x, hx, hr⟩ := hF1
    cases v <;> simp only [ValidV] at hv <;> simp only [scalarOf] at hx
    next n =>
    cases hx
    refine putNum_ex hP (n := n) (by omega) (me_cast (ev_pq hrow1 hr) ?_) hout1 hp1 hQ1 hlen1 hbl kk
    simp only [evalCast]; congr 2
    apply UInt64.toNat_inj.mp; simp; omega
  | u32 =>
    simp only [FldRep, hk] at hF1
    obtain ⟨hv, x, hx, hr⟩ := hF1
    cases v <;> simp only [ValidV] at hv <;> simp only [scalarOf] at hx
    next n =>
    cases hx
    refine putNum_ex hP (n := n) (by omega) (me_cast (ev_pq hrow1 hr) ?_) hout1 hp1 hQ1 hlen1 hbl kk
    simp only [evalCast]; congr 2
    apply UInt64.toNat_inj.mp; simp; omega
  | u64 =>
    simp only [FldRep, hk] at hF1
    obtain ⟨hv, x, hx, hr⟩ := hF1
    cases v <;> simp only [ValidV] at hv <;> simp only [scalarOf] at hx
    next n =>
    cases hx
    exact putNum_ex hP (n := n) hv (ev_pq hrow1 hr) hout1 hp1 hQ1 hlen1 hbl kk
  | i64 =>
    simp only [FldRep, hk] at hF1
    obtain ⟨hv, x, hx, hr⟩ := hF1
    cases v <;> simp only [ValidV] at hv <;> simp only [scalarOf] at hx
    next i =>
    cases hx
    have hl1 : (wr bs 0 H).length = bs.length :=
      wr_length (by simp [printVal] at hlen1 ⊢; omega)
    obtain ⟨m', hc, hQ', hW⟩ := putI64_spec (q := q) (d := d) hP.i64 hP.u64 hQ1
      (pos := H.length) (v := wordOfInt i)
      (by rw [hl1]; exact hlen1) (by rw [hl1]; exact hbl)
    refine ex_cons (x_call_some (x := "_p") hp1 (mapM_evalExpr_cons (ev_var hout1)
      (mapM_evalExpr_cons (ev_var hp1) (mapM_evalExpr_cons (ev_pq hrow1 hr) mapM_evalExpr_nil))) hc) ?_
    rw [show H.length = 0 + H.length
      by omega, wr_wr (by simp [printVal] at hlen1 ⊢; omega)] at hQ'
    exact kk m' _ hQ' hW (AgreeP.set loc1 _) (by rw [Env.get?_set_self, hp1]; simp [printVal])
  | bool =>
    simp only [FldRep, hk] at hF1
    obtain ⟨-, x, hx, hr⟩ := hF1
    cases v with
    | bool b =>
      simp only [scalarOf, Option.some.injEq] at hx
      subst hx
      have hlt : 0 + H.length < bs.length := by
        cases b <;> simp [printVal] at hlen1 ⊢ <;> omega
      have ha32 : (UInt32.ofNat H.length).toNat = H.length :=
        UInt32.toNat_ofNat_of_lt' (show H.length < 4294967296 by omega)
      have hbyte : ME m1 loc1 (.cond (.rd (.fld (.deref "row") f.c)) (.lit (.u8 (UInt8.ofNat 89)))
          (.lit (.u8 (UInt8.ofNat 78)))) (.u8 (if b then 89 else 78)) := by
        have := me_condE (m := m1) (loc := loc1) (a := .lit (.u8 (UInt8.ofNat 89)))
          (b := .lit (.u8 (UInt8.ofNat 78))) (ev_pq hrow1 hr) rfl rfl
        cases b <;> exact this
      refine ex_cons (x_set_didx (x := "out") (i := "_p") hout1 hQ1 hp1
        (by rw [ha32, List.length_map, wr_length (by omega)]; omega) hbyte) ?_
      refine ex_cons (x_set_var hp1 (me_bin (o := .add) (by decide) (by decide) (ev_var hp1) rfl rfl)) ?_
      rw [u32_succ (by cases b <;> simp [printVal] at hlen1 ⊢ <;> omega)]
      have hset : ((wr bs 0 H).map Value.u8).set (UInt32.ofNat H.length).toNat (.u8 (if b then 89 else 78))
          = (wr bs 0 (H ++ printVal (.bool b))).map Value.u8 := by
        rw [ha32, ← List.map_set]
        have := wr_snoc hlt (if b then 89 else 78)
        rw [Nat.zero_add] at this
        rw [this]; cases b <;> rfl
      rw [hset]
      exact kk _ _ (readMem_wrM_self hQ1 _) (pwrites_wrM (PWrites.refl (fun x => x = Q) m1) rfl _)
        (AgreeP.set loc1 _) (by rw [Env.get?_set_self, hp1]; cases b <;> simp [printVal])
    | _ => simp [scalarOf] at hx
  | str N =>
    simp only [FldRep, hk] at hF1
    obtain ⟨w, rfl, hR⟩ := hF1
    obtain ⟨bsf, hbsf, hbl', hwN, hwin, hsp⟩ := me_strSpan (owner := owner) hrow1 hR
    have hwp : w.length ≤ (printVal (.str w)).length := by
      simp only [printVal, strOut]; split <;> simp_all
    have hl1 : (wr bs 0 H).length = bs.length :=
      wr_length (by simp [printVal] at hlen1 ⊢; omega)
    obtain ⟨m', hc, hQ', hW⟩ := putStr_spec (q := q) (d := d + 1) hP.str hQ1 (P := fldPath o f.c)
      (src := bsf) (a := 0) (n := w.length) hbsf (by omega) (by omega)
      (by rw [CSubset.overlaps_symm]; exact fldPath_apart hap _)
      (pos := H.length)
      (by rw [hwin, hl1]; exact hlen1) (by rw [hl1]; exact hbl)
    refine ex_cons (x_call_some (x := "_p") hp1 (mapM_evalExpr_cons (ev_var hout1)
      (mapM_evalExpr_cons (ev_var hp1) (mapM_evalExpr_cons hsp mapM_evalExpr_nil))) hc) ?_
    rw [hwin, show H.length = 0 + H.length
      by omega, wr_wr (by simp [printVal] at hlen1 ⊢; omega)] at hQ'
    exact kk m' _ hQ' hW (AgreeP.set loc1 _) (by rw [Env.get?_set_self, hp1, hwin]; simp [printVal])
  | tail N =>
    -- card `ssim-arrays`: `ssim_put_str` on the tail's span
    simp only [FldRep, hk] at hF1
    obtain ⟨w, rfl, hR⟩ := hF1
    obtain ⟨bsf, hbsf, hbl', hwN, hwin, -, hsp⟩ := me_tailSpan hrow1 hR
    have hl1 : (wr bs 0 H).length = bs.length :=
      wr_length (by simp [printVal] at hlen1 ⊢; omega)
    obtain ⟨m', hc, hQ', hW⟩ := putStr_spec (q := q) (d := d + 1) hP.str hQ1 (P := fldPath o f.c)
      (src := bsf) (a := 0) (n := w.length) hbsf (by omega)
      (by have := Amcc.Gen.Varlen.rep_bound hR; omega)
      (by rw [CSubset.overlaps_symm]; exact fldPath_apart hap _)
      (pos := H.length)
      (by rw [hwin, hl1]; exact hlen1) (by rw [hl1]; exact hbl)
    refine ex_cons (x_call_some (x := "_p") hp1 (mapM_evalExpr_cons (ev_var hout1)
      (mapM_evalExpr_cons (ev_var hp1) (mapM_evalExpr_cons hsp mapM_evalExpr_nil))) hc) ?_
    rw [hwin, show H.length = 0 + H.length
      by omega, wr_wr (by simp [printVal] at hlen1 ⊢; omega)] at hQ'
    exact kk m' _ hQ' hW (AgreeP.set loc1 _) (by rw [Env.get?_set_self, hp1, hwin]; simp [printVal])
  | fixed N =>
    -- card `ssim-arrays`: `ssim_put_str` on the whole array
    simp only [FldRep, hk] at hF1
    obtain ⟨w, rfl, rfl, hN, h1⟩ := hF1
    have hsp := me_spanOfFld (loc := loc1) hrow1 h1 (Nat.le_refl _) hN
    have hwin : Amcc.Gen.SpanLib.win w 0 w.length = w := by simp [Amcc.Gen.SpanLib.win]
    have hl1 : (wr bs 0 H).length = bs.length :=
      wr_length (by simp [printVal] at hlen1 ⊢; omega)
    obtain ⟨m', hc, hQ', hW⟩ := putStr_spec (q := q) (d := d + 1) hP.str hQ1 (P := fldPath o f.c)
      (src := w) (a := 0) (n := w.length) h1 (by omega) hN
      (by rw [CSubset.overlaps_symm]; exact fldPath_apart hap _)
      (pos := H.length)
      (by rw [hwin, hl1]; exact hlen1) (by rw [hl1]; exact hbl)
    refine ex_cons (x_call_some (x := "_p") hp1 (mapM_evalExpr_cons (ev_var hout1)
      (mapM_evalExpr_cons (ev_var hp1) (mapM_evalExpr_cons hsp mapM_evalExpr_nil))) hc) ?_
    rw [hwin, show H.length = 0 + H.length
      by omega, wr_wr (by simp [printVal] at hlen1 ⊢; omega)] at hQ'
    exact kk m' _ hQ' hW (AgreeP.set loc1 _) (by rw [Env.get?_set_self, hp1, hwin]; simp [printVal])

/-- **The fields printed in turn.** -/
theorem fields_ex (hP : Printers q) {d : Nat} {owner : Ident} {o Q : Path} {bs : List UInt8}
    (hap : o.overlaps Q = false) (hbl : bs.length < 4294967296)
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (ps : List (Fld × Val)) (acc : List UInt8) (m : Mem) (loc : Env),
      (∀ p ∈ ps, FldRep m o p.1 p.2 ∧ unsafeVal p.2 = false) →
      loc.get? "row" = some (.ptr o) → loc.get? "out" = some (.ptr Q) →
      loc.get? "_p" = some (.u32 (UInt32.ofNat acc.length)) →
      readMem m Q = some (.arr ((wr bs 0 acc).map .u8)) →
      acc.length + (ps.flatMap (fun p => piece p.1 p.2)).length ≤ bs.length →
      (∀ m' loc', readMem m' Q = some (.arr ((wr bs 0 (acc ++ ps.flatMap (fun p => piece p.1 p.2))).map .u8)) →
        PWrites (· = Q) m m' → AgreeP loc loc' →
        loc'.get? "_p" = some (.u32 (UInt32.ofNat (acc ++ ps.flatMap (fun p => piece p.1 p.2)).length)) →
        Ex q (cl q (d + 2)) rest (m'.toStore loc') Qp) →
      Ex q (cl q (d + 2)) ((ps.map Prod.fst).flatMap (printField owner) ++ rest) (m.toStore loc) Qp := by
  intro ps
  induction ps with
  | nil =>
    intro acc m loc _ _ _ hp hQ _ k
    simp only [List.map_nil, List.flatMap_nil, List.nil_append]
    exact k m loc (by simpa using hQ) (PWrites.refl _ _) (AgreeP.refl _) (by simpa using hp)
  | cons p ps ih =>
    intro acc m loc hall hrow hout hp hQ hlen k
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
    have hp0 := hall p List.mem_cons_self
    refine printField_ex hP (d := d) (owner := owner) hp0.1 hp0.2 hap hbl hrow hout hp hQ
      (by simp at hlen ⊢; omega) (fun m1 loc1 hQ1 hW1 hA1 hp1 => ?_)
    refine ih (acc ++ piece p.1 p.2) m1 loc1
      (fun x hx => ⟨FldRep_keepQ hW1 hap (hall x (List.mem_cons_of_mem _ hx)).1,
        (hall x (List.mem_cons_of_mem _ hx)).2⟩)
      (by rw [hA1 _ (by decide)]; exact hrow) (by rw [hA1 _ (by decide)]; exact hout) hp1 hQ1
      (by simp at hlen ⊢; omega) (fun m' loc' h1 h2 h3 h4 => k m' loc' (by simpa using h1) (hW1.trans h2)
        (hA1.trans h3) (by simpa using h4))

theorem Env.get?_set_self' (loc : Env) (x : Ident) (v : Value) {v0 : Value} (h : loc.get? x = some v0) :
    (loc.set x v).get? x = some v := by
  rw [Env.get?_set_self, h]; rfl

/-- Locals that agree except at `_u`. -/
def AgreeU (loc loc' : Env) : Prop := ∀ y, y ≠ "_u" → loc'.get? y = loc.get? y

/-- **The refusal**: the strings are checked first, and a byte `amc` would
quote returns `0` with nothing written. -/
theorem unsafe_ex (hP : Printers q) {d : Nat} {owner : Ident} {o : Path} {m : Mem}
    {rest : List Stmt} {Qp : CSubset.Store → Outcome → Prop} :
    ∀ (ps : List (Fld × Val)) (loc : Env), (∀ p ∈ ps, FldRep m o p.1 p.2) →
      loc.get? "row" = some (.ptr o) → (loc.get? "_u").isSome →
      ((∃ p ∈ ps, unsafeVal p.2 = true) → ∀ loc', Qp (m.toStore loc') (.ret (some (.u32 (UInt32.ofNat 0))))) →
      ((∀ p ∈ ps, unsafeVal p.2 = false) → ∀ loc', AgreeU loc loc' → (loc'.get? "_u").isSome →
        Ex q (cl q (d + 2)) rest (m.toStore loc') Qp) →
      Ex q (cl q (d + 2)) ((ps.map Prod.fst).flatMap (unsafeCheck owner) ++ rest) (m.toStore loc) Qp := by
  intro ps
  induction ps with
  | nil =>
    intro loc _ _ hu _ kc
    simp only [List.map_nil, List.flatMap_nil, List.nil_append]
    exact kc (by simp) loc (fun _ _ => rfl) hu
  | cons p ps ih =>
    intro loc hall hrow hu kr kc
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
    obtain ⟨f, v⟩ := p
    have hF := hall (f, v) List.mem_cons_self
    have kr' : (∃ p ∈ ps, unsafeVal p.2 = true) → ∀ loc', Qp (m.toStore loc') (.ret (some (.u32 (UInt32.ofNat 0)))) :=
      fun ⟨x, hx, hux⟩ => kr ⟨x, List.mem_cons_of_mem _ hx, hux⟩
    unfold unsafeCheck
    cases hk : f.kind with
    | str N =>
      simp only [FldRep, hk] at hF
      obtain ⟨w, rfl, hR⟩ := hF
      obtain ⟨bsf, hbsf, hbl', hwN, hwin, hsp⟩ := me_strSpan (owner := owner) hrow hR
      obtain ⟨bs0, k0, -, hk0, hI, hw0⟩ := hR
      have hwl : w.length = k0.toNat := by
        rw [← hw0]; simp [Templates.Smallstr.absRpascal]; have := hI.count; have := hI.size; omega
      obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp hu
      have hF32 := findP_le (fun c => !isSafe c) w
      have hk32 : k0.toNat < 4294967296 := by have := UInt8.toNat_lt k0; omega
      refine ex_cons (x_call_some (x := "_u") hu0 (mapM_evalExpr_cons hsp mapM_evalExpr_nil)
        (Amcc.Gen.SsimLibProof.findUnsafe_mspec (d := d + 1) hP.unsafeF hbsf (by omega) (by omega))) ?_
      rw [hwin]
      have hcnt : ME m (loc.set "_u" (.u32 (UInt32.ofNat (findP (fun c => !isSafe c) w))))
          (.cast .u32 (.rd (.fld (.deref "row") (Templates.Smallstr.names owner f.c).count)))
          (.u32 (UInt32.ofNat w.length)) := by
        refine me_cast (ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hrow) hk0) ?_
        simp only [evalCast]; congr 2
        exact UInt32.toNat_inj.mp (by simp [hwl])
      have hne : (UInt32.ofNat (findP (fun c => !isSafe c) w) != UInt32.ofNat w.length)
          = unsafeVal (.str w) := by
        have hiff : findP (fun c => !isSafe c) w = w.length ↔ unsafeVal (.str w) = false := by
          rw [Amcc.Gen.SsimModel.findP_eq_length]; simp [unsafeVal]
        cases hu' : unsafeVal (.str w)
        · rw [hiff.mpr hu']; simp
        · have : findP (fun c => !isSafe c) w ≠ w.length := fun h => by rw [hiff.mp h] at hu'; cases hu'
          simp only [bne_iff_ne, ne_eq]
          intro e
          have := congrArg UInt32.toNat e
          rw [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) w < 4294967296 by omega),
            UInt32.toNat_ofNat_of_lt' (show w.length < 4294967296 by omega)] at this
          exact (by assumption : findP (fun c => !isSafe c) w ≠ w.length) this
      have hcond := me_bin (o := .ne) (m := m) (by decide) (by decide) (ev_var (Env.get?_set_self' loc "_u" _ hu0)) hcnt
        (show evalBin .ne _ _ = .ok (.bool (unsafeVal (.str w))) by simp only [evalBin, hne])
      cases hux : unsafeVal (.str w)
      · rw [hux] at hcond
        refine ex_cond (β := false) hcond ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (by rw [Env.get?_set_ne _ (by decide)]; exact hrow) (by rw [Env.get?_set_self, hu0]; rfl) kr'
          (fun hs loc' hA hu' => kc (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hux
            · exact hs x hx) loc' (fun y hy => (hA y hy).trans (Env.get?_set_ne _ hy _)) hu')
      · rw [hux] at hcond
        refine ex_cond (β := true) hcond ?_
        simp only [if_true]
        exact ex_ret (by simp only [execAt, bind, Except.bind]; rfl) (kr ⟨_, List.mem_cons_self, hux⟩ _)
    | tail N =>
      -- card `ssim-arrays`
      simp only [FldRep, hk] at hF
      obtain ⟨w, rfl, hR⟩ := hF
      obtain ⟨bsf, hbsf, hbl', hwN, hwin, hk0, hsp⟩ := me_tailSpan hrow hR
      have hwb := Amcc.Gen.Varlen.rep_bound hR
      obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp hu
      have hF32 := findP_le (fun c => !isSafe c) w
      refine ex_cons (x_call_some (x := "_u") hu0 (mapM_evalExpr_cons hsp mapM_evalExpr_nil)
        (Amcc.Gen.SsimLibProof.findUnsafe_mspec (d := d + 1) hP.unsafeF hbsf (by omega) (by omega))) ?_
      rw [hwin]
      have hcnt : ME m (loc.set "_u" (.u32 (UInt32.ofNat (findP (fun c => !isSafe c) w))))
          (.rd (tailCnt f.c)) (.u32 (UInt32.ofNat w.length)) :=
        ev_pq (by rw [Env.get?_set_ne _ (by decide)]; exact hrow) hk0
      have hne : (UInt32.ofNat (findP (fun c => !isSafe c) w) != UInt32.ofNat w.length)
          = unsafeVal (.str w) := by
        have hiff : findP (fun c => !isSafe c) w = w.length ↔ unsafeVal (.str w) = false := by
          rw [Amcc.Gen.SsimModel.findP_eq_length]; simp [unsafeVal]
        cases hu' : unsafeVal (.str w)
        · rw [hiff.mpr hu']; simp
        · have : findP (fun c => !isSafe c) w ≠ w.length := fun h => by rw [hiff.mp h] at hu'; cases hu'
          simp only [bne_iff_ne, ne_eq]
          intro e
          have := congrArg UInt32.toNat e
          rw [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) w < 4294967296 by omega),
            UInt32.toNat_ofNat_of_lt' (show w.length < 4294967296 by omega)] at this
          exact (by assumption : findP (fun c => !isSafe c) w ≠ w.length) this
      have hcond := me_bin (o := .ne) (m := m) (by decide) (by decide) (ev_var (Env.get?_set_self' loc "_u" _ hu0)) hcnt
        (show evalBin .ne _ _ = .ok (.bool (unsafeVal (.str w))) by simp only [evalBin, hne])
      cases hux : unsafeVal (.str w)
      · rw [hux] at hcond
        refine ex_cond (β := false) hcond ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (by rw [Env.get?_set_ne _ (by decide)]; exact hrow) (by rw [Env.get?_set_self, hu0]; rfl) kr'
          (fun hs loc' hA hu' => kc (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hux
            · exact hs x hx) loc' (fun y hy => (hA y hy).trans (Env.get?_set_ne _ hy _)) hu')
      · rw [hux] at hcond
        refine ex_cond (β := true) hcond ?_
        simp only [if_true]
        exact ex_ret (by simp only [execAt, bind, Except.bind]; rfl) (kr ⟨_, List.mem_cons_self, hux⟩ _)
    | fixed N =>
      -- card `ssim-arrays`
      simp only [FldRep, hk] at hF
      obtain ⟨w, rfl, rfl, hN, h1⟩ := hF
      have hsp := me_spanOfFld (loc := loc) hrow h1 (Nat.le_refl _) hN
      have hwin : Amcc.Gen.SpanLib.win w 0 w.length = w := by simp [Amcc.Gen.SpanLib.win]
      obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp hu
      have hF32 := findP_le (fun c => !isSafe c) w
      refine ex_cons (x_call_some (x := "_u") hu0 (mapM_evalExpr_cons hsp mapM_evalExpr_nil)
        (Amcc.Gen.SsimLibProof.findUnsafe_mspec (d := d + 1) hP.unsafeF h1 (by omega) hN)) ?_
      rw [hwin]
      have hcnt : ME m (loc.set "_u" (.u32 (UInt32.ofNat (findP (fun c => !isSafe c) w))))
          (.lit (.u32 (UInt32.ofNat w.length))) (.u32 (UInt32.ofNat w.length)) := rfl
      have hne : (UInt32.ofNat (findP (fun c => !isSafe c) w) != UInt32.ofNat w.length)
          = unsafeVal (.str w) := by
        have hiff : findP (fun c => !isSafe c) w = w.length ↔ unsafeVal (.str w) = false := by
          rw [Amcc.Gen.SsimModel.findP_eq_length]; simp [unsafeVal]
        cases hu' : unsafeVal (.str w)
        · rw [hiff.mpr hu']; simp
        · have : findP (fun c => !isSafe c) w ≠ w.length := fun h => by rw [hiff.mp h] at hu'; cases hu'
          simp only [bne_iff_ne, ne_eq]
          intro e
          have := congrArg UInt32.toNat e
          rw [UInt32.toNat_ofNat_of_lt' (show findP (fun c => !isSafe c) w < 4294967296 by omega),
            UInt32.toNat_ofNat_of_lt' (show w.length < 4294967296 by omega)] at this
          exact (by assumption : findP (fun c => !isSafe c) w ≠ w.length) this
      have hcond := me_bin (o := .ne) (m := m) (by decide) (by decide) (ev_var (Env.get?_set_self' loc "_u" _ hu0)) hcnt
        (show evalBin .ne _ _ = .ok (.bool (unsafeVal (.str w))) by simp only [evalBin, hne])
      cases hux : unsafeVal (.str w)
      · rw [hux] at hcond
        refine ex_cond (β := false) hcond ?_
        simp only [Bool.false_eq_true, if_false]
        refine ex_cons rfl ?_
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          (by rw [Env.get?_set_ne _ (by decide)]; exact hrow) (by rw [Env.get?_set_self, hu0]; rfl) kr'
          (fun hs loc' hA hu' => kc (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hux
            · exact hs x hx) loc' (fun y hy => (hA y hy).trans (Env.get?_set_ne _ hy _)) hu')
      · rw [hux] at hcond
        refine ex_cond (β := true) hcond ?_
        simp only [if_true]
        exact ex_ret (by simp only [execAt, bind, Except.bind]; rfl) (kr ⟨_, List.mem_cons_self, hux⟩ _)
    | _ =>
      simp only [List.nil_append]
      have hsafe : unsafeVal v = false := by
        cases v with
        | str w =>
          simp only [FldRep, hk] at hF
          exact absurd hF.1 (by simp [ValidV])
        | _ => rfl
      exact ih loc (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hrow hu kr'
        (fun hs loc' hA hu' => kc (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hsafe
          · exact hs x hx) loc' hA hu')

theorem zip_rep {fs : List Fld} {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r) :
    ∀ p ∈ fs.zip r, FldRep m o p.1 p.2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi' : i < fs.length := by simp at hi; omega
  have hir : i < r.length := by simp at hi; omega
  rw [List.getElem_zip]
  exact hR.2 i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hir)

theorem mem_zip_snd {fs : List Fld} {r : Row} (hl : r.length = fs.length) {v : Val} (hv : v ∈ r) :
    ∃ f, (f, v) ∈ fs.zip r := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  refine ⟨fs[i]'(by omega), ?_⟩
  have := List.getElem_mem (l := fs.zip r) (n := i) (by simp; omega)
  simpa using this

def prFrame (o Q : Path) : Env := [("row", .ptr o), ("out", .ptr Q), ("_p", .u32 0), ("_u", .u32 0)]

/-- **`C_Print`, as a call**: when `printLine` refuses the row (a string
with a byte `amc` would quote) it returns `0` and writes nothing; otherwise
it writes the line from the start of the array at `Q` and returns its length.
Only `Q` is written; `Q` is apart from the row. -/
theorem print_spec (hP : Printers q) {d : Nat} {owner : Ident} {tag : List UInt8} {fs : List Fld}
    (hlk : lookupFun q (names owner).print = .ok (printDef owner tag fs))
    {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hbl : bs.length < 4294967296)
    (hap : o.overlaps Q = false) (hfit : ∀ l, printLine tag fs r = some l → l.length ≤ bs.length) :
    ∃ m', callAt q (d + 2) m (names owner).print [.ptr o, .ptr Q]
        = .ok (m', some (.u32 (UInt32.ofNat (((printLine tag fs r).map List.length).getD 0)))) ∧
      (∀ l, printLine tag fs r = some l → readMem m' Q = some (.arr ((wr bs 0 l).map .u8))) ∧
      PWrites (· = Q) m m' := by
  have hmf : (fs.zip r).map Prod.fst = fs := List.map_fst_zip (Nat.le_of_eq hR.1.symm)
  obtain ⟨m', rv, hc, h1, h2, h3⟩ := callAt_ex (d := d + 2) (m := m) (args := [.ptr o, .ptr Q])
    (fr := prFrame o Q)
    (R := fun m' rv => rv = some (.u32 (UInt32.ofNat (((printLine tag fs r).map List.length).getD 0))) ∧
      (∀ l, printLine tag fs r = some l → readMem m' Q = some (.arr ((wr bs 0 l).map .u8))) ∧
      PWrites (· = Q) m m') hlk rfl rfl (by
    simp only [printDef, List.append_assoc]
    have hb1 : fs.flatMap (unsafeCheck owner) = ((fs.zip r).map Prod.fst).flatMap (unsafeCheck owner) := by
      rw [hmf]
    have hb2 : fs.flatMap (printField owner) = ((fs.zip r).map Prod.fst).flatMap (printField owner) := by
      rw [hmf]
    rw [hb1, hb2]
    refine unsafe_ex hP (d := d) (owner := owner) (o := o) (m := m) (fs.zip r) (prFrame o Q) (zip_rep hR) rfl rfl
      (fun ⟨p, hp, hu⟩ loc' => ?_) (fun hs loc' hA hu' => ?_)
    · have hn : printLine tag fs r = none := by
        unfold printLine
        rw [if_pos (List.any_eq_true.mpr ⟨p.2, (List.of_mem_zip hp).2, hu⟩)]
      simp only [hn, Option.map_none, Option.getD_none, Mem.toStore_toMem]
      exact ⟨rfl, fun l h => absurd h (by simp), PWrites.refl _ _⟩
    · have hsafe : ¬ r.any unsafeVal = true := by
        simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
        intro v hv
        obtain ⟨f, hf⟩ := mem_zip_snd hR.1 hv
        exact hs _ hf
      have hline : printLine tag fs r = some (tag ++ (fs.zip r).flatMap (fun p => piece p.1 p.2)) := by
        unfold printLine; rw [if_neg hsafe]
        congr 2
      rw [hline]
      have hlen := hfit _ hline
      simp only [List.length_append] at hlen
      have hrow : loc'.get? "row" = some (.ptr o) := by rw [hA _ (by decide)]; rfl
      have hout : loc'.get? "out" = some (.ptr Q) := by rw [hA _ (by decide)]; rfl
      have hp0 : loc'.get? "_p" = some (.u32 (UInt32.ofNat ([] : List UInt8).length)) := by
        rw [hA _ (by decide)]; rfl
      refine putBytes_ex hbl tag [] m loc' hout hp0 (by rw [wr_nil]; exact hQ) (by simp; omega)
        (fun m1 loc1 hQ1 hW1 hA1 hp1 => ?_)
      simp only [List.nil_append] at hQ1 hp1
      refine fields_ex hP (d := d) (owner := owner) hap hbl (fs.zip r) tag m1 loc1
        (fun p hp => ⟨FldRep_keepQ hW1 hap (zip_rep hR p hp), hs p hp⟩)
        (by rw [hA1 _ (by decide)]; exact hrow) (by rw [hA1 _ (by decide)]; exact hout) hp1 hQ1
        (by omega) (fun m2 loc2 hQ2 hW2 hA2 hp2 => ?_)
      refine ex_ret (x_ret_some (ev_var hp2)) ?_
      simp only [Mem.toStore_toMem, Option.map_some, Option.getD_some, outV]
      refine ⟨by simp, fun l h => ?_, hW1.trans hW2⟩
      obtain rfl := Option.some.inj h
      exact hQ2)
  exact ⟨m', by rw [hc, h1], h2, h3⟩

/-! ## The line fits -/

theorem decNZ_len_lt {n k : Nat} (h : n < 10 ^ k) : (decNZ n).length ≤ k := by
  induction k generalizing n with
  | zero => have : n = 0 := by simp at h; omega
            subst this; simp [decNZ_zero]
  | succ k ih =>
    rw [decNZ_eq]
    split
    · simp
    · have := ih (n := n / 10) (by rw [Nat.pow_succ] at h; omega)
      simp; omega

theorem decStr_len_lt {n k : Nat} (h : n < 10 ^ k) (hk : 1 ≤ k) : (decStr n).length ≤ k := by
  unfold decStr; split
  · simp; omega
  · exact decNZ_len_lt h

/-- A value the row holds prints within its kind's width. -/
theorem printVal_len {m : Mem} {o : Path} {f : Fld} {v : Val} (hF : FldRep m o f v) :
    (printVal v).length ≤ maxWidth f.kind := by
  unfold FldRep at hF
  split at hF
  · next N hk =>
    obtain ⟨w, rfl, hR⟩ := hF
    have := Amcc.Gen.Smallstr.Rep.length_le hR
    rw [hk]; simp only [printVal, strOut, maxWidth]
    split <;> simp_all <;> omega
  · next N hk =>
    -- card `ssim-arrays`
    obtain ⟨w, rfl, hR⟩ := hF
    have := Amcc.Gen.Varlen.rep_length_le hR
    rw [hk]; simp only [printVal, strOut, maxWidth]
    split <;> simp_all <;> omega
  · next N hk =>
    obtain ⟨w, rfl, hl, -, -⟩ := hF
    rw [hk]; simp only [printVal, strOut, maxWidth]
    split <;> simp_all <;> omega
  · next k hk hk' hk'' =>
    obtain ⟨hv, -⟩ := hF
    cases hkk : f.kind <;> rw [hkk] at hv <;> simp only [maxWidth]
    · cases v <;> simp only [ValidV] at hv; exact decStr_len_lt (by omega) (by decide)
    · cases v <;> simp only [ValidV] at hv; exact decStr_len_lt (by omega) (by decide)
    · cases v <;> simp only [ValidV] at hv; exact decStr_len_lt (by omega) (by decide)
    · cases v <;> simp only [ValidV] at hv
      next i =>
      simp only [printVal]
      rw [i64Str_wordOfInt hv.1 hv.2]
      split
      · exact Nat.le_trans (decStr_len_lt (k := 19) (by omega) (by decide)) (by decide)
      · simp only [List.length_cons]
        have := decStr_len_lt (n := (-i).toNat) (k := 19) (by omega) (by decide); omega
    · cases v <;> simp only [ValidV] at hv; next b => cases b <;> simp [printVal]
    · exact absurd hkk (hk _)
    · exact absurd hkk (hk' _)
    · exact absurd hkk (hk'' _)

theorem pieces_len : ∀ (fs : List Fld) (r : Row), (∀ p ∈ fs.zip r, (printVal p.2).length ≤ maxWidth p.1.kind) →
    ((fs.zip r).flatMap (fun p => piece p.1 p.2)).length ≤
      (fs.map (fun f => 3 + f.name.length + maxWidth f.kind)).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | f :: fs, v :: r, h => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h (f, v) List.mem_cons_self
    have h2 := pieces_len fs r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hp : (piece f v).length = 3 + f.name.length + (printVal v).length := by
      simp [piece]; omega
    simp only at h1
    omega

/-- **The printed line is at most `maxLine` bytes** (the generator rejects a
`cfmt` whose `maxLine` exceeds the 1024-byte line). -/
theorem printLine_len {tag : List UInt8} {fs : List Fld} {m : Mem} {o : Path} {r : Row}
    (hR : RowRep fs m o r) {l : List UInt8} (h : printLine tag fs r = some l) : l.length ≤ maxLine tag fs := by
  unfold printLine at h
  split at h
  · cases h
  · obtain rfl := Option.some.inj h
    have := pieces_len fs r (fun p hp => printVal_len (zip_rep hR p hp))
    simp only [maxLine, List.length_append]
    have e : ((fs.zip r).flatMap (fun (x : Fld × Val) => match x with
        | (f, v) => [32, 32] ++ f.name ++ [58] ++ printVal v)) = (fs.zip r).flatMap (fun p => piece p.1 p.2) := by
      congr 1
    rw [e]; omega

/-- `print_spec` with the line's bound from the format. -/
theorem print_spec' (hP : Printers q) {d : Nat} {owner : Ident} {tag : List UInt8} {fs : List Fld}
    (hlk : lookupFun q (names owner).print = .ok (printDef owner tag fs))
    {m : Mem} {o : Path} {r : Row} (hR : RowRep fs m o r)
    {Q : Path} {bs : List UInt8} (hQ : readMem m Q = some (.arr (bs.map .u8))) (hbl : bs.length < 4294967296)
    (hap : o.overlaps Q = false) (hmax : maxLine tag fs ≤ bs.length) :
    ∃ m', callAt q (d + 2) m (names owner).print [.ptr o, .ptr Q]
        = .ok (m', some (.u32 (UInt32.ofNat (((printLine tag fs r).map List.length).getD 0)))) ∧
      (∀ l, printLine tag fs r = some l → readMem m' Q = some (.arr ((wr bs 0 l).map .u8))) ∧
      PWrites (· = Q) m m' :=
  print_spec hP hlk hR hQ hbl hap (fun _ h => Nat.le_trans (printLine_len hR h) hmax)

end Amcc.Gen.SsimPrint
