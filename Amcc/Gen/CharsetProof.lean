import Amcc.Gen.Charset
import Amcc.Gen.Calls

/-!
# `Charset.Match`, proved (card `tier4`)

`Has rs x`: the character code `x` lies in one of the runs `rs` (what
`Dmmeta.charsetRuns` reads off the field's `dmmeta.charset expr`).
`match_spec`: `Match(ch)` returns whether `ch` is in the set, and writes
nothing — for runs whose ends fit in a `u32` (the checker keeps them below
128).
-/

namespace Amcc.Gen.Charset

open CSubset Amcc.Logic Amcc.Gen

/-- **The set the runs name**: `x` is in one of them. -/
def Has (rs : List (Nat × Nat)) (x : Nat) : Prop := ∃ r ∈ rs, r.1 ≤ x ∧ x ≤ r.2

instance (rs : List (Nat × Nat)) (x : Nat) : Decidable (Has rs x) := by unfold Has; infer_instance

/-- Every run's ends are `u32` values. -/
def Fits (rs : List (Nat × Nat)) : Prop := ∀ r ∈ rs, r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32

instance (rs : List (Nat × Nat)) : Decidable (Fits rs) := by unfold Fits; infer_instance

section ev
variable {σ : CSubset.Store} {ch : UInt32}

theorem toNat_lit {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  rw [Nat.toUInt32, UInt32.toNat_ofNat_of_lt' (by rw [show UInt32.size = 2 ^ 32 from rfl]; omega)]

theorem ev_le_lit_ch (hch : evalExpr σ (rv "ch") = .ok (.u32 ch)) {n : Nat} (h : n < 2 ^ 32) :
    evalExpr σ (le (u32l n) (rv "ch")) = .ok (.bool (decide (n ≤ ch.toNat))) := by
  simp only [le, u32l, evalExpr, hch, bind, Except.bind, evalBin]
  congr 2
  rw [decide_eq_decide, UInt32.le_iff_toNat_le, toNat_lit h]

theorem ev_le_ch_lit (hch : evalExpr σ (rv "ch") = .ok (.u32 ch)) {n : Nat} (h : n < 2 ^ 32) :
    evalExpr σ (le (rv "ch") (u32l n)) = .ok (.bool (decide (ch.toNat ≤ n))) := by
  simp only [le, u32l, evalExpr, hch, bind, Except.bind, evalBin]
  congr 2
  rw [decide_eq_decide, UInt32.le_iff_toNat_le, toNat_lit h]

theorem ev_eq_ch_lit (hch : evalExpr σ (rv "ch") = .ok (.u32 ch)) {n : Nat} (h : n < 2 ^ 32) :
    evalExpr σ (eq (rv "ch") (u32l n)) = .ok (.bool (decide (ch.toNat = n))) := by
  simp only [eq, u32l, evalExpr, hch, bind, Except.bind, evalBin]
  congr 2
  by_cases e : ch.toNat = n
  · subst e; simp
  · have : ch ≠ n.toUInt32 := fun e' => e (by rw [e', toNat_lit h])
    simp [this, e]

theorem ev_test (hch : evalExpr σ (rv "ch") = .ok (.u32 ch)) {r : Nat × Nat} (h1 : r.1 < 2 ^ 32)
    (h2 : r.2 < 2 ^ 32) : evalExpr σ (test r) = .ok (.bool (decide (r.1 ≤ ch.toNat ∧ ch.toNat ≤ r.2))) := by
  unfold test
  split
  · rename_i e
    rw [ev_eq_ch_lit hch h1]
    congr 2
    apply decide_eq_decide.mpr
    rw [← e]; omega
  · have ha := ev_le_lit_ch hch h1
    have hb := ev_le_ch_lit hch h2
    simp only [land, evalExpr, ha, hb, bind, Except.bind]
    cases h : decide (r.1 ≤ ch.toNat) <;> cases h' : decide (ch.toNat ≤ r.2) <;> simp_all

theorem ev_anyE (hch : evalExpr σ (rv "ch") = .ok (.u32 ch)) :
    ∀ {rs : List (Nat × Nat)}, Fits rs → evalExpr σ (anyE rs) = .ok (.bool (decide (Has rs ch.toNat)))
  | [], _ => by simp [anyE, bl, evalExpr, Has]
  | r :: rs, hf => by
    have ht := ev_test hch (hf r (by simp)).1 (hf r (by simp)).2
    have hr := ev_anyE hch (rs := rs) (fun x hx => hf x (by simp [hx]))
    simp only [anyE, lor, evalExpr, ht, hr, bind, Except.bind]
    by_cases h : r.1 ≤ ch.toNat ∧ ch.toNat ≤ r.2
    · have : Has (r :: rs) ch.toNat := ⟨r, by simp, h⟩
      simp [h, this]
    · have e : Has (r :: rs) ch.toNat ↔ Has rs ch.toNat := by
        constructor
        · rintro ⟨x, hx, hx'⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hx' h
          · exact ⟨x, hx, hx'⟩
        · rintro ⟨x, hx, hx'⟩; exact ⟨x, by simp [hx], hx'⟩
      simp only [h, decide_false]
      rw [decide_eq_decide.mpr e]

end ev

/-- **`Match(ch)`**: whether `ch` is in the set; nothing is written. -/
theorem match_spec {c : FieldCtx} {rs : List (Nat × Nat)} {p : Program}
    (hlk : lookupFun p (c.fn "Match") = .ok (matchDef c rs)) (hf : Fits rs)
    {m : Mem} (ch : UInt32) (d : Nat) :
    callAt p d m (c.fn "Match") [.u32 ch] = .ok (m, some (.bool (decide (Has rs ch.toNat)))) :=
  callAt_ret_read hlk rfl rfl (ev_anyE (ev_var rfl) hf) d

end Amcc.Gen.Charset
