import Amcc.Gen.Fcmp
import Amcc.Gen.SsimPrint

/-!
# Comparing a string field, proved (card `t6b`, `fcmp`)

The model (`Gen/Fcmp.lean`): `cmpW a b` is `0`, `1` or `2`, the first byte
that differs deciding and a proper prefix below; `cmpF ci a b` is `cmpW` of
the case-folded strings. The laws: `1` exactly when equal (`cmpW_one`), `2`
exactly when the other way round is `0` (`cmpW_two`), and `0` is a strict
order (`cmpW_irrefl`, `cmpW_trans`, `cmpW_total`), so `cmpF ci` orders the
strings by their folds.

The call specifications: `cmp_mspec` (`span_cmp` on two windows computes
`cmpF`, memory unchanged), and, for a field, `fcmp_spec` and `flt_spec`
(the rows' strings, `Smallstr.Rep`).
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Fcmp

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Amcc.Gen.MemStep
open Amcc.Gen.SpanLib (win)
open Amcc.View (byteAt)
open Amcc.View.SpanLib (win_length win_getElem?)

/-! ## The laws -/

theorem cmpW_le : ∀ (a b : List UInt8), cmpW a b ≤ 2
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [cmpW]
  | x :: xs, y :: ys => by
    simp only [cmpW]; split
    · omega
    · split
      · omega
      · exact cmpW_le xs ys

theorem cmpW_one : ∀ {a b : List UInt8}, cmpW a b = 1 ↔ a = b
  | [], [] => by simp [cmpW]
  | [], _ :: _ | _ :: _, [] => by simp [cmpW]
  | x :: xs, y :: ys => by
    simp only [cmpW, List.cons.injEq]
    by_cases h1 : x < y
    · simp only [h1, if_true]; constructor
      · intro h; cases h
      · rintro ⟨rfl, -⟩; exact absurd h1 (UInt8.lt_irrefl _)
    · by_cases h2 : y < x
      · simp only [h1, h2, if_true, if_false]; constructor
        · intro h; cases h
        · rintro ⟨rfl, -⟩; exact absurd h2 (UInt8.lt_irrefl _)
      · have e : x = y := by
          apply UInt8.toNat_inj.mp
          rw [UInt8.lt_iff_toNat_lt] at h1 h2; omega
        subst e; simp only [h1, if_false, true_and]; exact cmpW_one

theorem cmpW_two : ∀ {a b : List UInt8}, cmpW a b = 2 ↔ cmpW b a = 0
  | [], [] => by simp [cmpW]
  | [], _ :: _ | _ :: _, [] => by simp [cmpW]
  | x :: xs, y :: ys => by
    simp only [cmpW]
    by_cases h1 : x < y
    · have h2 : ¬ y < x := fun h => by rw [UInt8.lt_iff_toNat_lt] at h h1; omega
      simp [h1, h2]
    · by_cases h2 : y < x
      · simp [h1, h2]
      · simp only [h1, h2, if_false]; exact cmpW_two

theorem cmpW_irrefl : ∀ (a : List UInt8), cmpW a a ≠ 0
  | [] => by simp [cmpW]
  | x :: xs => by simp [cmpW, UInt8.lt_irrefl, cmpW_irrefl xs]

theorem cmpW_trans : ∀ {a b c : List UInt8}, cmpW a b = 0 → cmpW b c = 0 → cmpW a c = 0
  | [], _ :: _, _ :: _, _, _ => by simp [cmpW]
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cmpW] at h1 h2 ⊢
    have lt_tr : ∀ {a b c : UInt8}, a < b → b < c → a < c := fun {a b c} h h' => by
      rw [UInt8.lt_iff_toNat_lt] at *; omega
    by_cases a1 : x < y
    · by_cases b1 : y < z
      · simp [lt_tr a1 b1]
      · by_cases b2 : z < y
        · simp [b1, b2] at h2
        · have e : y = z := UInt8.toNat_inj.mp (by rw [UInt8.lt_iff_toNat_lt] at b1 b2; omega)
          subst e; simp [a1]
    · by_cases a2 : y < x
      · simp [a1, a2] at h1
      · have e : x = y := UInt8.toNat_inj.mp (by rw [UInt8.lt_iff_toNat_lt] at a1 a2; omega)
        subst e
        simp only [a1, if_false] at h1 ⊢
        by_cases b1 : x < z
        · simp [b1]
        · by_cases b2 : z < x
          · simp [b1, b2] at h2
          · simp only [b1, b2, if_false] at h2 ⊢; exact cmpW_trans h1 h2
  | [], [], _, h, _ | _ :: _, [], _, h, _ => by simp [cmpW] at h
  | _, _ :: _, [], _, h => by simp [cmpW] at h

theorem cmpW_total (a b : List UInt8) : a = b ∨ cmpW a b = 0 ∨ cmpW b a = 0 := by
  have := cmpW_le a b
  rcases (show cmpW a b = 0 ∨ cmpW a b = 1 ∨ cmpW a b = 2 by omega) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (cmpW_one.mp h)
  · exact Or.inr (Or.inr (cmpW_two.mp h))

/-! ## The loop's model -/

/-- The first differing byte, `1` when none: what the loop leaves in `r`. -/
def cmpP : List UInt8 → List UInt8 → Nat
  | x :: xs, y :: ys => if x < y then 0 else if y < x then 2 else cmpP xs ys
  | _, _ => 1

/-- One byte's verdict. -/
def st (x y : UInt8) : Nat := if x < y then 0 else if y < x then 2 else 1

/-- The lengths' verdict. -/
def lenSt (na nb : Nat) : Nat := if na < nb then 0 else if nb < na then 2 else 1

theorem cmpP_snoc : ∀ {xs ys : List UInt8} (x y : UInt8), xs.length = ys.length →
    cmpP (xs ++ [x]) (ys ++ [y]) = if cmpP xs ys = 1 then st x y else cmpP xs ys
  | [], [], x, y, _ => by simp [cmpP, st]
  | a :: xs, b :: ys, x, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, cmpP]
    split
    · simp
    · split
      · simp
      · exact cmpP_snoc x y h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

theorem cmpP_take_succ {A B : List UInt8} {i : Nat} (ha : i < A.length) (hb : i < B.length) :
    cmpP (A.take (i + 1)) (B.take (i + 1)) =
      if cmpP (A.take i) (B.take i) = 1 then st A[i] B[i] else cmpP (A.take i) (B.take i) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  exact cmpP_snoc _ _ (by simp; omega)

theorem cmpW_eq : ∀ (A B : List UInt8),
    cmpW A B = if cmpP (A.take (min A.length B.length)) (B.take (min A.length B.length)) = 1
      then lenSt A.length B.length else cmpP (A.take (min A.length B.length)) (B.take (min A.length B.length))
  | [], [] => by simp [cmpW, cmpP, lenSt]
  | [], _ :: _ => by simp [cmpW, cmpP, lenSt]
  | _ :: _, [] => by simp [cmpW, cmpP, lenSt]
  | x :: xs, y :: ys => by
    have ih := cmpW_eq xs ys
    simp only [List.length_cons, Nat.min_def, Nat.add_le_add_iff_right] at ih ⊢
    split <;> (simp only [List.take_succ_cons, cmpP, cmpW]; split)
    · simp
    · split
      · simp
      · simp only [lenSt, Nat.add_lt_add_iff_right] at ih ⊢; rw [ih]; simp [*]
    · simp
    · split
      · simp
      · simp only [lenSt, Nat.add_lt_add_iff_right] at ih ⊢; rw [ih]; simp [*]

theorem cmpP_le : ∀ (a b : List UInt8), cmpP a b ≤ 2
  | x :: xs, y :: ys => by
    simp only [cmpP]; split
    · omega
    · split
      · omega
      · exact cmpP_le xs ys
  | [], _ | _ :: _, [] => by simp [cmpP]

/-! ## `span_cmp`, on one memory -/

section mem

variable {q : Program} {cl : Cl} {m : Mem}

/-- `span_cmp`'s locals. -/
def cFrame (a b ci na nb n i r x y : Value) : Env :=
  [("a", a), ("b", b), ("ci", ci), ("na", na), ("nb", nb), ("n", n), ("i", i), ("r", r), ("x", x), ("y", y)]

theorem u8_lt_small {j k : Nat} (hj : j ≤ 2) (hk : k ≤ 2) :
    (j.toUInt8 = k.toUInt8) = (j = k) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

theorem u8_beq_one {k : Nat} (h : k ≤ 2) : (k.toUInt8 == (UInt8.ofNat 1)) = decide (k = 1) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

theorem u32_lt {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    (UInt32.ofNat a < UInt32.ofNat b) = (a < b) := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' ha, UInt32.toNat_ofNat_of_lt' hb]

/-- The case fold, as a statement. -/
theorem mr_fold {x : Ident} {loc : Env} {as : List Stmt} {Q : Env → Outcome → Prop} {ci : Bool} {c : UInt8}
    (hci : loc.get? "ci" = some (.bool ci)) (hx : loc.get? x = some (.u8 c))
    (k : MR q cl as m (loc.set x (.u8 (foldB ci c))) Q) : MR q cl (foldS x :: as) m loc Q := by
  have hc : ME m loc (land (rv "ci") (land (lt (.lit (.u8 (UInt8.ofNat 64))) (rv x)) (lt (rv x) (.lit (.u8 (UInt8.ofNat 91))))))
      (.bool (ci && (decide (64 < c) && decide (c < 91)))) :=
    me_land (ev_var hci) (me_land (me_bin (by decide) (by decide) rfl (ev_var hx) rfl)
      (me_bin (by decide) (by decide) (ev_var hx) rfl rfl))
  unfold foldS
  by_cases hf : (ci && (decide (64 < c) && decide (c < 91))) = true
  · refine mr_cond (β := true) (hf ▸ hc) ?_
    simp only [if_true]
    refine mr_svar (by rw [hx]; rfl) (me_bin (by decide) (by decide) (ev_var hx) rfl rfl) ?_
    have : foldB ci c = c + UInt8.ofNat 32 := by simp only [foldB, Bool.and_assoc] at hf ⊢; rw [if_pos hf]; rfl
    rw [this] at k; exact k
  · have hf' : (ci && (decide (64 < c) && decide (c < 91))) = false := by simpa using hf
    refine mr_cond (β := false) (hf' ▸ hc) ?_
    simp only [Bool.false_eq_true, if_false]
    refine mr_skip ?_
    have : foldB ci c = c := by simp only [foldB, Bool.and_assoc] at hf' ⊢; rw [if_neg (by simp [hf'])]
    rw [this, env_set_self _ _ _ hx] at k; exact k

/-- **`span_cmp`'s body**: `cmpF ci` of the two windows. -/
theorem cmp_mbody {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat} {ci : Bool}
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : readMem m P' = some (.arr (bs'.map .u8))) (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296) :
    MR q cl cmpBody m (cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 0) (.u32 0) (.u32 0) (.u32 0)
        (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0))
      (fun _ r => outV r = some (.u8 (cmpF ci (win bs o n) (win bs' o' n')).toUInt8)) := by
  generalize hA : (win bs o n).map (foldB ci) = A
  generalize hBB : (win bs' o' n').map (foldB ci) = B
  have hAl : A.length = n := by rw [← hA, List.length_map, win_length hin]
  have hBl : B.length = n' := by rw [← hBB, List.length_map, win_length hin']
  have hAi : ∀ i, i < n → A[i]? = some (foldB ci (byteAt bs (o + i))) := fun i hi => by
    rw [← hA, List.getElem?_map, win_getElem? hin hi]; rfl
  have hBi : ∀ i, i < n' → B[i]? = some (foldB ci (byteAt bs' (o' + i))) := fun i hi => by
    rw [← hBB, List.getElem?_map, win_getElem? hin' hi]; rfl
  have hres : cmpF ci (win bs o n) (win bs' o' n') = cmpW A B := by rw [cmpF, hA, hBB]
  rw [hres]
  unfold cmpBody
  refine mr_svar rfl (me_spanLen (ev_var rfl)) ?_
  refine mr_svar rfl (me_spanLen (ev_var rfl)) ?_
  refine mr_svar rfl (ev_var rfl) ?_
  -- `n` becomes the shorter length
  have hmin : ∀ {as : List Stmt} {Q : Env → Outcome → Prop},
      MR q cl as m (cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 (UInt32.ofNat n)) (.u32 (UInt32.ofNat n'))
        (.u32 (UInt32.ofNat (min n n'))) (.u32 0) (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0)) Q →
      MR q cl (.cond (lt (rv "nb") (rv "na")) (.assign (.var "n") (rv "nb")) .skip :: as) m
        (cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 (UInt32.ofNat n)) (.u32 (UInt32.ofNat n'))
          (.u32 (UInt32.ofNat n)) (.u32 0) (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0)) Q := by
    intro as Q k
    have hc : ME m (cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 (UInt32.ofNat n)) (.u32 (UInt32.ofNat n'))
        (.u32 (UInt32.ofNat n)) (.u32 0) (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0)) (lt (rv "nb") (rv "na"))
        (.bool (decide (n' < n))) := by
      refine me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) ?_
      simp only [evalBin, u32_lt hn' hn]
    by_cases hlt : n' < n
    · refine mr_cond (β := true) (by rw [decide_eq_true hlt] at hc; exact hc) ?_
      simp only [if_true]
      refine mr_svar rfl (ev_var rfl) ?_
      rw [Nat.min_eq_right (by omega)] at k; exact k
    · refine mr_cond (β := false) (by rw [decide_eq_false hlt] at hc; exact hc) ?_
      simp only [Bool.false_eq_true, if_false]
      refine mr_skip ?_
      rw [Nat.min_eq_left (by omega)] at k; exact k
  refine hmin ?_
  generalize hN : min n n' = N
  have hNn : N ≤ n := by omega
  have hNn' : N ≤ n' := by omega
  have hb : evalIndex (m.toStore (cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 (UInt32.ofNat n))
      (.u32 (UInt32.ofNat n')) (.u32 (UInt32.ofNat N)) (.u32 0) (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0))) (.var "n")
      = .ok N := by
    show (Except.ok (UInt32.ofNat N).toNat : Except Err Nat) = .ok N
    rw [UInt32.toNat_ofNat_of_lt' (show N < 4294967296 by omega)]
  let fr (iV rV xV yV : Value) : Env := cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 (UInt32.ofNat n))
      (.u32 (UInt32.ofNat n')) (.u32 (UInt32.ofNat N)) iV rV xV yV
  refine mr_forN (n := N) hb
    (fun i loc => ∃ iV xV yV, loc = fr iV (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV)
    ⟨.u32 0, .u8 0, .u8 0, by simp [fr, cmpP]⟩ (fun i loc hi ⟨iV, xV, yV, hloc⟩ => ?_) (fun loc ⟨iV, xV, yV, hloc⟩ => ?_)
  · subst hloc
    have hi32 : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)
    have hset : (fr iV (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV).set "i" (.u32 (UInt32.ofNat i)) =
        fr (.u32 (UInt32.ofNat i)) (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV := rfl
    rw [hset]
    have hle := cmpP_le (A.take i) (B.take i)
    have hc : ME m (fr (.u32 (UInt32.ofNat i)) (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV)
        (eq (rv "r") (.lit (.u8 (UInt8.ofNat 1)))) (.bool (decide (cmpP (A.take i) (B.take i) = 1))) := by
      refine me_bin (by decide) (by decide) (ev_var rfl) rfl ?_
      simp only [evalBin, u8_beq_one hle]
    have hsucc := cmpP_take_succ (A := A) (B := B) (i := i) (by omega) (by omega)
    by_cases h1 : cmpP (A.take i) (B.take i) = 1
    · refine mr_cond (β := true) (by rw [decide_eq_true h1] at hc; exact hc) ?_
      simp only [if_true]
      refine mr_blk ?_
      simp only [stepSS, List.append_nil]
      have hlt : (UInt32.ofNat i).toNat < n := by omega
      have hlt' : (UInt32.ofNat i).toNat < n' := by omega
      refine mr_svar rfl (me_spanAt (ev_var rfl) (ev_var rfl) hB hin hlt) ?_
      refine mr_svar rfl (me_spanAt (ev_var rfl) (ev_var rfl) hB' hin' hlt') ?_
      refine mr_fold rfl rfl ?_
      refine mr_fold rfl rfl ?_
      rw [hi32]
      have ea : A[i] = foldB ci (byteAt bs (o + i)) := by
        have := hAi i (by omega); rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
      have eb : B[i] = foldB ci (byteAt bs' (o' + i)) := by
        have := hBi i (by omega); rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
      rw [h1, if_pos rfl, ea, eb] at hsucc
      generalize foldB ci (byteAt bs (o + i)) = X at hsucc
      generalize foldB ci (byteAt bs' (o' + i)) = Y at hsucc
      have hxy : ME m (((((fr (.u32 (UInt32.ofNat i)) (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV).set "x"
          (.u8 (byteAt bs (o + i)))).set "y" (.u8 (byteAt bs' (o' + i)))).set "x" (.u8 X)).set "y" (.u8 Y))
          (lt (rv "x") (rv "y")) (.bool (decide (X < Y))) :=
        me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl
      have hyx : ME m (((((fr (.u32 (UInt32.ofNat i)) (.u8 (cmpP (A.take i) (B.take i)).toUInt8) xV yV).set "x"
          (.u8 (byteAt bs (o + i)))).set "y" (.u8 (byteAt bs' (o' + i)))).set "x" (.u8 X)).set "y" (.u8 Y))
          (lt (rv "y") (rv "x")) (.bool (decide (Y < X))) :=
        me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) rfl
      by_cases hX : X < Y
      · refine mr_cond (β := true) (by rw [decide_eq_true hX] at hxy; exact hxy) ?_
        simp only [if_true]
        refine mr_svar rfl rfl (mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 X, .u8 Y, ?_⟩)
        rw [hsucc]; simp only [st, if_pos hX]; rfl
      · refine mr_cond (β := false) (by rw [decide_eq_false hX] at hxy; exact hxy) ?_
        simp only [Bool.false_eq_true, if_false]
        by_cases hY : Y < X
        · refine mr_cond (β := true) (by rw [decide_eq_true hY] at hyx; exact hyx) ?_
          simp only [if_true]
          refine mr_svar rfl rfl (mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 X, .u8 Y, ?_⟩)
          rw [hsucc]; simp only [st, if_neg hX, if_pos hY]; rfl
        · refine mr_cond (β := false) (by rw [decide_eq_false hY] at hyx; exact hyx) ?_
          simp only [Bool.false_eq_true, if_false]
          refine mr_skip (mr_nil ⟨rfl, .u32 (UInt32.ofNat i), .u8 X, .u8 Y, ?_⟩)
          rw [hsucc]; simp only [st, if_neg hX, if_neg hY, h1]; rfl
    · refine mr_cond (β := false) (by rw [decide_eq_false h1] at hc; exact hc) ?_
      simp only [Bool.false_eq_true, if_false]
      refine mr_skip (mr_nil ⟨rfl, .u32 (UInt32.ofNat i), xV, yV, ?_⟩)
      rw [hsucc, if_neg h1]
  · subst hloc
    have hset : (fr iV (.u8 (cmpP (A.take N) (B.take N)).toUInt8) xV yV).set "i" (.u32 (UInt32.ofNat N)) =
        fr (.u32 (UInt32.ofNat N)) (.u8 (cmpP (A.take N) (B.take N)).toUInt8) xV yV := rfl
    rw [hset]
    have hle := cmpP_le (A.take N) (B.take N)
    have heq := cmpW_eq A B
    rw [hAl, hBl, hN] at heq
    have hc : ME m (fr (.u32 (UInt32.ofNat N)) (.u8 (cmpP (A.take N) (B.take N)).toUInt8) xV yV)
        (eq (rv "r") (.lit (.u8 (UInt8.ofNat 1)))) (.bool (decide (cmpP (A.take N) (B.take N) = 1))) := by
      refine me_bin (by decide) (by decide) (ev_var rfl) rfl ?_
      simp only [evalBin, u8_beq_one hle]
    by_cases h1 : cmpP (A.take N) (B.take N) = 1
    · rw [if_pos h1] at heq
      refine mr_cond (β := true) (by rw [decide_eq_true h1] at hc; exact hc) ?_
      simp only [if_true]
      have hab : ME m (fr (.u32 (UInt32.ofNat N)) (.u8 (cmpP (A.take N) (B.take N)).toUInt8) xV yV)
          (lt (rv "na") (rv "nb")) (.bool (decide (n < n'))) := by
        refine me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) ?_
        simp only [evalBin, u32_lt hn hn']
      have hba : ME m (fr (.u32 (UInt32.ofNat N)) (.u8 (cmpP (A.take N) (B.take N)).toUInt8) xV yV)
          (lt (rv "nb") (rv "na")) (.bool (decide (n' < n))) := by
        refine me_bin (by decide) (by decide) (ev_var rfl) (ev_var rfl) ?_
        simp only [evalBin, u32_lt hn' hn]
      by_cases hl : n < n'
      · refine mr_cond (β := true) (by rw [decide_eq_true hl] at hab; exact hab) ?_
        simp only [if_true]
        refine mr_svar rfl rfl (mr_ret (ev_var rfl) ?_)
        simp only [outV, heq, lenSt, if_pos hl]
      · refine mr_cond (β := false) (by rw [decide_eq_false hl] at hab; exact hab) ?_
        simp only [Bool.false_eq_true, if_false]
        by_cases hl' : n' < n
        · refine mr_cond (β := true) (by rw [decide_eq_true hl'] at hba; exact hba) ?_
          simp only [if_true]
          refine mr_svar rfl rfl (mr_ret (ev_var rfl) ?_)
          simp only [outV, heq, lenSt, if_neg hl, if_pos hl']
        · refine mr_cond (β := false) (by rw [decide_eq_false hl'] at hba; exact hba) ?_
          simp only [Bool.false_eq_true, if_false]
          refine mr_skip (mr_ret (ev_var rfl) ?_)
          simp only [outV, heq, lenSt, if_neg hl, if_neg hl', h1]
    · rw [if_neg h1] at heq
      refine mr_cond (β := false) (by rw [decide_eq_false h1] at hc; exact hc) ?_
      simp only [Bool.false_eq_true, if_false]
      refine mr_skip (mr_ret (ev_var rfl) ?_)
      simp only [outV, heq]

/-- **`span_cmp`, as a call, on one memory**: `cmpF ci` of the two windows;
memory unchanged. -/
theorem cmp_mspec {d : Nat} {P P' : Path} {bs bs' : List UInt8} {o n o' n' : Nat} (ci : Bool)
    (hlk : lookupFun q "span_cmp" = .ok cmpDef)
    (hB : readMem m P = some (.arr (bs.map .u8))) (hin : o + n ≤ bs.length) (hn : n < 4294967296)
    (hB' : readMem m P' = some (.arr (bs'.map .u8))) (hin' : o' + n' ≤ bs'.length) (hn' : n' < 4294967296) :
    callAt q d m "span_cmp" [.span P o n, .span P' o' n', .bool ci]
      = .ok (m, some (.u8 (cmpF ci (win bs o n) (win bs' o' n')).toUInt8)) :=
  mr_callR (fr := cFrame (.span P o n) (.span P' o' n') (.bool ci) (.u32 0) (.u32 0) (.u32 0) (.u32 0)
    (.u8 (UInt8.ofNat 1)) (.u8 0) (.u8 0)) hlk rfl rfl (cmp_mbody hB hin hn hB' hin' hn')

end mem

/-! ## A field's `Cmp` and `Lt` -/

section field

variable {p : Program} (f : Fc)

/-- `x->f` as a span, for any row local `x` (`SsimPrint.me_strSpan`'s, there for `row`). -/
theorem me_strOf {m : Mem} {loc : Env} {x : Ident} {o : Path} {N : Nat} {w : List UInt8}
    (hx : loc.get? x = some (.ptr o)) (hR : Amcc.Gen.Smallstr.Rep f.fld N m o w) :
    ∃ bsf, rdP m o f.fld = some (.arr (bsf.map .u8)) ∧ w.length ≤ bsf.length ∧ w.length < 4294967296 ∧
      win bsf 0 w.length = w ∧ ME m loc (strOf x f.fld) (.span (fldPath o f.fld) 0 w.length) := by
  obtain ⟨bsf, k, h1, h2, h3, rfl⟩ := hR
  have hk8 := UInt8.toNat_lt k
  have hwl : (Templates.Smallstr.absRpascal bsf k.toNat).length = k.toNat := by
    simp [Templates.Smallstr.absRpascal]; have := h3.count; have := h3.size; omega
  have hkl : k.toNat ≤ bsf.length := by have := h3.count; have := h3.size; omega
  refine ⟨bsf, h1, by rw [hwl]; exact hkl, by rw [hwl]; omega, ?_, ?_⟩
  · rw [hwl]; simp [win, Templates.Smallstr.absRpascal]
  · have hk : ME m loc (.cast .u32 (rf x ("n_" ++ f.fld))) (.u32 (UInt32.ofNat k.toNat)) := by
      refine me_cast (ev_pq hx h2) ?_
      simp only [evalCast]; congr 2
      exact UInt32.toNat_inj.mp (by simp)
    unfold ME strOf fx u32l
    rw [evalExpr_spanOf_ok (Amcc.View.resolve_fld_of_readPath (q := o) (by simpa [Store.getLocal, Mem.toStore] using hx)
      (readPath_of_readMem h1)) rfl hk, hwl]
    have := spanOfLoc_ok (σ := m.toStore loc) (o := UInt32.ofNat 0) (n := UInt32.ofNat k.toNat)
      (readPath_of_readMem h1) (by rw [UInt32.toNat_ofNat_of_lt' (show k.toNat < 4294967296 by omega)]; simp; omega)
    rw [this, UInt32.toNat_ofNat_of_lt' (show k.toNat < 4294967296 by omega)]
    rfl

theorem field_call {op : String} {r : ScalarTy} {e : Expr} {m : Mem} {a b : Path} {N N' : Nat}
    {v w : List UInt8} {res : Value} (d : Nat)
    (hlk : lookupFun p (f.fn op) = .ok (fieldDef f op r e)) (hlib : lookupFun p "span_cmp" = .ok cmpDef)
    (ha : Amcc.Gen.Smallstr.Rep f.fld N m a v) (hb : Amcc.Gen.Smallstr.Rep f.fld N' m b w)
    (he : ME m [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .u8 (cmpF f.ci v w).toUInt8)] e res) :
    callAt p (d + 1) m (f.fn op) [.ptr a, .ptr b] = .ok (m, some res) := by
  refine callAt_val (fr := [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .u8 0)]) hlk rfl rfl ?_
  obtain ⟨bsa, h1a, h2a, h3a, h4a, h5a⟩ := me_strOf f (x := "lhs") (loc := [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .u8 0)]) rfl ha
  obtain ⟨bsb, h1b, h2b, h3b, h4b, h5b⟩ := me_strOf f (x := "rhs") (loc := [("lhs", .ptr a), ("rhs", .ptr b), ("_r", .u8 0)]) rfl hb
  have hc := cmp_mspec (q := p) (d := d) (o := 0) (o' := 0) f.ci hlib h1a (by omega) h3a h1b (by omega) h3b
  rw [h4a, h4b] at hc
  refine ex_call_to (d := d) rfl (args3 h5a h5b (ev_lit_bool _)) hc ?_
  exact ex_ret (x_ret_some he) ⟨rfl, rfl⟩

/-- **`C_f_Cmp(lhs, rhs)`**: `cmpF ci` of the two rows' strings — `0` below,
`1` equal, `2` above; memory unchanged. -/
theorem fcmp_spec (hlk : lookupFun p (f.fn "Cmp") = .ok (fcmpDef f)) (hlib : lookupFun p "span_cmp" = .ok cmpDef)
    {m : Mem} {a b : Path} {N N' : Nat} {v w : List UInt8}
    (ha : Amcc.Gen.Smallstr.Rep f.fld N m a v) (hb : Amcc.Gen.Smallstr.Rep f.fld N' m b w) (d : Nat) :
    callAt p (d + 1) m (f.fn "Cmp") [.ptr a, .ptr b] = .ok (m, some (.u8 (cmpF f.ci v w).toUInt8)) :=
  field_call f d hlk hlib ha hb (ev_var rfl)

/-- **`C_f_Lt(lhs, rhs)`**: whether `lhs`'s string is below `rhs`'s (`cmpF ci … = 0`). -/
theorem flt_spec (hlk : lookupFun p (f.fn "Lt") = .ok (fltDef f)) (hlib : lookupFun p "span_cmp" = .ok cmpDef)
    {m : Mem} {a b : Path} {N N' : Nat} {v w : List UInt8}
    (ha : Amcc.Gen.Smallstr.Rep f.fld N m a v) (hb : Amcc.Gen.Smallstr.Rep f.fld N' m b w) (d : Nat) :
    callAt p (d + 1) m (f.fn "Lt") [.ptr a, .ptr b] = .ok (m, some (.bool (decide (cmpF f.ci v w = 0)))) := by
  refine field_call f d hlk hlib ha hb (me_bin (by decide) (by decide) (ev_var rfl) rfl ?_)
  have hle := cmpW_le (v.map (foldB f.ci)) (w.map (foldB f.ci))
  have key : ∀ k : Nat, k ≤ 2 →
      (Except.ok (Value.bool (k.toUInt8 == UInt8.ofNat 0)) : Except Err Value) = .ok (.bool (decide (k = 0))) := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  simp only [evalBin, cmpF]
  exact key _ hle

end field

end Amcc.Gen.Fcmp
