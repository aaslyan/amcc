import Amcc.Gen.Bitcurs
import Amcc.Gen.BitsetProof
import Amcc.Gen.CursA

/-!
# `Bitset.bitcurs`: the call specifications (card `t6a`)

On a word `s` of `W` bits, `nextB s k` is the first bit at or above `k` that
is set, `W` when there is none (`scanN`, the search loop after `i` of its
iterations). Its laws: it is at most `W` (`nextB_le`); below `W` it is set
and at or above `k` (`nextB_set`); no bit between `k` and it is set
(`nextB_least`).

The cursor at `cp` holds the owner and the current bit:

* `reset_spec`: `Reset(cp, o)` writes the owner and `nextB s 0`;
* `next_spec`: from bit `j ≤ W`, `Next` writes `nextB s (j + 1)`;
* `validQ_spec`: `j < W`; `access_spec`: `j`.

So the walk `Reset`, then `Next` while `ValidQ`, visits the bits set,
lowest first, each once.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.Bitcurs

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen Bitset Curs
open Amcc.Gen.Bitfld (ofN fbits)

/-! ## The model -/

/-- The search after `i` iterations: the first bit `≥ k` below `i` that is
set, `W` while there is none. -/
def scanN (s k W : Nat) : Nat → Nat
  | 0 => W
  | i + 1 => if scanN s k W i = W ∧ k ≤ i ∧ s.testBit i = true then i else scanN s k W i

/-- The first bit at or above `k` that is set; `W` when none is. -/
def nextB (s k W : Nat) : Nat := scanN s k W W

theorem scanN_cases (s k W : Nat) : ∀ i, i ≤ W →
    (scanN s k W i = W ∧ ∀ j, k ≤ j → j < i → s.testBit j = false) ∨
    (k ≤ scanN s k W i ∧ scanN s k W i < i ∧ s.testBit (scanN s k W i) = true ∧
      ∀ j, k ≤ j → j < scanN s k W i → s.testBit j = false)
  | 0, _ => .inl ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | i + 1, hi => by
    rcases scanN_cases s k W i (by omega) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · by_cases hc : k ≤ i ∧ s.testBit i = true
      · refine .inr ?_
        simp only [scanN, h1, true_and, if_pos hc]
        exact ⟨hc.1, by omega, hc.2, fun j hj hj' => h2 j hj hj'⟩
      · refine .inl ⟨?_, fun j hj hj' => ?_⟩
        · simp only [scanN, h1, true_and, if_neg hc]
        · by_cases e : j = i
          · subst e
            cases hb : s.testBit j
            · rfl
            · exact absurd ⟨hj, hb⟩ hc
          · exact h2 j hj (by omega)
    · refine .inr ?_
      have hne : ¬ (scanN s k W i = W ∧ k ≤ i ∧ s.testBit i = true) := fun h => by omega
      simp only [scanN, if_neg hne]
      exact ⟨h1, by omega, h3, h4⟩

/-- **`nextB` is at most `W`.** -/
theorem nextB_le (s k W : Nat) : nextB s k W ≤ W := by
  rcases scanN_cases s k W W (Nat.le_refl _) with ⟨h, -⟩ | ⟨-, h, -⟩ <;> unfold nextB <;> omega

/-- **Below `W`, `nextB` is a bit set at or above `k`.** -/
theorem nextB_set (s k W : Nat) (h : nextB s k W < W) : k ≤ nextB s k W ∧ s.testBit (nextB s k W) = true := by
  rcases scanN_cases s k W W (Nat.le_refl _) with ⟨h1, -⟩ | ⟨h1, -, h3, -⟩
  · unfold nextB at h; omega
  · exact ⟨h1, h3⟩

/-- **No bit from `k` up to `nextB` is set.** -/
theorem nextB_least (s k W j : Nat) (hj : k ≤ j) (hj' : j < nextB s k W) : s.testBit j = false := by
  rcases scanN_cases s k W W (Nat.le_refl _) with ⟨h1, h2⟩ | ⟨-, -, -, h4⟩
  · unfold nextB at hj'; exact h2 j hj (by omega)
  · exact h4 j hj hj'

/-! ## The search loop -/

variable (b : Bs) {p : Program} {m : Mem} {o : Path}

theorem eq_u32 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    evalBin .eq (.u32 a.toUInt32) (.u32 c.toUInt32) = .ok (.bool (decide (a = c))) := by
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg UInt32.toNat h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using this
  · intro h; rw [h]

theorem le_u32 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    evalBin .le (.u32 a.toUInt32) (.u32 c.toUInt32) = .ok (.bool (decide (a ≤ c))) := by
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide, UInt32.le_iff_toNat_le]
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

theorem lt_u32 {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    evalBin .lt (.u32 a.toUInt32) (.u32 c.toUInt32) = .ok (.bool (decide (a < c))) := by
  simp only [evalBin, Except.ok.injEq, Value.bool.injEq, decide_eq_decide, UInt32.lt_iff_toNat_lt]
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

/-- The loop: after iterations `i … W-1`, `_r` holds `nextB s kk W`; only
`_r` and `_i` change. -/
theorem scan_loop (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s)) (cc)
    {kk : Nat} (hk : kk < 2 ^ 32) :
    ∀ (n i : Nat) (L : Env), i + n = b.w → L.get? "parent" = some (.ptr o) →
      L.get? "_k" = some (.u32 kk.toUInt32) → L.get? "_r" = some (.u32 (scanN s kk b.w i).toUInt32) →
      (L.get? "_i").isSome →
      ∃ L', forLoop (execAt p cc (when (testE b) [set (lv "_r") (rv "_i")])) "_i" i n (m.toStore L) =
          .ok (m.toStore L', .normal) ∧
        L'.get? "_r" = some (.u32 (nextB s kk b.w).toUInt32) ∧ ∀ x, x ≠ "_r" → x ≠ "_i" → L'.get? x = L.get? x
  | 0, i, L, hn, _, _, hsr, _ => ⟨_, rfl, by
      rw [Env.get?_set_ne _ (by decide)]; simpa [nextB, show i = b.w by omega] using hsr,
      fun x _ hx => by rw [Env.get?_set_ne _ hx]; rfl⟩
  | n + 1, i, L, hn, hpar, hkk, hsr, hix => by
    have hi : i < b.w := by omega
    have hW := w_le b hv
    have hi32 : i < 2 ^ 32 := by omega
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = L.set "_i" (.u32 (UInt32.ofNat i)) := ⟨_, rfl⟩
    have hpar1 : L1.get? "parent" = some (.ptr o) := by rw [hL1, Env.get?_set_ne _ (by decide)]; exact hpar
    have hk1 : L1.get? "_k" = some (.u32 kk.toUInt32) := by rw [hL1, Env.get?_set_ne _ (by decide)]; exact hkk
    have hr1 : L1.get? "_r" = some (.u32 (scanN s kk b.w i).toUInt32) := by
      rw [hL1, Env.get?_set_ne _ (by decide)]; exact hsr
    have hx1 : L1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [hL1, Env.get?_set_self]; cases h : L.get? "_i" <;> simp_all
    have hx1' : L1.get? "_i" = some (.u32 i.toUInt32) := hx1
    have hsc : scanN s kk b.w i ≤ b.w := by
      rcases scanN_cases s kk b.w i (by omega) with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
    have hA : evalExpr (m.toStore L1) (eq (rv "_r") (u32l b.w)) = .ok (.bool (decide (scanN s kk b.w i = b.w))) :=
      ev_bin_ok (by decide) (by decide) (ev_var hr1) rfl (eq_u32 (by omega) (by omega))
    have hB : evalExpr (m.toStore L1) (le (rv "_k") (rv "_i")) = .ok (.bool (decide (kk ≤ i))) :=
      ev_bin_ok (by decide) (by decide) (ev_var hk1) (ev_var hx1') (le_u32 hk hi32)
    have hC : evalExpr (m.toStore L1) (ne (bitAt b b.c.fld) (b.lit 0)) = .ok (.bool (s.testBit i)) := by
      refine ev_bin_ok (by decide) (by decide) (ev_bitAt b hv hs hpar1 hr hi hx1) (Bitfld.ev_litOf hv _) ?_
      rw [ne_ofN hv (by have := testBit_lt b hv s i; rcases w_cases b hv with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp_all [fbits, Bs.w]) (Nat.two_pow_pos _)]
      cases s.testBit i <;> rfl
    have step : ∃ L2, execAt p cc (when (testE b) [set (lv "_r") (rv "_i")]) (m.toStore L1) =
        .ok (m.toStore L2, .normal) ∧ L2.get? "parent" = some (.ptr o) ∧ L2.get? "_k" = some (.u32 kk.toUInt32) ∧
        L2.get? "_r" = some (.u32 (scanN s kk b.w (i + 1)).toUInt32) ∧ (L2.get? "_i").isSome ∧
        ∀ x, x ≠ "_r" → L2.get? x = L1.get? x := by
      by_cases hc : scanN s kk b.w i = b.w ∧ kk ≤ i ∧ s.testBit i = true
      · obtain ⟨c1, c2, c3⟩ := hc
        have ht : evalExpr (m.toStore L1) (testE b) = .ok (.bool true) := by
          refine ev_land_true (by rw [hA]; simp [c1]) (ev_land_true (by rw [hB]; simp [c2]) ?_)
          rw [hC, c3]
        refine ⟨L1.set "_r" (.u32 (UInt32.ofNat i)), (x_when_true ht).trans (x_set_var hr1 (ev_var hx1)), ?_, ?_, ?_, ?_, ?_⟩
        · rw [Env.get?_set_ne _ (by decide)]; exact hpar1
        · rw [Env.get?_set_ne _ (by decide)]; exact hk1
        · rw [Env.get?_set_self, hr1]
          simp only [scanN, c1, c2, c3, and_self, if_true, Option.map_some]
        · rw [Env.get?_set_ne _ (by decide), hx1]; rfl
        · intro x hx; rw [Env.get?_set_ne _ hx]
      · have hf : evalExpr (m.toStore L1) (testE b) = .ok (.bool false) := by
          by_cases c1 : scanN s kk b.w i = b.w
          · by_cases c2 : kk ≤ i
            · have c3 : s.testBit i = false := by
                cases h : s.testBit i
                · rfl
                · exact absurd ⟨c1, c2, h⟩ hc
              refine ev_land_true (by rw [hA]; simp [c1]) (ev_land_true (by rw [hB]; simp [c2]) ?_)
              rw [hC, c3]
            · exact ev_land_true (by rw [hA]; simp [c1]) (ev_land_false (by rw [hB]; simp [c2]))
          · exact ev_land_false (by rw [hA]; simp [c1])
        refine ⟨L1, x_when_false hf, hpar1, hk1, ?_, by rw [hx1]; rfl, fun _ _ => rfl⟩
        simp only [scanN, if_neg hc]; exact hr1
    obtain ⟨L2, hx, hp2, hk2, hr2, hi2, hf2⟩ := step
    obtain ⟨L', hl, hL', hf'⟩ := scan_loop hv hs hr cc hk n (i + 1) L2 (by omega) hp2 hk2 hr2 hi2
    refine ⟨L', ?_, hL', fun x h1 h2 => ?_⟩
    · simp only [forLoop, toStore_setLocal, bind, Except.bind]
      rw [← hL1, hx]
      exact hl
    · rw [hf' x h1 h2, hf2 x h1, hL1, Env.get?_set_ne _ h2]

/-! ## The cursor's functions -/

theorem ls_const : ∀ ld ∈ ls, ConstInit ld.init := by
  simp [ls, ConstInit, u32L, LocalDef.zeroed]

theorem nlv_ls : nlv ls = [("_k", .u32 0), ("_r", .u32 0), ("_i", .u32 0)] := rfl

/-- `Reset`'s frame: `curs`, `parent`, then the locals at zero. -/
theorem frame_reset (hown : OwnerAt b.c o) (hg : ∀ g, b.c.glob = some g → ∃ v, Env.get? m.glb g = some v)
    {cp : Path} :
    buildFrame m (resetDef b) (.ptr cp :: argsV b.c o) = .ok ([("curs", .ptr cp), ("parent", .ptr o)] ++ nlv ls) := by
  have hm : stmtMentions "parent" (blk (scan b ++ [set (cf "parent") (rv "parent"), set (cf "bit") (rv "_r")])) = true := by
    simp [scan, loopS, testE, bitAt, wL, blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, set, cf, rv, fx,
      when, Stmt.when, lv, eq, land, le, ne, Bs.lit, litOf, u32l]
  unfold OwnerAt at hown
  cases hc : b.c.glob with
  | none =>
    simp only [resetDef, Curs.resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, hm, if_true,
      List.nil_append]
    simp only [bindParams, bind, Except.bind]
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ ls_const).trans ?_
    rfl
  | some g =>
    rw [hc] at hown; subst hown
    obtain ⟨v, hv⟩ := hg g hc
    simp only [resetDef, Curs.resetDef, buildFrame, FieldCtx.params, FieldCtx.parentL, argsV, hc, hm, if_true,
      List.singleton_append, List.foldlM_cons]
    simp only [bindParams, bind, Except.bind]
    rw [ev_addr_glob hv]
    simp only
    refine (foldlM_consts (fun acc ld h => by simp [ev_initV h]) ls _ ls_const).trans ?_
    rfl

/-- The search, from `_k = kk`, then the cursor's writes `ws`. -/
theorem scan_ex (hv : b.Valid) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {cc : Cl} {kk : Nat} (hk : kk < 2 ^ 32) {L : Env} (hpar : L.get? "parent" = some (.ptr o))
    (hkk : L.get? "_k" = some (.u32 kk.toUInt32)) (hr0 : (L.get? "_r").isSome) (hi0 : (L.get? "_i").isSome)
    {as : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (k : ∀ L', L'.get? "_r" = some (.u32 (nextB s kk b.w).toUInt32) → (∀ x, x ≠ "_r" → x ≠ "_i" → L'.get? x = L.get? x) →
      Ex p cc as (m.toStore L') Q) :
    Ex p cc (scan b ++ as) (m.toStore L) Q := by
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hr0
  have hW := w_le b hv
  have hr1 : (L.set "_r" (.u32 b.w.toUInt32)).get? "_r" = some (.u32 (scanN s kk b.w 0).toUInt32) := by
    rw [Env.get?_set_self, hv0]; rfl
  obtain ⟨L', hl, hL', hf'⟩ := scan_loop b hv hs hr (p := p) cc hk b.w 0 (L.set "_r" (.u32 b.w.toUInt32)) (by omega)
    (by rw [Env.get?_set_ne _ (by decide)]; exact hpar) (by rw [Env.get?_set_ne _ (by decide)]; exact hkk) hr1
    (by rw [Env.get?_set_ne _ (by decide)]; exact hi0)
  refine ex_cons (x_set_var hv0 rfl) (ex_cons ((x_forN rfl).trans hl) (k L' hL' fun x h1 h2 => ?_))
  rw [hf' x h1 h2, Env.get?_set_ne _ h1]

/-- **`Reset(curs, o)`**: the cursor holds the owner and `nextB s 0`. -/
theorem reset_spec (hv : b.Valid) (hlk : lookupFun p (fnN b.c k "Reset") = .ok (resetDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {cp : Path} (hok : AOk m cp) (hb : (rdP m cp "bit").isSome) (d : Nat) :
    callAt p d m (fnN b.c k "Reset") (.ptr cp :: argsV b.c o) =
      .ok (wrP (wrP m cp "parent" (.ptr o)) cp "bit" (.u32 (nextB s 0 b.w).toUInt32), none) := by
  obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hok.1
  obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp hb
  have hw2' : rdP (wrP m cp "parent" (.ptr o)) cp "bit" = some w2 := by
    rw [rdP_wrP_fld m cp (by decide)]; exact hw2
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP (wrP m cp "parent" (.ptr o)) cp "bit"
      (.u32 (nextB s 0 b.w).toUInt32))
    hlk (frame_reset b hown (glob_of hown hr)) rfl
    (scan_ex b hv hs hr (kk := 0) (by decide) rfl rfl rfl rfl (fun L' hL' hf => by
      have hcu : L'.get? "curs" = some (.ptr cp) := by rw [hf _ (by decide) (by decide)]; rfl
      have hpa : L'.get? "parent" = some (.ptr o) := by rw [hf _ (by decide) (by decide)]; rfl
      exact ex_cons (x_set_pq hcu hw1 (ev_var hpa)) (ex_cons (x_set_pq hcu hw2' (ev_var hL')) (ex_nil ⟨rfl, rfl⟩))))
  exact hc

/-- **`Next(curs)`** from bit `j ≤ W`: the cursor holds `nextB s (j + 1)`. -/
theorem next_spec (hv : b.Valid) (hlk : lookupFun p (fnN b.c k "Next") = .ok (nextDef b))
    {m : Mem} {o : Path} (hown : OwnerAt b.c o) {s : Nat} (hs : s < 2 ^ b.w) (hr : rdP m o b.c.fld = some (ofN b.t s))
    {cp : Path} (hcp : rdP m cp "parent" = some (.ptr o)) {j : Nat} (hj : j ≤ b.w)
    (hb : rdP m cp "bit" = some (.u32 j.toUInt32)) (d : Nat) :
    callAt p d m (fnN b.c k "Next") [.ptr cp] =
      .ok (wrP m cp "bit" (.u32 (nextB s (j + 1) b.w).toUInt32), none) := by
  have hW := w_le b hv
  have hm : stmtMentions "parent" (blk ([set (lv "_k") (add (rc "bit") (u32l 1))] ++ scan b ++
      [set (cf "bit") (rv "_r")])) = true := by
    simp [scan, loopS, testE, bitAt, wL, blk, Stmt.block, stmtMentions, exprMentions, lvalMentions, set, cf, rv, fx,
      when, Stmt.when, lv, eq, land, le, ne, Bs.lit, litOf, u32l, add, rc, rf]
  have hfr := frame_fnC (c := b.c) (k := k) hown (glob_of hown hr) hcp (op := "Next") (r := none) (ls := ls) hm ls_const
  have hk : evalExpr (m.toStore ([("curs", .ptr cp), ("parent", .ptr o)] ++ nlv ls)) (add (rc "bit") (u32l 1)) =
      .ok (.u32 (j + 1).toUInt32) := by
    refine ev_bin_ok (by decide) (by decide) (ev_pq rfl hb) rfl ?_
    simp only [bin_add_u32, Except.ok.injEq, Value.u32.injEq]
    apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = wrP m cp "bit" (.u32 (nextB s (j + 1) b.w).toUInt32))
    hlk hfr rfl (by
      refine ex_cons (x_set_var rfl hk) ?_
      refine scan_ex b hv hs hr (kk := j + 1) (by omega) rfl (by rw [Env.get?_set_self]; rfl) rfl rfl
        (fun L' hL' hf => ?_)
      have hcu : L'.get? "curs" = some (.ptr cp) := by rw [hf _ (by decide) (by decide)]; rfl
      exact ex_cons (x_set_pq hcu hb (ev_var hL')) (ex_nil ⟨rfl, rfl⟩))
  exact hc

/-- **`ValidQ(curs)`**: whether the bit is below `W`; memory unchanged. -/
theorem validQ_spec (hv : b.Valid) (hlk : lookupFun p (fnN b.c k "ValidQ") = .ok (validQDef b))
    {m : Mem} {cp : Path} {j : Nat} (hj : j ≤ b.w) (hb : rdP m cp "bit" = some (.u32 j.toUInt32)) (d : Nat) :
    callAt p d m (fnN b.c k "ValidQ") [.ptr cp] = .ok (m, some (.bool (decide (j < b.w)))) := by
  have hW := w_le b hv
  have hfr := frame_fnC0 (c := b.c) (k := k) (m := m) (cp := cp) (op := "ValidQ") (r := some (.scalar .bool))
    (ls := []) (body := [ret (lt (rc "bit") (u32l b.w))]) rfl (by simp)
  exact callAt_ret_read hlk hfr rfl
    (ev_bin_ok (by decide) (by decide) (ev_pq rfl hb) rfl (lt_u32 (by omega) (by omega))) d

/-- **`Access(curs)`**: the bit; memory unchanged. -/
theorem access_spec (hlk : lookupFun p (fnN b.c k "Access") = .ok (accessDef b))
    {m : Mem} {cp : Path} {v : Value} (hb : rdP m cp "bit" = some v) (d : Nat) :
    callAt p d m (fnN b.c k "Access") [.ptr cp] = .ok (m, some v) := by
  have hfr := frame_fnC0 (c := b.c) (k := k) (m := m) (cp := cp) (op := "Access") (r := some (.scalar .u32))
    (ls := []) (body := [ret (rc "bit")]) rfl (by simp)
  exact callAt_ret_read hlk hfr rfl (ev_pq rfl hb) d

end Amcc.Gen.Bitcurs
