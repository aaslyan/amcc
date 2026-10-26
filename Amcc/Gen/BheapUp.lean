import Amcc.Gen.BheapC

/-!
# `Bheap`: `Upheap`

`Upheap(parent, row, idx)` walks the hole at `idx` towards the root while
`row`'s key is below the parent's, moving each parent down into the hole
(its `idx` written, then the slot), and returns the final hole; it writes
neither `row` nor its slot. `upheap_call`: it runs as `BheapModel.up` over
the array the memory holds (`Bh.Cons`), writing only the moved rows' `idx`
and the block.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.BheapModel (up)

/-- The frame of a `Bheap` function, looked up. -/
macro "bh_get" hown:term : tactic => `(tactic| (
  revert $hown; unfold OwnerAt; (try unfold frameOf); (try unfold frameOfV);
    cases (FieldCtx.glob _) <;> intro hh <;> (try subst hh) <;>
    simp [Env.get?, bp, nl, nlv, initV, ptrL, u32L, u64L, boolL, nul, LocalDef.zeroed, Bheap.arrL]))

theorem ev_land_val {m : Mem} {loc : Env} {a b : Expr} {x y : Bool} (ha : evalExpr (m.toStore loc) a = .ok (.bool x))
    (hb : evalExpr (m.toStore loc) b = .ok (.bool y)) : evalExpr (m.toStore loc) (land a b) = .ok (.bool (x && y)) := by
  cases x
  · exact ev_land_false ha
  · exact ev_land_true ha hb

theorem ev_lt_u32 {m : Mem} {loc : Env} {a b : Expr} {i j : Nat} (ha : evalExpr (m.toStore loc) a = .ok (.u32 (UInt32.ofNat i)))
    (hb : evalExpr (m.toStore loc) b = .ok (.u32 (UInt32.ofNat j))) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    evalExpr (m.toStore loc) (lt a b) = .ok (.bool (decide (i < j))) := by
  refine (ev_bin_ok (by decide) (by decide) ha hb rfl).trans ?_
  simp [UInt32.lt_iff_toNat_lt, Bh.toNat_ofNat hi, Bh.toNat_ofNat hj]

namespace Bh

variable (t : Bh)

/-- `Upheap`'s statements. -/
def upSS : List Stmt :=
  [ set (lv "_i") (rv "idx"), set (lv "_a") (t.c.rpf "elems")
  , loopW "_it" maxIt (land (lt (u32l 0) (rv "_i")) (lnot (rv "_stop")))
    [ set (lv "_j") (.bin .shr (sub (rv "_i") (u32l 1)) (u32l 1))
    , set (lv "_p") (.rd (Bheap.at_ "_a" "_j"))
    , ifte (lt (rf "row" t.key) (rf "_p" t.key))
      [ set (fx "_p" (Bheap.idxF t.c)) (rv "_i"), set (Bheap.at_ "_a" "_i") (rv "_p"), set (lv "_i") (rv "_j") ]
      [ set (lv "_stop") (bl true) ] ]
  , ret (rv "_i") ]

theorem up_body : (Bheap.upheapDef t.c t.key).body = Stmt.block t.upSS := rfl

/-- `Upheap`'s locals. -/
def upLs : List LocalDef :=
  [u32L "_i", u32L "_j", u32L "_it", boolL "_stop", Bheap.arrL t.c "_a", ptrL "_p" t.c.elem]

/-- The writes of a walk: moved rows' `idx`, and the block. -/
def walkW (R : List Path) (b : Nat) (w : Path) : Prop := (∃ r ∈ R, w = fldPath r t.ix) ∨ w = ⟨.blk b, []⟩

/-- A move's memory facts: the keys stay, the writes are the walk's, freshness stays. -/
theorem move_facts (hv : t.Valid) {m M : Mem} {b : Nat} {vs : List Value} {R : List Path} {x p : Path} {w w' : Value}
    {n : Nat} (hb : readMem M ⟨.blk b, []⟩ = some (.arr vs)) (hpR : p ∈ R)
    (hroot : ∀ r ∈ x :: R, r.root ≠ .blk b) (hsep : ∀ a ∈ x :: R, ∀ c ∈ x :: R, Sep a c)
    (hk : ∀ r ∈ x :: R, rdP M r t.key = rdP m r t.key) (hpw : PWrites (t.walkW R b) m M) (hf : m.Fresh → M.Fresh) :
    let M' := wrA (wrP M p t.ix w) b vs n w'
    (∀ r ∈ x :: R, rdP M' r t.key = rdP m r t.key) ∧ PWrites (t.walkW R b) m M' ∧ (m.Fresh → M'.Fresh) := by
  intro M'
  have hpr := hroot p (List.mem_cons_of_mem _ hpR)
  refine ⟨fun r hr => ?_, ?_, fun h0 => ?_⟩
  · rw [rdP_wrA_ne (hroot r hr), rdP_wrP_other (hsep p (List.mem_cons_of_mem _ hpR) r hr) (Or.inr hv.key_ix)]
    exact hk r hr
  · exact ThashC.PWrites.wrA (hpw.wrP (Or.inl ⟨p, hpR, rfl⟩) w) (Or.inr rfl) _ _ _
  · refine ThashC.wrA_fresh (ThashC.wrP_fresh (hf h0) _ _ _) ?_ _ _ _
    rw [← ThashC.readMem_root, readMem_blk_wrP hpr, hb]; rfl

/-- **`Upheap(o, x, i)`**: it returns the hole `BheapModel.up` ends at, and
the memory holds `up`'s array with that hole; only the moved rows' `idx` and
the block are written. -/
theorem upheap_call {p : Program} (hv : t.Valid) (hlk : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) {b L : Nat} (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩))
    {A R : List Path} {i : Nat} {x : Path} (hc : t.Cons m b L A i) (hi : i < A.length) (hL : L ≤ 2 ^ 30)
    (hAR : InR R A i) (hroot : ∀ r ∈ x :: R, r.root ≠ .blk b)
    (hsep : ∀ a ∈ x :: R, ∀ c ∈ x :: R, Sep a c) (hkey : ∀ r ∈ x :: R, (t.keyN m r).isSome) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Upheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) =
        .ok (m', some (.u32 (UInt32.ofNat (up (t.kf m) x A i).2))) ∧
      t.Cons m' b L (up (t.kf m) x A i).1 (up (t.kf m) x A i).2 ∧ InR R (up (t.kf m) x A i).1 (up (t.kf m) x A i).2 ∧
      PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) := by
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hE
  have hAL : A.length ≤ L := by obtain ⟨_, _, _, _, h, _⟩ := hc; exact h
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Upheap") (ps := [("row", t.c.eT), ("idx", .scalar .u32)])
    (r := some (.scalar .u32)) (ls := t.upLs) (body := t.upSS) rfl (by
      intro ld hld
      simp only [upLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr x, .u32 (UInt32.ofNat i)]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT), ("idx", .scalar .u32)] [.ptr x, .u32 (UInt32.ofNat i)] t.upLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [upLs]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr x) := by rw [← hloc]; simp only [upLs]; bh_get hown
  have hidx : loc0.get? "idx" = some (.u32 (UInt32.ofNat i)) := by rw [← hloc]; simp only [upLs]; bh_get hown
  have hsome : ∀ y ∈ ["_i", "_j", "_it", "_stop", "_a", "_p"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [upLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> bh_get hown
  have hstop0 : loc0.get? "_stop" = some (.bool false) := by rw [← hloc]; simp only [upLs]; bh_get hown
  let U := up (t.kf m) x
  obtain ⟨m', v, hcall, hv', hcons, hR', hpw, hfr'⟩ :
      ∃ m' v, callAt p d m (t.c.fn "Upheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) = .ok (m', some v) ∧
        v = .u32 (UInt32.ofNat (U A i).2) ∧ t.Cons m' b L (U A i).1 (U A i).2 ∧ InR R (U A i).1 (U A i).2 ∧
        PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) := by
    refine callAt_some (P := fun m' v => v = .u32 (UInt32.ofNat (U A i).2) ∧ t.Cons m' b L (U A i).1 (U A i).2 ∧
        InR R (U A i).1 (U A i).2 ∧ PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh)) hlk hfr t.up_body ?_
    simp only [upSS]
    refine s_var (hsome "_i" (by simp)) (ev_var hidx) ?_
    generalize hl1 : loc0.set "_i" (.u32 (UInt32.ofNat i)) = loc1
    have h1 : ∀ y, y ≠ "_i" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1i : loc1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_i" (by simp)); rw [hw]; rfl
    refine s_var (by rw [h1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hE) ?_
    generalize hl2 : loc1.set "_a" (.ptr ⟨.blk b, []⟩) = loc2
    have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    have h2a : loc2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
    -- the walk
    let I : Nat → CSubset.Store → Prop := fun it σ => ∃ (M : Mem) (A' : List Path) (i' : Nat) (stop : Bool) (loc : Env), σ = M.toStore loc ∧
      loc.get? "_i" = some (.u32 (UInt32.ofNat i')) ∧ loc.get? "_stop" = some (.bool stop) ∧
      loc.get? "_a" = some (.ptr ⟨.blk b, []⟩) ∧ loc.get? "row" = some (.ptr x) ∧
      (loc.get? "_j").isSome ∧ (loc.get? "_p").isSome ∧ (loc.get? "_it").isSome ∧
      t.Cons M b L A' i' ∧ A'.length = A.length ∧ i' < A.length ∧ InR R A' i' ∧
      (stop = true → (A', i') = U A i) ∧ (stop = false → U A' i' = U A i) ∧ it ≤ i ∧ (stop = false → i' + it ≤ i) ∧
      (∀ r ∈ x :: R, rdP M r t.key = rdP m r t.key) ∧ PWrites (t.walkW R b) m M ∧ (m.Fresh → M.Fresh)
    let E : CSubset.Store → Prop := fun σ => ∃ (M : Mem) (loc : Env), σ = M.toStore loc ∧
      loc.get? "_i" = some (.u32 (UInt32.ofNat (U A i).2)) ∧ t.Cons M b L (U A i).1 (U A i).2 ∧
      InR R (U A i).1 (U A i).2 ∧ PWrites (t.walkW R b) m M ∧ (m.Fresh → M.Fresh)
    refine ex_forW_inv (n := 4294967295) rfl I E ?_ ?_
      ⟨m, A, i, false, loc2, rfl, by rw [h2 _ (by decide)]; exact h1i, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hstop0,
        h2a, by rw [h2 _ (by decide), h1 _ (by decide)]; exact hrow,
        by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_j" (by simp),
        by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_p" (by simp),
        by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_it" (by simp),
        hc, rfl, hi, hAR, (fun h => by cases h), (fun _ => rfl), Nat.zero_le _, (fun _ => by omega),
        (fun _ _ => rfl), PWrites.refl _ _, id⟩ ?_
    · rintro it σ hit ⟨M, A', i', stop, loc, rfl, hli, hls, hla, hlr, hlj, hlp, hlit, hcM, hlen, hil, hAR', hst, hnst,
        hitle, hbd, hkM, hpwM, hfM⟩
      rw [toStore_setLocal]
      generalize hlT : loc.set "_it" (.u32 (UInt32.ofNat it)) = loct
      have ht : ∀ y, y ≠ "_it" → loct.get? y = loc.get? y := fun y hy => by rw [← hlT, Env.get?_set_ne _ hy]
      have hi32 : i' < 2 ^ 32 := by omega
      have hguard : evalExpr (M.toStore loct) (land (lt (u32l 0) (rv "_i")) (lnot (rv "_stop"))) =
          .ok (.bool (decide (0 < i') && !stop)) :=
        ev_land_val (ev_lt_u32 (i := 0) rfl (ev_var (by rw [ht _ (by decide)]; exact hli)) (by decide) hi32)
          (ev_lnot (ev_var (by rw [ht _ (by decide)]; exact hls)))
      by_cases hgo : 0 < i' ∧ stop = false
      · obtain ⟨hi0, rfl⟩ := hgo
        have hbd' := hbd rfl
        right
        refine ⟨by rw [hguard]; simp [hi0], ?_⟩
        -- `_j = (_i - 1) >> 1`
        have hjv : evalExpr (M.toStore loct) (.bin .shr (sub (rv "_i") (u32l 1)) (u32l 1)) =
            .ok (.u32 (UInt32.ofNat ((i' - 1) / 2))) := by
          refine (ev_bin_ok (by decide) (by decide)
            (ev_bin_ok (by decide) (by decide) (ev_var (by rw [ht _ (by decide)]; exact hli)) rfl rfl) rfl ?_)
          rw [bin_shr_u32 _ _ (by decide), shr_par hi0 hi32]
        refine s_var (by rw [ht _ (by decide)]; exact hlj) hjv ?_
        generalize hl3 : loct.set "_j" (.u32 (UInt32.ofNat ((i' - 1) / 2))) = loc3
        have h3 : ∀ y, y ≠ "_j" → loc3.get? y = loct.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
        have h3j : loc3.get? "_j" = some (.u32 (UInt32.ofNat ((i' - 1) / 2))) := by
          rw [← hl3, Env.get?_set_self, ht _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlj; rw [hw]; rfl
        -- `_p = a[_j]`
        obtain ⟨vs, hbv, hvl, hvp, hAL', hcs⟩ := id hcM
        have hjl : (i' - 1) / 2 < A'.length := by omega
        have hjc := hcs _ hjl (by omega)
        have hPo := List.getElem?_eq_getElem hjl
        have hjN : (UInt32.ofNat ((i' - 1) / 2)).toNat = (i' - 1) / 2 := toNat_ofNat (by omega)
        refine s_var (by rw [h3 _ (by decide), ht _ (by decide)]; exact hlp)
          (ev_idx (by rw [h3 _ (by decide), ht _ (by decide)]; exact hla) h3j (by rw [← ThashC.readMem_root]; exact hbv)
            (by rw [hjN]; exact hjc.1)) ?_
        generalize hP : A'[(i' - 1) / 2] = P at hjc hPo
        generalize hl4 : loc3.set "_p" (.ptr P) = loc4
        have h4 : ∀ y, y ≠ "_p" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
        have h4p : loc4.get? "_p" = some (.ptr P) := by
          rw [← hl4, Env.get?_set_self, h3 _ (by decide), ht _ (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlp; rw [hw]; rfl
        have hPR : P ∈ R := hP ▸ hAR' _ hjl (by omega)
        have get4 : ∀ y, y ≠ "_p" → y ≠ "_j" → y ≠ "_it" → loc4.get? y = loc.get? y := fun y a b c =>
          by rw [h4 _ a, h3 _ b, ht _ c]
        -- the keys
        obtain ⟨kx, hkx, hdx⟩ := t.key_val (hkey x (List.mem_cons_self ..))
        obtain ⟨kp, hkp, hdp⟩ := t.key_val (hkey P (List.mem_cons_of_mem _ hPR))
        have hcmp : evalExpr (M.toStore loc4) (lt (rf "row" t.key) (rf "_p" t.key)) =
            .ok (.bool (decide (t.kf m x < t.kf m P))) :=
          ev_bin_ok (by decide) (by decide)
            (ev_pq (by rw [get4 _ (by decide) (by decide) (by decide)]; exact hlr)
              (by rw [hkM x (List.mem_cons_self ..)]; exact hkx))
            (ev_pq h4p (by rw [hkM P (List.mem_cons_of_mem _ hPR)]; exact hkp)) (key_lt hdx hdp)
        have hupst : U A' i' = if t.kf m x < t.kf m P then U (A'.set i' P) ((i' - 1) / 2) else (A', i') := by
          obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
          show up (t.kf m) x A' (i'' + 1) = _
          rw [BheapModel.up_succ]
          rw [show (i'' + 1 - 1) / 2 = i'' / 2 by omega] at hPo ⊢
          rw [hPo]
        refine ex_ifB hcmp (fun hlt => ?_) (fun hge => ?_)
        · -- the parent moves down
          have hlt' : t.kf m x < t.kf m P := by simpa using hlt
          have hil' : (UInt32.ofNat i').toNat = i' := toNat_ofNat hi32
          refine ex_cons (x_set_pq h4p hjc.2 (ev_var (by rw [get4 _ (by decide) (by decide) (by decide)]; exact hli))) ?_
          have hpr := hroot P (List.mem_cons_of_mem _ hPR)
          refine ex_cons (x_set_idx (by rw [get4 _ (by decide) (by decide) (by decide)]; exact hla)
            (by rw [get4 _ (by decide) (by decide) (by decide)]; exact hli)
            (by rw [← ThashC.readMem_root, readMem_blk_wrP hpr]; exact hbv) (by rw [hil']; omega) (ev_var h4p)) ?_
          refine s_var (by rw [get4 _ (by decide) (by decide) (by decide)]; exact (by rw [hli]; rfl)) (ev_var (by rw [h4 _ (by decide)]; exact h3j)) ?_
          rw [hil']
          obtain ⟨hk', hpw', hf'⟩ := t.move_facts hv (x := x) (w := .u32 (UInt32.ofNat i')) (w' := .ptr P) (n := i') hbv hPR hroot hsep hkM hpwM hfM
          have hmove := t.cons_move hbv hcM (by omega) hjl (by omega) (by omega)
            (fun s hs hne => hroot _ (List.mem_cons_of_mem _ (hAR' s hs hne)))
            (fun s hs hne s' hs' hne' => hsep _ (List.mem_cons_of_mem _ (hAR' s hs hne)) _ (List.mem_cons_of_mem _ (hAR' s' hs' hne')))
          rw [hP] at hmove
          have hitS : (((((loc4.set "_i" (.u32 (UInt32.ofNat ((i' - 1) / 2))))).get? "_it")).isSome) := by
            rw [Env.get?_set_ne _ (by decide), h4 _ (by decide), h3 _ (by decide), ← hlT, Env.get?_set_self]
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlit; rw [hw]; rfl
          refine ex_nil ⟨rfl, _, A'.set i' P, (i' - 1) / 2, false, _, rfl,
            by rw [Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), ht _ (by decide), hli]; rfl,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hls,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hla,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hlr,
            by rw [Env.get?_set_ne _ (by decide), h4 _ (by decide), h3j]; rfl,
            by rw [Env.get?_set_ne _ (by decide), h4p]; rfl,
            hitS,
            hmove, (by rw [List.length_set, hlen]), (by omega), (hP ▸ hAR'.move hjl (by omega)), (fun h => by cases h),
            (fun _ => by rw [← hnst rfl, hupst, if_pos hlt']), (by omega), (fun _ => by omega), hk', hpw', hf'⟩
        · -- it stays: stop
          have hge' : ¬ t.kf m x < t.kf m P := by simpa using hge
          refine s_var (by rw [get4 _ (by decide) (by decide) (by decide)]; exact (by rw [hls]; rfl)) rfl ?_
          have hitS : (((((loc4.set "_stop" (.bool true))).get? "_it")).isSome) := by
            rw [Env.get?_set_ne _ (by decide), h4 _ (by decide), h3 _ (by decide), ← hlT, Env.get?_set_self]
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlit; rw [hw]; rfl
          refine ex_nil ⟨rfl, M, A', i', true, _, rfl,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hli,
            by rw [Env.get?_set_self, get4 _ (by decide) (by decide) (by decide), hls]; rfl,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hla,
            by rw [Env.get?_set_ne _ (by decide), get4 _ (by decide) (by decide) (by decide)]; exact hlr,
            by rw [Env.get?_set_ne _ (by decide), h4 _ (by decide), h3j]; rfl,
            by rw [Env.get?_set_ne _ (by decide), h4p]; rfl,
            hitS,
            hcM, hlen, hil, hAR', (fun _ => by rw [← hnst rfl, hupst, if_neg hge']), (fun h => by cases h),
            (by omega), (fun h => by cases h), hkM, hpwM, hfM⟩
      · left
        have hfin : U A i = (A', i') := by
          cases stop
          · have hz : i' = 0 := Nat.eq_zero_of_not_pos (fun h => hgo ⟨h, rfl⟩)
            subst hz
            rw [← hnst rfl]; show up (t.kf m) x A' 0 = _; rw [BheapModel.up_zero]
          · exact (hst rfl).symm
        refine ⟨by rw [hguard]; by_cases h0 : 0 < i' <;> simp_all, M, loct, rfl,
          by rw [ht _ (by decide), hfin]; exact hli, by rw [hfin]; exact hcM, by rw [hfin]; exact hAR', hpwM, hfM⟩
    · rintro σ ⟨M, A', i', stop, loc, -, -, -, -, -, -, -, -, -, -, hil, -, -, -, hitle, -⟩
      exfalso; omega
    · rintro σ' ⟨M, loc, rfl, hli, hcM, hAR', hpwM, hfM⟩
      exact ex_ret (x_ret_some (ev_var hli)) ⟨_, rfl, rfl, hcM, hAR', hpwM, hfM⟩
  subst hv'
  exact ⟨m', hcall, hcons, hR', hpw, hfr'⟩

end Bh

end Amcc.Gen.BheapC
