import Amcc.Gen.BheapUp

/-!
# `Bheap`: `Downheap`

`Downheap(parent, row, idx)` walks the hole at `idx` away from the root:
while the hole has a child, it takes the smaller one (the right one only
when strictly smaller), and while that child's key is below `row`'s it moves
up into the hole. It returns the final hole, writing neither `row` nor its
slot. `downheap_call`: it runs as `BheapModel.down` over the array the
memory holds (`Bh.Cons`, of length the owner's `n`), writing only the moved
rows' `idx` and the block.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.BheapModel (down pick kk)

namespace Bh

variable (t : Bh)

/-- The step of `Downheap`'s walk after the child is chosen. -/
def downMove : List Stmt :=
  [ ifte (lt (rf "_p" t.key) (rf "row" t.key))
      [ set (fx "_p" (Bheap.idxF t.c)) (rv "_i"), set (Bheap.at_ "_a" "_i") (rv "_p"), set (lv "_i") (rv "_ch")
      , set (lv "_ch") (add (add (rv "_i") (rv "_i")) (u32l 1)) ]
      [ set (lv "_stop") (bl true) ] ]

/-- `Downheap`'s walk body. -/
def downBody : List Stmt :=
  [ set (lv "_p") (.rd (Bheap.at_ "_a" "_ch"))
  , set (lv "_rc") (add (rv "_ch") (u32l 1))
  , when (lt (rv "_rc") (rv "_n"))
    [ set (lv "_q") (.rd (Bheap.at_ "_a" "_rc"))
    , when (lt (rf "_q" t.key) (rf "_p" t.key)) [set (lv "_ch") (rv "_rc"), set (lv "_p") (rv "_q")] ] ]
  ++ t.downMove

/-- `Downheap`'s statements. -/
def downSS : List Stmt :=
  [ set (lv "_i") (rv "idx"), set (lv "_a") (t.c.rpf "elems"), set (lv "_n") (t.c.rpf "n")
  , set (lv "_ch") (add (add (rv "_i") (rv "_i")) (u32l 1))
  , loopW "_it" maxIt (land (lt (rv "_ch") (rv "_n")) (lnot (rv "_stop"))) t.downBody
  , ret (rv "_i") ]

theorem down_body : (Bheap.downheapDef t.c t.key).body = Stmt.block t.downSS := rfl

/-- `Downheap`'s locals. -/
def downLs : List LocalDef :=
  [u32L "_i", u32L "_ch", u32L "_rc", u32L "_n", u32L "_it", boolL "_stop", Bheap.arrL t.c "_a",
   ptrL "_p" t.c.elem, ptrL "_q" t.c.elem]

theorem ev_add1 {m : Mem} {loc : Env} {x : Ident} {i : Nat} (hx : loc.get? x = some (.u32 (UInt32.ofNat i)))
    (hi : i + 1 < 2 ^ 32) : evalExpr (m.toStore loc) (add (rv x) (u32l 1)) = .ok (.u32 (UInt32.ofNat (i + 1))) := by
  refine ev_bin_ok (by decide) (by decide) (ev_var hx) rfl ?_
  rw [bin_add_u32]; congr 2
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, toNat_ofNat (by omega), toNat_ofNat hi]; simp; omega

theorem ev_dbl1 {m : Mem} {loc : Env} {x : Ident} {i : Nat} (hx : loc.get? x = some (.u32 (UInt32.ofNat i)))
    (hi : 2 * i + 1 < 2 ^ 32) :
    evalExpr (m.toStore loc) (add (add (rv x) (rv x)) (u32l 1)) = .ok (.u32 (UInt32.ofNat (2 * i + 1))) := by
  refine ev_bin_ok (by decide) (by decide) (ev_bin_ok (by decide) (by decide) (ev_var hx) (ev_var hx) rfl) rfl ?_
  rw [bin_add_u32]; congr 2
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_add, toNat_ofNat (by omega), toNat_ofNat hi]; simp; omega

/-- **`Downheap(o, x, i)`**, `n` the array's length: it returns the hole
`BheapModel.down` ends at, and the memory holds `down`'s array with that
hole; only the moved rows' `idx` and the block are written. -/
theorem downheap_call {p : Program} (hv : t.Valid)
    (hlk : lookupFun p (t.c.fn "Downheap") = .ok (Bheap.downheapDef t.c t.key))
    {m : Mem} {o : Path} (hown : OwnerAt t.c o) {b L : Nat} (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩))
    {A R : List Path} {i : Nat} {x : Path} (hn : rdP m o t.nN = some (.u32 (UInt32.ofNat A.length)))
    (hc : t.Cons m b L A i) (hi : i < A.length) (hL : L ≤ 2 ^ 30)
    (hAR : InR R A i) (hroot : ∀ r ∈ x :: R, r.root ≠ .blk b)
    (hsep : ∀ a ∈ x :: R, ∀ c ∈ x :: R, Sep a c) (hkey : ∀ r ∈ x :: R, (t.keyN m r).isSome) (d : Nat) :
    ∃ m', callAt p d m (t.c.fn "Downheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) =
        .ok (m', some (.u32 (UInt32.ofNat (down (t.kf m) x A i).2))) ∧
      t.Cons m' b L (down (t.kf m) x A i).1 (down (t.kf m) x A i).2 ∧ InR R (down (t.kf m) x A i).1 (down (t.kf m) x A i).2 ∧
      PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) := by
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hE
  have hAL : A.length ≤ L := by obtain ⟨_, _, _, _, h, _⟩ := hc; exact h
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Downheap") (ps := [("row", t.c.eT), ("idx", .scalar .u32)])
    (r := some (.scalar .u32)) (ls := t.downLs) (body := t.downSS) rfl (by
      intro ld hld
      simp only [downLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr x, .u32 (UInt32.ofNat i)]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT), ("idx", .scalar .u32)] [.ptr x, .u32 (UInt32.ofNat i)] t.downLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [downLs]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr x) := by rw [← hloc]; simp only [downLs]; bh_get hown
  have hidx : loc0.get? "idx" = some (.u32 (UInt32.ofNat i)) := by rw [← hloc]; simp only [downLs]; bh_get hown
  have hsome : ∀ y ∈ ["_i", "_ch", "_rc", "_n", "_it", "_stop", "_a", "_p", "_q"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [downLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bh_get hown
  have hstop0 : loc0.get? "_stop" = some (.bool false) := by rw [← hloc]; simp only [downLs]; bh_get hown
  let D := down (t.kf m) x
  have hN : A.length ≤ 2 ^ 30 := by omega
  obtain ⟨m', v, hcall, hv', hcons, hR', hpw, hfr'⟩ :
      ∃ m' v, callAt p d m (t.c.fn "Downheap") (argsV t.c o ++ [.ptr x, .u32 (UInt32.ofNat i)]) = .ok (m', some v) ∧
        v = .u32 (UInt32.ofNat (D A i).2) ∧ t.Cons m' b L (D A i).1 (D A i).2 ∧ InR R (D A i).1 (D A i).2 ∧
        PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh) := by
    refine callAt_some (P := fun m' v => v = .u32 (UInt32.ofNat (D A i).2) ∧ t.Cons m' b L (D A i).1 (D A i).2 ∧
        InR R (D A i).1 (D A i).2 ∧ PWrites (t.walkW R b) m m' ∧ (m.Fresh → m'.Fresh)) hlk hfr t.down_body ?_
    simp only [downSS]
    refine s_var (hsome "_i" (by simp)) (ev_var hidx) ?_
    generalize hl1 : loc0.set "_i" (.u32 (UInt32.ofNat i)) = loc1
    have h1 : ∀ y, y ≠ "_i" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1i : loc1.get? "_i" = some (.u32 (UInt32.ofNat i)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_i" (by simp)); rw [hw]; rfl
    refine s_var (by rw [h1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hE) ?_
    generalize hl2 : loc1.set "_a" (.ptr ⟨.blk b, []⟩) = loc2
    have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
    refine s_var (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_n" (by simp))
      (ev_pq (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar) hn) ?_
    generalize hl3 : loc2.set "_n" (.u32 (UInt32.ofNat A.length)) = loc3
    have h3 : ∀ y, y ≠ "_n" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    refine s_var (by rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_ch" (by simp))
      (ev_dbl1 (by rw [h3 _ (by decide), h2 _ (by decide)]; exact h1i) (by omega)) ?_
    generalize hl4 : loc3.set "_ch" (.u32 (UInt32.ofNat (2 * i + 1))) = loc4
    have h4 : ∀ y, y ≠ "_ch" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have g4 : ∀ y, y ≠ "_ch" → y ≠ "_n" → y ≠ "_a" → y ≠ "_i" → loc4.get? y = loc0.get? y := fun y a b c e => by
      rw [h4 _ a, h3 _ b, h2 _ c, h1 _ e]
    -- the walk
    let I : Nat → CSubset.Store → Prop := fun it σ => ∃ (M : Mem) (A' : List Path) (i' : Nat) (stop : Bool) (loc : Env),
      σ = M.toStore loc ∧
      loc.get? "_i" = some (.u32 (UInt32.ofNat i')) ∧
      (∃ w, loc.get? "_ch" = some (.u32 w) ∧ (stop = false → w = UInt32.ofNat (2 * i' + 1))) ∧
      loc.get? "_n" = some (.u32 (UInt32.ofNat A.length)) ∧ loc.get? "_stop" = some (.bool stop) ∧
      loc.get? "_a" = some (.ptr ⟨.blk b, []⟩) ∧ loc.get? "row" = some (.ptr x) ∧
      (loc.get? "_rc").isSome ∧ (loc.get? "_p").isSome ∧ (loc.get? "_q").isSome ∧ (loc.get? "_it").isSome ∧
      t.Cons M b L A' i' ∧ A'.length = A.length ∧ i' < A.length ∧ InR R A' i' ∧
      (stop = true → (A', i') = D A i) ∧ (stop = false → D A' i' = D A i) ∧ it ≤ i' + 1 ∧ (stop = false → it ≤ i') ∧
      (∀ r ∈ x :: R, rdP M r t.key = rdP m r t.key) ∧ PWrites (t.walkW R b) m M ∧ (m.Fresh → M.Fresh)
    let E : CSubset.Store → Prop := fun σ => ∃ (M : Mem) (loc : Env), σ = M.toStore loc ∧
      loc.get? "_i" = some (.u32 (UInt32.ofNat (D A i).2)) ∧ t.Cons M b L (D A i).1 (D A i).2 ∧
      InR R (D A i).1 (D A i).2 ∧ PWrites (t.walkW R b) m M ∧ (m.Fresh → M.Fresh)
    have h4ch : loc4.get? "_ch" = some (.u32 (UInt32.ofNat (2 * i + 1))) := by
      rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ch" (by simp)); rw [hw]; rfl
    have h4n : loc4.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
      rw [h4 _ (by decide), ← hl3, Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp)); rw [hw]; rfl
    have h4a : loc4.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [h4 _ (by decide), h3 _ (by decide), ← hl2, Env.get?_set_self, h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
    refine ex_forW_inv (n := 4294967295) rfl I E ?_ ?_
      ⟨m, A, i, false, loc4, rfl, by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide)]; exact h1i,
        ⟨_, h4ch, fun _ => rfl⟩, h4n,
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hstop0, h4a,
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hrow,
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_rc" (by simp),
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_p" (by simp),
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_q" (by simp),
        by rw [g4 _ (by decide) (by decide) (by decide) (by decide)]; exact hsome "_it" (by simp),
        hc, rfl, hi, hAR, (fun h => by cases h), (fun _ => rfl), by omega, (fun _ => by omega),
        (fun _ _ => rfl), PWrites.refl _ _, id⟩ ?_
    · rintro it σ hit ⟨M, A', i', stop, loc, rfl, hli, ⟨wch, hlch, hwch⟩, hln, hls, hla, hlr, hlrc, hlp, hlq, hlit, hcM, hlen, hil,
        hAR', hst, hnst, hitle, hbd, hkM, hpwM, hfM⟩
      rw [toStore_setLocal]
      generalize hlT : loc.set "_it" (.u32 (UInt32.ofNat it)) = loct
      have ht : ∀ y, y ≠ "_it" → loct.get? y = loc.get? y := fun y hy => by rw [← hlT, Env.get?_set_ne _ hy]
      have hguard : evalExpr (M.toStore loct) (land (lt (rv "_ch") (rv "_n")) (lnot (rv "_stop"))) =
          .ok (.bool (decide (wch < UInt32.ofNat A.length) && !stop)) :=
        ev_land_val (ev_bin_ok (by decide) (by decide) (ev_var (by rw [ht _ (by decide)]; exact hlch))
          (ev_var (by rw [ht _ (by decide)]; exact hln)) rfl) (ev_lnot (ev_var (by rw [ht _ (by decide)]; exact hls)))
      by_cases hgo : 2 * i' + 1 < A.length ∧ stop = false
      · obtain ⟨hch, rfl⟩ := hgo
        have hbd' := hbd rfl
        have hw := hwch rfl
        subst hw
        right
        have hdec : decide (UInt32.ofNat (2 * i' + 1) < UInt32.ofNat A.length) = true := by
          rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt, toNat_ofNat (show 2 * i' + 1 < 2 ^ 32 by omega),
            toNat_ofNat (show A.length < 2 ^ 32 by omega)]; exact hch
        refine ⟨by rw [hguard, hdec]; rfl, ?_⟩
        obtain ⟨vs, hbv, hvl, hvp, hAL', hcs⟩ := id hcM
        have hchl : 2 * i' + 1 < A'.length := by omega
        have hcc := hcs _ hchl (by omega)
        have hbv' : M.hp.get? b = some (.arr vs) := by rw [← ThashC.readMem_root]; exact hbv
        -- `_p = a[_ch]`, `_rc = _ch + 1`
        simp only [downBody, List.cons_append]
        refine s_var (by rw [ht _ (by decide)]; exact hlp)
          (ev_idx (by rw [ht _ (by decide)]; exact hla) (by rw [ht _ (by decide)]; exact hlch) hbv'
            (by rw [toNat_ofNat (by omega)]; exact hcc.1)) ?_
        generalize hl5 : loct.set "_p" (.ptr A'[2 * i' + 1]) = loc5
        have h5 : ∀ y, y ≠ "_p" → loc5.get? y = loct.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
        have h5p : loc5.get? "_p" = some (.ptr A'[2 * i' + 1]) := by
          rw [← hl5, Env.get?_set_self, ht _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlp; rw [hw]; rfl
        refine s_var (by rw [h5 _ (by decide), ht _ (by decide)]; exact hlrc)
          (ev_add1 (by rw [h5 _ (by decide), ht _ (by decide)]; exact hlch) (by omega)) ?_
        generalize hl6 : loc5.set "_rc" (.u32 (UInt32.ofNat (2 * i' + 1 + 1))) = loc6
        have h6 : ∀ y, y ≠ "_rc" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
        have h6rc : loc6.get? "_rc" = some (.u32 (UInt32.ofNat (2 * i' + 1 + 1))) := by
          rw [← hl6, Env.get?_set_self, h5 _ (by decide), ht _ (by decide)]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlrc; rw [hw]; rfl
        have g6 : ∀ y, y ≠ "_rc" → y ≠ "_p" → y ≠ "_it" → loc6.get? y = loc.get? y := fun y a b c => by
          rw [h6 _ a, h5 _ b, ht _ c]
        -- the chosen child
        let c := pick (t.kf m) A' i'
        have hcge := BheapModel.pick_ge (t.kf m) A' i'
        have hcle := BheapModel.pick_le (t.kf m) A' i'
        have hcl : c < A'.length := by
          show pick (t.kf m) A' i' < A'.length
          unfold pick; split
          · rename_i h; exact h.1
          · exact hchl
        have hccs := hcs c hcl (by omega)
        have hcR : A'[c] ∈ R := hAR' _ hcl (by omega)
        -- after the choice: `_ch` is the child, `_p` its row
        have hmove : ∀ loc', loc'.get? "_ch" = some (.u32 (UInt32.ofNat c)) → loc'.get? "_p" = some (.ptr A'[c]) →
            (∀ y, y ≠ "_ch" → y ≠ "_p" → y ≠ "_rc" → y ≠ "_q" → y ≠ "_it" → loc'.get? y = loc.get? y) →
            (loc'.get? "_rc").isSome → (loc'.get? "_q").isSome → (loc'.get? "_it").isSome →
            Ex p (cl p d) t.downMove (M.toStore loc') (fun σ₁ o => o = .normal ∧ I (it + 1) σ₁) := by
          intro loc' hch' hp' hfr' hrc' hq' hit'
          obtain ⟨kx, hkx, hdx⟩ := t.key_val (hkey x (List.mem_cons_self ..))
          obtain ⟨kp, hkp, hdp⟩ := t.key_val (hkey _ (List.mem_cons_of_mem _ hcR))
          have hcmp : evalExpr (M.toStore loc') (lt (rf "_p" t.key) (rf "row" t.key)) =
              .ok (.bool (decide (t.kf m A'[c] < t.kf m x))) :=
            ev_bin_ok (by decide) (by decide)
              (ev_pq hp' (by rw [hkM _ (List.mem_cons_of_mem _ hcR)]; exact hkp))
              (ev_pq (by rw [hfr' _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlr)
                (by rw [hkM x (List.mem_cons_self ..)]; exact hkx)) (key_lt hdp hdx)
          have hdst : D A' i' = if t.kf m A'[c] < t.kf m x then D (A'.set i' A'[c]) c else (A', i') := by
            show down (t.kf m) x A' i' = _
            rw [BheapModel.down_eq, if_pos hchl, List.getElem?_eq_getElem hcl]
          have get' : ∀ y, y ≠ "_ch" → y ≠ "_p" → y ≠ "_rc" → y ≠ "_q" → y ≠ "_it" → loc'.get? y = loc.get? y := hfr'
          simp only [downMove]
          refine ex_ifB hcmp (fun hlt => ?_) (fun hge => ?_)
          · have hlt' : t.kf m A'[c] < t.kf m x := by simpa using hlt
            have hil' : (UInt32.ofNat i').toNat = i' := toNat_ofNat (by omega)
            have hli' : loc'.get? "_i" = some (.u32 (UInt32.ofNat i')) := by
              rw [get' _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hli
            have hla' : loc'.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
              rw [get' _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hla
            refine ex_cons (x_set_pq hp' hccs.2 (ev_var hli')) ?_
            have hpr := hroot _ (List.mem_cons_of_mem _ hcR)
            refine ex_cons (x_set_idx hla' hli' (by rw [← ThashC.readMem_root, readMem_blk_wrP hpr]; exact hbv)
              (by rw [hil']; omega) (ev_var hp')) ?_
            refine s_var (by rw [hli']; rfl) (ev_var hch') ?_
            have hli2 : (loc'.set "_i" (.u32 (UInt32.ofNat c))).get? "_i" = some (.u32 (UInt32.ofNat c)) := by
              rw [Env.get?_set_self, hli']; rfl
            refine s_var (by rw [Env.get?_set_ne _ (by decide), hch']; rfl) (ev_dbl1 hli2 (by omega)) ?_
            rw [hil']
            obtain ⟨hk', hpw', hf'⟩ := t.move_facts hv (x := x) (w := .u32 (UInt32.ofNat i')) (w' := .ptr A'[c]) (n := i')
              hbv hcR hroot hsep hkM hpwM hfM
            have hmv := t.cons_move hbv hcM (by omega) hcl (by omega) (by omega)
              (fun s hs hne => hroot _ (List.mem_cons_of_mem _ (hAR' s hs hne)))
              (fun s hs hne s' hs' hne' => hsep _ (List.mem_cons_of_mem _ (hAR' s hs hne)) _ (List.mem_cons_of_mem _ (hAR' s' hs' hne')))
            have hfin : ((loc'.set "_i" (.u32 (UInt32.ofNat c))).set "_ch" (.u32 (UInt32.ofNat (2 * c + 1)))).get? "_i" =
                some (.u32 (UInt32.ofNat c)) := by
              rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, hli']; rfl
            have gf : ∀ y, y ≠ "_ch" → y ≠ "_i" → y ≠ "_p" → y ≠ "_rc" → y ≠ "_q" → y ≠ "_it" →
                ((loc'.set "_i" (.u32 (UInt32.ofNat c))).set "_ch" (.u32 (UInt32.ofNat (2 * c + 1)))).get? y = loc.get? y :=
              fun y a b e f g h => by rw [Env.get?_set_ne _ a, Env.get?_set_ne _ b, get' _ a e f g h]
            have hchF : ((loc'.set "_i" (.u32 (UInt32.ofNat c))).set "_ch" (.u32 (UInt32.ofNat (2 * c + 1)))).get? "_ch" =
                some (.u32 (UInt32.ofNat (2 * c + 1))) := by
              rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), hch']; rfl
            have hsF : ∀ y, (loc'.get? y).isSome →
                (((loc'.set "_i" (.u32 (UInt32.ofNat c))).set "_ch" (.u32 (UInt32.ofNat (2 * c + 1)))).get? y).isSome :=
              fun y h => by rw [Env.isSome_get?_set, Env.isSome_get?_set]; exact h
            refine ex_nil ⟨rfl, _, A'.set i' A'[c], c, false, _, rfl, hfin, ⟨_, hchF, fun _ => rfl⟩,
              by rw [gf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hln,
              by rw [gf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hls,
              by rw [gf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hla,
              by rw [gf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlr,
              hsF _ hrc', hsF _ (by rw [hp']; rfl), hsF _ hq', hsF _ hit',
              hmv, by rw [List.length_set, hlen], by omega, hAR'.move hcl (by omega), (fun h => by cases h),
              (fun _ => by rw [← hnst rfl, hdst, if_pos hlt']), by omega, (fun _ => by omega), hk', hpw', hf'⟩
          · have hge' : ¬ t.kf m A'[c] < t.kf m x := by simpa using hge
            refine s_var (by rw [get' _ (by decide) (by decide) (by decide) (by decide) (by decide), hls]; rfl) rfl ?_
            have gs : ∀ y, y ≠ "_stop" → y ≠ "_ch" → y ≠ "_p" → y ≠ "_rc" → y ≠ "_q" → y ≠ "_it" →
                (loc'.set "_stop" (.bool true)).get? y = loc.get? y :=
              fun y a b e f g h => by rw [Env.get?_set_ne _ a, get' _ b e f g h]
            have hsS : ∀ y, (loc'.get? y).isSome → ((loc'.set "_stop" (.bool true)).get? y).isSome :=
              fun y h => by rw [Env.isSome_get?_set]; exact h
            refine ex_nil ⟨rfl, M, A', i', true, _, rfl,
              by rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hli,
              ⟨_, by rw [Env.get?_set_ne _ (by decide)]; exact hch', fun h => by cases h⟩,
              by rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hln,
              by rw [Env.get?_set_self, get' _ (by decide) (by decide) (by decide) (by decide) (by decide), hls]; rfl,
              by rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hla,
              by rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlr,
              hsS _ hrc', hsS _ (by rw [hp']; rfl), hsS _ hq', hsS _ hit',
              hcM, hlen, hil, hAR', (fun _ => by rw [← hnst rfl, hdst, if_neg hge']), (fun h => by cases h),
              by omega, (fun h => by cases h), hkM, hpwM, hfM⟩
        -- `when (_rc < _n)`
        have hrcv : evalExpr (M.toStore loc6) (lt (rv "_rc") (rv "_n")) = .ok (.bool (decide (2 * i' + 1 + 1 < A.length))) :=
          ev_lt_u32 (ev_var h6rc) (ev_var (by rw [g6 _ (by decide) (by decide) (by decide)]; exact hln)) (by omega) (by omega)
        refine ex_whenB hrcv (fun hrc => ?_) (fun hrc => ?_)
        · have hrc' : 2 * i' + 1 + 1 < A'.length := by simp at hrc; omega
          have hrcc := hcs _ hrc' (by omega)
          refine s_var (by rw [g6 _ (by decide) (by decide) (by decide)]; exact hlq)
            (ev_idx (by rw [g6 _ (by decide) (by decide) (by decide)]; exact hla) h6rc hbv'
              (by rw [toNat_ofNat (by omega)]; exact hrcc.1)) ?_
          generalize hl7 : loc6.set "_q" (.ptr A'[2 * i' + 1 + 1]) = loc7
          have h7 : ∀ y, y ≠ "_q" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
          have h7q : loc7.get? "_q" = some (.ptr A'[2 * i' + 1 + 1]) := by
            rw [← hl7, Env.get?_set_self, g6 _ (by decide) (by decide) (by decide)]
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlq; rw [hw]; rfl
          have hqR : A'[2 * i' + 1 + 1] ∈ R := hAR' _ hrc' (by omega)
          have hpR : A'[2 * i' + 1] ∈ R := hAR' _ hchl (by omega)
          obtain ⟨kq, hkq, hdq⟩ := t.key_val (hkey _ (List.mem_cons_of_mem _ hqR))
          obtain ⟨kp, hkp, hdp⟩ := t.key_val (hkey _ (List.mem_cons_of_mem _ hpR))
          have hcmp : evalExpr (M.toStore loc7) (lt (rf "_q" t.key) (rf "_p" t.key)) =
              .ok (.bool (decide (t.kf m A'[2 * i' + 1 + 1] < t.kf m A'[2 * i' + 1]))) :=
            ev_bin_ok (by decide) (by decide) (ev_pq h7q (by rw [hkM _ (List.mem_cons_of_mem _ hqR)]; exact hkq))
              (ev_pq (by rw [h7 _ (by decide), h6 _ (by decide)]; exact h5p)
                (by rw [hkM _ (List.mem_cons_of_mem _ hpR)]; exact hkp)) (key_lt hdq hdp)
          have hpick : c = if t.kf m A'[2 * i' + 1 + 1] < t.kf m A'[2 * i' + 1] then 2 * i' + 1 + 1 else 2 * i' + 1 := by
            show pick (t.kf m) A' i' = _
            unfold pick
            simp only [kk, List.getElem?_eq_getElem hrc', List.getElem?_eq_getElem hchl, Option.map_some,
              Option.getD_some, show 2 * i' + 2 = 2 * i' + 1 + 1 by omega]
            by_cases hl : t.kf m A'[2 * i' + 1 + 1] < t.kf m A'[2 * i' + 1]
            · rw [if_pos ⟨hrc', hl⟩, if_pos hl]
            · rw [if_neg (fun h => hl h.2), if_neg hl]
          refine ex_whenB hcmp (fun hl => ?_) (fun hl => ?_)
          · have hl' : t.kf m A'[2 * i' + 1 + 1] < t.kf m A'[2 * i' + 1] := by simpa using hl
            have hce : c = 2 * i' + 1 + 1 := by rw [hpick, if_pos hl']
            refine s_var (by rw [h7 _ (by decide), h6 _ (by decide), h5 _ (by decide), ht _ (by decide)]; exact (by rw [hlch]; rfl))
              (ev_var (by rw [h7 _ (by decide)]; exact h6rc)) ?_
            refine s_var (by rw [Env.get?_set_ne _ (by decide), h7 _ (by decide), h6 _ (by decide), h5p]; rfl)
              (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact h7q)) ?_
            refine hmove _ (by rw [Env.get?_set_ne _ (by decide), Env.get?_set_self, h7 _ (by decide), h6 _ (by decide),
                h5 _ (by decide), ht _ (by decide), hlch, hce]; rfl)
              (by rw [Env.get?_set_self, Env.get?_set_ne _ (by decide), h7 _ (by decide), h6 _ (by decide), h5p]
                  simp only [hce]; rfl)
              (fun y a b e f g => by
                rw [Env.get?_set_ne _ b, Env.get?_set_ne _ a, h7 _ f, h6 _ e, h5 _ b, ht _ g])
              (by rw [Env.isSome_get?_set, Env.isSome_get?_set, h7 _ (by decide), h6rc]; rfl)
              (by rw [Env.isSome_get?_set, Env.isSome_get?_set, h7q]; rfl)
              (by rw [Env.isSome_get?_set, Env.isSome_get?_set, h7 _ (by decide), h6 _ (by decide), h5 _ (by decide),
                ← hlT, Env.isSome_get?_set]; exact hlit)
          · have hl' : ¬ t.kf m A'[2 * i' + 1 + 1] < t.kf m A'[2 * i' + 1] := by simpa using hl
            have hce : c = 2 * i' + 1 := by rw [hpick, if_neg hl']
            refine hmove _ (by rw [h7 _ (by decide), h6 _ (by decide), h5 _ (by decide), ht _ (by decide), hlch, hce])
              (by rw [h7 _ (by decide), h6 _ (by decide), h5p]; simp only [hce])
              (fun y a b e f g => by rw [h7 _ f, h6 _ e, h5 _ b, ht _ g])
              (by rw [h7 _ (by decide), h6rc]; rfl) (by rw [h7q]; rfl)
              (by rw [h7 _ (by decide), h6 _ (by decide), h5 _ (by decide), ← hlT, Env.isSome_get?_set]; exact hlit)
        · have hce : c = 2 * i' + 1 := by
            show pick (t.kf m) A' i' = _
            unfold pick; rw [if_neg (fun h => by simp at hrc; omega)]
          refine hmove _ (by rw [h6 _ (by decide), h5 _ (by decide), ht _ (by decide), hlch, hce])
            (by rw [h6 _ (by decide), h5p]; simp only [hce])
            (fun y a b e f g => by rw [h6 _ e, h5 _ b, ht _ g])
            (by rw [h6rc]; rfl) (by rw [h6 _ (by decide), h5 _ (by decide), ht _ (by decide)]; exact hlq)
            (by rw [h6 _ (by decide), h5 _ (by decide), ← hlT, Env.isSome_get?_set]; exact hlit)
      · left
        have hfin : D A i = (A', i') := by
          cases stop
          · have hz : ¬ 2 * i' + 1 < A'.length := fun h => hgo ⟨by omega, rfl⟩
            rw [← hnst rfl]; show down (t.kf m) x A' i' = _; rw [BheapModel.down_eq, if_neg hz]
          · exact (hst rfl).symm
        have hgf : (decide (wch < UInt32.ofNat A.length) && !stop) = false := by
          cases stop
          · rw [hwch rfl]
            have : ¬ 2 * i' + 1 < A.length := fun h => hgo ⟨h, rfl⟩
            have hdec : decide (UInt32.ofNat (2 * i' + 1) < UInt32.ofNat A.length) = false := by
              rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt, toNat_ofNat (show 2 * i' + 1 < 2 ^ 32 by omega),
                toNat_ofNat (show A.length < 2 ^ 32 by omega)]; exact this
            rw [hdec]; rfl
          · simp
        refine ⟨by rw [hguard, hgf], M, loct, rfl,
          by rw [ht _ (by decide), hfin]; exact hli, by rw [hfin]; exact hcM, by rw [hfin]; exact hAR', hpwM, hfM⟩
    · rintro σ ⟨M, A', i', stop, loc, -, -, -, -, -, -, -, -, -, -, -, -, -, hil, -, -, -, hitle, -⟩
      exfalso; omega
    · rintro σ' ⟨M, loc, rfl, hli, hcM, hAR', hpwM, hfM⟩
      exact ex_ret (x_ret_some (ev_var hli)) ⟨_, rfl, rfl, hcM, hAR', hpwM, hfM⟩
  subst hv'
  exact ⟨m', hcall, hcons, hR', hpw, hfr'⟩

end Bh

end Amcc.Gen.BheapC
