import Amcc.Gen.OhashInsert

/-!
# The open `Thash`: `InsertMaybe`, run, `Reserve` needed only with its count

`insertMaybe_core_room`: as `insertMaybe_core` (`Amcc/Gen/OhashInsCore.lean`),
with `Reserve`'s behaviour needed only from a memory whose slot count is the
caller's (`rdP m1 o t.sN = rdP m o t.sN`). A program whose `Reserve` is
specified only when no growth is needed (a store run with its tables
reserved) still gets `InsertMaybe`'s run. A copy of `insertMaybe_core`'s
proof; the call to `hres` passes the count.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.OhashC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_eq)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.ThashC (hashV band_mask hash_call overlaps_root_ne)
open Amcc.Gen.Ohash (wrap dist slot HashOK)

namespace Oh

variable (t : Oh)

/-- **`InsertMaybe(o, q)`**, `q` not in the set and ready, with `Reserve`
doing what its specification says (`hres`): it traps when the growth it
needs is refused, only when the slots were fewer than `2 (|rs| + 1)`;
otherwise it returns `true` exactly when no row of the set has `q`'s key,
and then the memory holds `q :: rs`, else still `rs`; only the owner's
fields, the rows' and `q`'s stored hash and flag, and the old slot array are
written; with enough slots before, their count is unchanged. -/
theorem insertMaybe_core_room (hv : t.Valid) {p : Program}
    (hlkI : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ohash.insertMaybeDef t.c t.key))
    (hlkH : lookupFun p (t.c.fn "Hash") = .ok (Thash.hashDef t.c t.kt))
    {m : Mem} {o : Path} {rs : List Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hfresh : m.Fresh)
    {q : Path} (hq : q ∉ rs) (hrdy : t.Ready m q) (hsq : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat)
    (hres : ∀ m1, t.Rep m1 o rs → m1.Fresh → rdP m1 o t.sN = rdP m o t.sN → t.reserveOut p d m1 o rs 1) :
    (∃ kt nb', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap kt) ∧
      m.al.grant m.ah ⟨.strct (Ohash.slotS t.c), some nb'⟩ = false ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → S0.toNat < 2 * (rs.length + 1)) ∨
    ∃ m' w, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool w)) ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧
      (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ S0 : UInt32, rdP m o t.sN = some (.u32 S0) → 2 * (rs.length + 1) ≤ S0.toNat → rdP m' o t.sN = rdP m o t.sN := by
  have hd := hv.distinct
  have hsn := t.hv_not_slot
  have hg := t.rep_glob hr hown
  obtain ⟨hinl, hhvS, kvq, hkvq, hdq⟩ := hrdy
  obtain ⟨kq, hkq⟩ := Option.isSome_iff_exists.mp hdq
  have hkeyq : t.keyN m q = some kq := by unfold keyN; rw [hkvq]; exact hkq
  have hSq : ∀ x, x ∈ rs → Sep q x := fun x hx => hsq q x (Or.inr (by simp)) (Or.inr (by simp [hx]))
  have hSoq : Sep o q := hsq o q (Or.inl rfl) (Or.inr (by simp))
  have hqne : ∀ x ∈ rs, x ≠ q := fun x hx e => hq (e ▸ hx)
  have hSr : ∀ a x, a ∈ rs → x ∈ rs → Sep a x := fun a x ha hx =>
    hsq a x (Or.inr (by simp [ha])) (Or.inr (by simp [hx]))
  have hSo : ∀ x ∈ rs, Sep o x := fun x hx => hsq o x (Or.inl rfl) (Or.inr (by simp [hx]))
  have hnotpar : ∀ f, f ∈ t.rowFields → f ∉ t.parFields := fun f hf h' => hd.row_par f hf f h' rfl
  -- the frame
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "InsertMaybe") (ps := [("row", t.c.eT)])
    (r := some (.scalar .bool)) (ls := t.insLs) (body := t.insertSS) (by unfold insertSS insSS FieldCtx.args; cases t.c.glob <;> rfl)
    (by
      intro ld hld
      simp only [insLs, List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] t.insLs = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; simp only [insLs]; oh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; simp only [insLs]; oh_get hown
  have hsome : ∀ y ∈ ["_ret", "_h", "_m", "_i", "_it", "_bd", "_s", "_e"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]; simp only [insLs]
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> oh_get hown
  -- `_ret = true`; the flag is clear
  have hx1 := x_set_var (p := p) (c := cl p (d + 2)) (m := m) (loc := loc0)
    (Option.isSome_iff_exists.mp (hsome "_ret" (by simp))).choose_spec (rfl : evalExpr _ (bl true) = .ok (.bool true))
  generalize hl1 : loc0.set "_ret" (.bool true) = loc1 at hx1
  have h1 : ∀ y, y ≠ "_ret" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1ret : loc1.get? "_ret" = some (.bool true) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ret" (by simp)); rw [hw]; rfl
  have h1row : loc1.get? "row" = some (.ptr q) := by rw [h1 _ (by decide)]; exact hrow
  have h1par : loc1.get? "parent" = some (.ptr o) := by rw [h1 _ (by decide)]; exact hpar
  have hflag : evalExpr (m.toStore loc1) (lnot (rf "row" (Ohash.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq h1row hinl)
  -- the hash, stored
  have hx2 := x_call_some (p := p) (d := d + 1) (m := m) (loc := loc1) (x := "_h")
    (Option.isSome_iff_exists.mp (show (loc1.get? "_h").isSome by rw [h1 _ (by decide)]; exact hsome "_h" (by simp))).choose_spec
    (args1 (ev_pq h1row hkvq)) (hash_call hlkH hdq m (d + 1))
  generalize hl2 : loc1.set "_h" (.u32 (hashV kvq)) = loc2 at hx2
  have h2 : ∀ y, y ≠ "_h" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2h : loc2.get? "_h" = some (.u32 (hashV kvq)) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_h" (by simp)); rw [hw]; rfl
  have h2row : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide)]; exact h1row
  have h2par : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide)]; exact h1par
  obtain ⟨hv0, hhv0⟩ := Option.isSome_iff_exists.mp hhvS
  have hx3 := x_set_pq (p := p) (c := cl p (d + 2)) h2row hhv0 (ev_var h2h)
  generalize hm1 : wrP m q t.hv (.u32 (hashV kvq)) = m1 at hx3
  -- `q` is outside the slot array; the representation is kept by the hash write
  have hqbk : ∀ b, rdP m o t.sE = some (.ptr ⟨.blk b, []⟩) → q.root ≠ .blk b := fun b hb =>
    t.out_slots hr hsn hb (by rw [hhv0]; rfl)
  have hr1 : t.Rep m1 o rs := t.rep_frame hr (fun r hfp => by
    rw [← hm1]
    refine readMem_wrP_of ?_
    rcases hfp with ⟨f, hf, rfl⟩ | ⟨x, f, hx, hf, rfl⟩ | ⟨b, hb, s, rfl⟩
    · exact ThashC.fld_nov hSoq.symm (fun _ e => hnotpar t.hv (by simp [rowFields]) (e ▸ hf))
    · exact ThashC.fld_nov (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    · exact overlaps_root_ne (by simp [fldPath]; exact hqbk b hb))
  have hfresh1 : m1.Fresh := by rw [← hm1]; exact ThashC.wrP_fresh hfresh _ _ _
  have hagm1 := Ins.wrP_al_ah m q t.hv (.u32 (hashV kvq))
  rw [hm1] at hagm1
  have hsN1 : rdP m1 o t.sN = rdP m o t.sN := by
    rw [← hm1]; exact Ins.rdP_wrP_other hSoq.symm (fun _ e => hnotpar t.hv (by simp [rowFields]) (e ▸ by simp [parFields]))
  have hsE1 : rdP m1 o t.sE = rdP m o t.sE := by
    rw [← hm1]; exact Ins.rdP_wrP_other hSoq.symm (fun _ e => hnotpar t.hv (by simp [rowFields]) (e ▸ by simp [parFields]))
  -- `Reserve(1)`
  have hargsR : (t.c.args ++ [u32l 1]).mapM (evalExpr (m1.toStore loc2)) = .ok (argsV t.c o ++ [.u32 1]) := by
    unfold FieldCtx.args argsV
    cases t.c.glob with
    | none => exact mapM_evalExpr_cons (ev_var h2par) (mapM_evalExpr_cons rfl rfl)
    | some _ => exact mapM_evalExpr_cons rfl rfl
  obtain ⟨S1, _, hsN1v, hcnt1, hcase1, -⟩ := id hr1
  have hS130 : S1 ≤ 2 ^ 30 ∧ S1 % 2 = 0 := by
    rcases hcase1 with ⟨rfl, -⟩ | ⟨⟨j, hj2, hj30, rfl⟩, -⟩
    · exact ⟨by omega, rfl⟩
    · refine ⟨Nat.pow_le_pow_right (by decide) hj30, ?_⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.pow_succ]; omega
  have hS1N : (UInt32.ofNat S1).toNat = S1 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h2len : (UInt32.ofNat rs.length + UInt32.ofNat rs.length).toNat = 2 * rs.length := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show rs.length < 2 ^ 32 by omega)]; omega
  have hcondR : evalExpr (m1.toStore loc2) (le (t.c.rpf "slots_n") (add (t.c.rpf "n") (t.c.rpf "n"))) =
      .ok (.bool (decide (UInt32.ofNat S1 ≤ UInt32.ofNat rs.length + UInt32.ofNat rs.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq h2par hsN1v)
      (ev_bin_ok (by decide) (by decide) (ev_pq h2par hcnt1) (ev_pq h2par hcnt1) rfl) rfl
  rcases hres m1 hr1 hfresh1 hsN1 with
    ⟨kt, nb', hc, hgr, hfew⟩ | ⟨m2, hcR, hr2, ⟨S2, hS2, hroom2, hS230⟩, hpw2, hf2, hblk2, hsame⟩
  · -- refused: the trap
    left
    have hleT : decide (UInt32.ofNat S1 ≤ UInt32.ofNat rs.length + UInt32.ofNat rs.length) = true := by
      have hlt := hfew (UInt32.ofNat S1) hsN1v
      simp only [UInt32.toNat_one] at hlt
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨kt', hc'⟩ := callAt_tp hlkI hfr t.insertMaybe_body (by
      simp only [insertSS]
      refine tp_cons hx1 (tp_when hflag ?_)
      simp only [if_true, insSS, List.cons_append]
      exact tp_cons hx2 (tp_cons hx3 (tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hc))))
    refine ⟨kt', nb', hc', ?_, fun S0 h0 => by
      have := hfew S0 (by rw [hsN1]; exact h0); simpa using this⟩
    rw [hagm1.1, hagm1.2] at hgr; exact hgr
  right
  -- what `q` reads, through the hash write and `Reserve`
  have hq1 : ∀ f, f ≠ t.hv → rdP m1 q f = rdP m q f := fun f hf => by rw [← hm1]; exact rdP_wrP_fld _ _ hf _
  have hq1hv : rdP m1 q t.hv = some (.u32 (hashV kvq)) := by rw [← hm1]; exact rdP_wrP_self (by rw [hhv0]; rfl) _
  have hq2 : ∀ f, f ∈ t.rowFields → (rdP m1 q f).isSome → rdP m2 q f = rdP m1 q f :=
    fun f hf hs => t.opW_keep hpw2 hs (fun a ha => ⟨(hSq a ha).symm, fun e => absurd e (hqne a ha)⟩)
      ⟨hSoq, fun _ => hnotpar f hf⟩ (fun b hb => by rw [hsE1] at hb; exact hqbk b hb)
  have hq2key : rdP m2 q t.key = some kvq := by
    rw [hq2 _ (by simp [rowFields]) (by rw [hq1 _ hd.key_hv, hkvq]; rfl), hq1 _ hd.key_hv]; exact hkvq
  have hq2hv : rdP m2 q t.hv = some (.u32 (hashV kvq)) := by
    rw [hq2 _ (by simp [rowFields]) (by rw [hq1hv]; rfl)]; exact hq1hv
  have hq2in : rdP m2 q t.inl = some (.bool false) := by
    rw [hq2 _ (by simp [rowFields]) (by rw [hq1 _ hd.hv_inl.symm, hinl]; rfl), hq1 _ hd.hv_inl.symm]; exact hinl
  -- the rows' keys did not move
  have hkey2 : ∀ x ∈ rs, t.keyN m2 x = t.keyN m x := fun x hx => by
    obtain ⟨kv, hk, -⟩ := t.rep_key hr hx
    have h01 : rdP m1 x t.key = rdP m x t.key := by
      rw [← hm1]; exact Ins.rdP_wrP_other (hSq x hx) (fun e => absurd e.symm (hqne x hx))
    unfold keyN
    rw [t.opW_keep hpw2 (by rw [h01, hk]; rfl)
      (fun a ha => ⟨hSr a x ha hx, fun _ h' => by
        simp [wFields] at h'; rcases h' with h | h
        · exact hd.key_hv h
        · exact hd.key_inl h⟩)
      ⟨hSo x hx, fun _ => hnotpar _ (by simp [rowFields])⟩ (fun b hb => t.rep_rows_blk hr1 hb x hx), h01]
  -- the slots after `Reserve`
  have hcnt2 : rdP m2 o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := t.rep_cnt hr2
  obtain ⟨S, T, hsN', -, hcase, hrows2, hkeys2, -, -⟩ := hr2
  have hSe : S = S2 := by
    rw [hS2] at hsN'
    have := congrArg (fun v => match v with | some (.u32 a) => a.toNat | _ => 0) hsN'
    simp only [UInt32.toNat_ofNat'] at this
    rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, -, hj, rfl⟩, -⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
    · have h2j : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  subst hSe
  rcases hcase with ⟨rfl, -⟩ | ⟨⟨j, hj2, hj30, rfl⟩, b2, hsE2, hTl, hT, hsl, hob2, hrb2, hok⟩
  · simp at hroom2; omega
  have hpj : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj30
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hroomN : rs.length + 1 < 2 ^ j := by simp at hroom2; omega
  have hqb2 : q.root ≠ .blk b2 := t.out_slots (rs := rs) ⟨2 ^ j, T, hsN', hcnt2, Or.inr ⟨⟨j, hj2, hj30, rfl⟩, b2, hsE2, hTl, hT,
      hsl, hob2, hrb2, hok⟩, hrows2, hkeys2, (by
        exact fun x y hx hy => hsq x y (by rcases hx with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h))
          (by rcases hy with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h))),
      (by omega)⟩ hsn hsE2 (by rw [hq2hv]; rfl)
  -- the footprint so far
  have hpw01 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m1 := by
    rw [← hm1]
    exact (PWrites.refl _ m).wrP (Or.inr (Or.inl ⟨q, t.hv, Or.inl rfl, by simp [wFields], rfl⟩)) _
  have hpw02 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m2 := hpw01.trans (hpw2.mono (fun w hw => by
    rcases hw with h | ⟨a, f, ha, hf, e⟩ | ⟨b, hb, e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, f, Or.inr ha, hf, e⟩)
    · exact Or.inr (Or.inr ⟨b, by rw [← hsE1]; exact hb, e⟩)))
  have hblkM : ∀ b', rdP m2 o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b' :=
    fun b' hb' => by
      rcases hblk2 b' hb' with ⟨b'', hb'', e⟩ | h
      · exact Or.inl ⟨b'', by rw [← hsE1]; exact hb'', e⟩
      · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
        exact Or.inr (by omega)
  have hiffc : (∀ a ∈ rs, t.keyN m2 a ≠ some kq) ↔ (∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) := by
    constructor
    · intro h r hr e; rw [hkeyq, ← hkey2 r hr] at e; exact h r hr e
    · intro h r hr e; rw [hkey2 r hr] at e; exact h r hr (e.trans hkeyq.symm)
  obtain ⟨m', v, hc, w, rfl, hP⟩ := callAt_some (P := fun m' v => ∃ w, v = .bool w ∧
      (w = true ↔ ∀ r ∈ rs, t.keyN m r ≠ t.keyN m q) ∧ (w = true → t.Rep m' o (q :: rs)) ∧ (w = false → t.Rep m' o rs) ∧
      PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m' ∧
      (∀ b', rdP m' o t.sE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.sN = rdP m2 o t.sN) hlkI hfr t.insertMaybe_body (by
    simp only [insertSS]
    refine ex_cons hx1 (ex_when hflag ?_)
    simp only [if_true, insSS, List.cons_append]
    refine ex_cons hx2 (ex_cons hx3 (ex_when_res hcondR hargsR hcR (fun hf =>
      hsame (UInt32.ofNat S1) hsN1v (by
        rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hf
        simp only [UInt32.toNat_one]; omega)) ?_))
    -- `_m`, `_s`, `_i`, `_e`, `_bd`
    refine s_var (w := .u32 (UInt32.ofNat (2 ^ j) - 1))
      (by rw [h2 _ (by decide), h1 _ (by decide)]; exact hsome "_m" (by simp))
      (ev_bin_ok (by decide) (by decide) (ev_pq h2par hsN') rfl rfl) ?_
    generalize hl3 : loc2.set "_m" (.u32 (UInt32.ofNat (2 ^ j) - 1)) = loc3
    have h3 : ∀ y, y ≠ "_m" → loc3.get? y = loc2.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have h3m : loc3.get? "_m" = some (.u32 (UInt32.ofNat (2 ^ j) - 1)) := by
      rw [← hl3, Env.get?_set_self, h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_m" (by simp)); rw [hw]; rfl
    refine s_var (w := .ptr ⟨.blk b2, []⟩)
      (by rw [h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_s" (by simp))
      (ev_pq (by rw [h3 _ (by decide)]; exact h2par) hsE2) ?_
    generalize hl4 : loc3.set "_s" (.ptr ⟨.blk b2, []⟩) = loc4
    have h4 : ∀ y, y ≠ "_s" → loc4.get? y = loc3.get? y := fun y hy => by rw [← hl4, Env.get?_set_ne _ hy]
    have h4s : loc4.get? "_s" = some (.ptr ⟨.blk b2, []⟩) := by
      rw [← hl4, Env.get?_set_self, h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_s" (by simp)); rw [hw]; rfl
    let i0 : UInt32 := hashV kvq &&& (UInt32.ofNat (2 ^ j) - 1)
    have hi0N : i0.toNat = (hashV kvq).toNat % 2 ^ j := band_mask _ hj30
    refine s_var (w := .u32 i0)
      (by rw [h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]; exact hsome "_i" (by simp))
      (ev_bin_ok (by decide) (by decide) (ev_var (by rw [h4 _ (by decide), h3 _ (by decide)]; exact h2h))
        (ev_var (by rw [h4 _ (by decide)]; exact h3m)) rfl) ?_
    generalize hl5 : loc4.set "_i" (.u32 i0) = loc5
    have h5 : ∀ y, y ≠ "_i" → loc5.get? y = loc4.get? y := fun y hy => by rw [← hl5, Env.get?_set_ne _ hy]
    have h5i : loc5.get? "_i" = some (.u32 i0) := by
      rw [← hl5, Env.get?_set_self, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_i" (by simp)); rw [hw]; rfl
    have hi0l : i0.toNat < T.length := by rw [hTl, hi0N]; exact Nat.mod_lt _ hpos
    obtain ⟨-, hrow0, -⟩ := hT _ hi0l
    refine s_var (w := encPtr (slot T i0.toNat))
      (by rw [h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide)]
          exact hsome "_e" (by simp))
      (ev_slot Ohash.rowF (by rw [h5 _ (by decide)]; exact h4s) h5i hrow0) ?_
    generalize hl6 : loc5.set "_e" (encPtr (slot T i0.toNat)) = loc6
    have h6 : ∀ y, y ≠ "_e" → loc6.get? y = loc5.get? y := fun y hy => by rw [← hl6, Env.get?_set_ne _ hy]
    have h6e : loc6.get? "_e" = some (encPtr (slot T i0.toNat)) := by
      rw [← hl6, Env.get?_set_self, h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide),
        h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_e" (by simp)); rw [hw]; rfl
    refine s_var (w := .u32 (UInt32.ofNat rs.length + 1))
      (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h3 _ (by decide), h2 _ (by decide),
            h1 _ (by decide)]; exact hsome "_bd" (by simp))
      (ev_bin_ok (by decide) (by decide)
        (ev_pq (by rw [h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h3 _ (by decide)]; exact h2par)
          hcnt2) rfl rfl) ?_
    generalize hl7 : loc6.set "_bd" (.u32 (UInt32.ofNat rs.length + 1)) = loc7
    have h7 : ∀ y, y ≠ "_bd" → loc7.get? y = loc6.get? y := fun y hy => by rw [← hl7, Env.get?_set_ne _ hy]
    have h7bd : loc7.get? "_bd" = some (.u32 (UInt32.ofNat rs.length + 1)) := by
      rw [← hl7, Env.get?_set_self, h6 _ (by decide), h5 _ (by decide), h4 _ (by decide), h3 _ (by decide),
        h2 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_bd" (by simp)); rw [hw]; rfl
    have h7get : ∀ y, y ≠ "_bd" → y ≠ "_e" → y ≠ "_i" → y ≠ "_s" → y ≠ "_m" → loc7.get? y = loc2.get? y :=
      fun y a b' c' e f => by rw [h7 y a, h6 y b', h5 y c', h4 y e, h3 y f]
    -- the probe
    refine t.probe_loop hT hTl (by omega) hj30 hok hrows2 hkq
      (by rw [h7 _ (by decide), h6 _ (by decide), h5 _ (by decide)]; exact h4s)
      (by rw [h7 _ (by decide), h6 _ (by decide), h5 _ (by decide), h4 _ (by decide)]; exact h3m)
      (by rw [h7get _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2h)
      (by rw [h7 _ (by decide), h6 _ (by decide)]; exact h5i) hi0N
      (by rw [h7 _ (by decide)]; exact h6e) h7bd
      (fun loc hk' => ev_pq (by
        rw [hk' _ (by decide) (by decide) (by decide), h7get _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h2row) hq2key)
      (fun loc u r hkp hiL hul heL hsm hnn => ?_)
    have hL : ∀ y, y ≠ "_i" → y ≠ "_e" → y ≠ "_it" → y ≠ "_bd" → y ≠ "_s" → y ≠ "_m" → loc.get? y = loc2.get? y :=
      fun y a b' c' e f g => by rw [hkp y a b' c', h7get y e b' a f g]
    have hLret : loc.get? "_ret" = some (.bool true) := by
      rw [hL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2 _ (by decide)]; exact h1ret
    have hLrow : loc.get? "row" = some (.ptr q) := by
      rw [hL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2row
    have hLpar : loc.get? "parent" = some (.ptr o) := by
      rw [hL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2par
    have hLs : loc.get? "_s" = some (.ptr ⟨.blk b2, []⟩) := by
      rw [hkp _ (by decide) (by decide) (by decide), h7 _ (by decide), h6 _ (by decide), h5 _ (by decide)]; exact h4s
    have hLh : loc.get? "_h" = some (.u32 (hashV kvq)) := by
      rw [hL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2h
    refine ex_when (RbtreeC.ev_ne_null_ptr heL _) ?_
    cases r with
    | some a =>
      -- a row of the key: `false`
      obtain ⟨ha, hka, -⟩ := hsm a rfl
      simp only [Option.isSome_some, if_true, List.cons_append, List.nil_append]
      refine s_var (by rw [hLret]; rfl) (rfl : evalExpr _ (bl false) = .ok (.bool false)) ?_
      have hRf : (loc.set "_ret" (.bool false)).get? "_ret" = some (.bool false) := by
        rw [Env.get?_set_self, hLret]; rfl
      refine ex_when (ev_var hRf) ?_
      simp only [Bool.false_eq_true, if_false, List.nil_append]
      refine ex_ret (x_ret_some (ev_var hRf))
        ⟨_, rfl, false, rfl, ?_, (fun h => nomatch h), fun _ => ?_, hpw02, hblkM, rfl⟩
      · constructor
        · intro h; cases h
        · intro h; exact absurd hka ((hiffc.mpr h) a ha)
      · exact ⟨2 ^ j, T, hsN', hcnt2, Or.inr ⟨⟨j, hj2, hj30, rfl⟩, b2, hsE2, hTl, hT, hsl, hob2, hrb2, hok⟩,
          hrows2, hkeys2, fun x y hx hy => hsq x y
            (by rcases hx with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h))
            (by rcases hy with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)), by omega⟩
    | none =>
      -- an empty slot: the row goes in
      obtain ⟨hno, hus, hpre⟩ := hnn rfl
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.nil_append]
      refine ex_when (ev_var hLret) ?_
      simp only [if_true, List.cons_append, List.nil_append]
      obtain ⟨-, hrowu, hcu, hcuv, -⟩ := hT u.toNat (by rw [hTl]; exact hul)
      refine ex_cons (x_set_slot Ohash.rowF hLs hiL (by rw [hrowu]; rfl) (ev_var hLrow)) ?_
      refine ex_cons (x_set_slot Ohash.hcF hLs hiL (by rw [rdP_wrP_fld _ _ (by decide), hcuv]; rfl) (ev_var hLh)) ?_
      generalize hm3 : wrP (wrP m2 (Tary.elemP b2 u.toNat) Ohash.rowF (.ptr q)) (Tary.elemP b2 u.toNat) Ohash.hcF
        (.u32 (hashV kvq)) = m3
      have hm3q : ∀ f, rdP m3 q f = rdP m2 q f := fun f => by
        rw [← hm3]
        exact (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hqb2))).trans
          (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hqb2)))
      have hm3o : ∀ f, rdP m3 o f = rdP m2 o f := fun f => by
        rw [← hm3]
        exact (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hob2))).trans
          (readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hob2)))
      refine ex_cons (x_set_pq hLrow (by rw [hm3q]; exact hq2in) rfl) ?_
      have hcnt4 : rdP (wrP m3 q t.inl (.bool true)) o t.cnt = some (.u32 (UInt32.ofNat rs.length)) := by
        rw [Ins.rdP_wrP_other hSoq.symm (fun _ e => hd.row_par t.inl (by simp [rowFields]) t.cnt (by simp [parFields]) e),
          hm3o]; exact hcnt2
      refine ex_cons (x_set_pq hLpar hcnt4 (ev_bin_ok (by decide) (by decide) (ev_pq hLpar hcnt4) rfl rfl)) ?_
      refine ex_ret (x_ret_some (ev_var hLret)) ⟨_, rfl, true, rfl, ⟨fun _ => hiffc.mp hno, fun _ => rfl⟩,
        fun _ => ?_, (fun h => nomatch h), ?_, ?_, ?_⟩
      · simp only [Store.toMem, Mem.toStore]
        rw [← hm3]
        exact t.ins_final hd hj2 hj30 hsN' hcnt2 hsE2 hTl hT hsl hob2 hrb2 hok hrows2 hkeys2 hsq hq hqb2 hq2key hkq
          hq2hv hq2in hno hul hus hpre hroomN hcap
      · simp only [Store.toMem, Mem.toStore]
        have hpw3 : PWrites (t.opW m o (fun x => x = q ∨ x ∈ rs)) m m3 := by
          rw [← hm3]
          rcases hblk2 b2 hsE2 with hb | hb
          · obtain ⟨b', hb', e⟩ := hb
            cases e
            have hW : t.opW m o (fun x => x = q ∨ x ∈ rs) ⟨.blk b2, []⟩ := Or.inr (Or.inr ⟨b2, by rw [← hsE1]; exact hb', rfl⟩)
            refine ⟨by rw [wrP_next, wrP_next]; exact hpw02.1, fun r hr hs => ?_⟩
            have hrb : r.root ≠ .blk b2 := fun e => by
              have := hr _ hW; simp [Path.overlaps, e] at this
            rw [readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hrb)),
              readMem_wrP_of (overlaps_root_ne (by simp [fldPath, Tary.elemP]; exact Ne.symm hrb))]
            exact hpw02.2 r hr hs
          · have : m1.next = m.next := by rw [← hm1]; exact wrP_next _ _ _ _
            exact Ins.PWrites.wrP_fresh (Ins.PWrites.wrP_fresh hpw02 hfresh rfl (by omega) _ _) hfresh rfl (by omega) _ _
        exact (hpw3.wrP (Or.inr (Or.inl ⟨q, t.inl, Or.inl rfl, by simp [wFields], rfl⟩)) _).wrP
          (Or.inl ⟨t.cnt, by simp [parFields], rfl⟩) _
      · intro b' hb'
        refine hblkM b' ?_
        simp only [Store.toMem, Mem.toStore] at hb'
        rw [rdP_wrP_fld _ _ hd.sE_cnt,
          Ins.rdP_wrP_other hSoq.symm (fun _ e => hd.row_par t.inl (by simp [rowFields]) t.sE (by simp [parFields]) e),
          hm3o] at hb'
        exact hb'
      · simp only [Store.toMem, Mem.toStore]
        rw [rdP_wrP_fld _ _ hd.sN_cnt,
          Ins.rdP_wrP_other hSoq.symm (fun _ e => hd.row_par t.inl (by simp [rowFields]) t.sN (by simp [parFields]) e),
          hm3o])
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := hP
  refine ⟨m', w, hc, hP1, hP2, hP3, hP4, hP5, fun S0 h0 hle => ?_⟩
  rw [hP6, hsame S0 (by rw [hsN1]; exact h0) (by simpa using hle), hsN1]

end Oh

end Amcc.Gen.OhashC
