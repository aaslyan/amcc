import Amcc.Gen.PtraryHRem

/-!
# A heap-like `Ptrary`: `Insert`, `InsertMaybe` (card `ptrary-rest`)

`Insert(o, q)`, `q`'s flag clear: `unique:Y`'s append (`Reserve(1)`, which
may trap, then `q` at the end), the flag set and `idx := |A|`.

* `insert_spec`: a trap (only when `max` was below `|A| + 1`), or the rows
  `A ++ [q]`; written: the owner's fields, `q`'s flag and `idx`, the old
  block; the block is the old one or fresh.
* `insert_in`: the flag set: nothing happens.
* `insertMaybe_spec`, `insertMaybe_in`: `Insert`, returning whether the flag
  was clear.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj readMem_blk_wrP readMem_wrA_self rdP_wrP_other rdP_wrA_ne)
open Amcc.Gen.BheapC (args_lit pw_trans_fresh)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

namespace Ph

variable (t : Ph)

/-- `Insert`'s statements. -/
def insSS : List Stmt :=
  [when (lnot (rf "row" (Ptrary.inF t.c)))
    (Ptrary.appendSS t.c ++ [set (fx "row" (Ptrary.inF t.c)) (bl true), set (fx "row" t.ix) (rv "_n")])]

theorem ins_body : (PtraryHeap.insertDef t.c).body = Stmt.block t.insSS := rfl

theorem ins_parent : stmtMentions "parent" (blk t.insSS) = true := by
  unfold insSS Ptrary.appendSS FieldCtx.args; cases t.c.glob <;> rfl

theorem ins_frame {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) :
    buildFrame m (PtraryHeap.insertDef t.c) (argsV t.c o ++ [.ptr q]) =
      .ok (frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"]) :=
  frame_fnPV (c := t.c) (m := m) hown (t.pa.rep_glob hr.1 hown) (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_n", Ptrary.arrL t.c "_a"]) (body := t.insSS) t.ins_parent (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl

/-- **`Insert(o, q)`, `q`'s flag clear**: it traps (a refused growth, only
when `max` was below `|A| + 1`), or the memory holds `A ++ [q]`, `q`'s
`idx` its position; written: the owner's fields, `q`'s flag and `idx`, the
old block; the block is the old one or fresh. -/
theorem insert_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (PtraryHeap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : rdP m q t.pa.inl = some (.bool false)) (hqx : (rdP m q t.ix).isSome) (hsepq : SepOn o (q :: A))
    (hcap : A.length + 1 ≤ 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → mx0.toNat < A.length + 1) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (A ++ [q]) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.pa.eE = some (.ptr ⟨.blk b', []⟩) → t.pa.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → A.length + 1 ≤ mx0.toNat → rdP m' o t.pa.mX = rdP m o t.pa.mX := by
  have hpv := Valid.pa t hv
  have hfr := t.ins_frame (q := q) hown hr
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; pa_get hown
  have hn0 : (loc0.get? "_n").isSome := by rw [← hloc]; pa_get hown
  have ha0 : (loc0.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hargsR := args_lit (m := m) (loc := loc0) hown hpar (u32l 1) (v := .u32 (UInt32.ofNat 1)) rfl
  obtain ⟨mx0, hnN0, hmX0, -, -, hmx030, -⟩ := id hr.1
  have hmx0N : (UInt32.ofNat mx0).toNat = mx0 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen0N : (UInt32.ofNat A.length).toNat = A.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcondR : evalExpr (m.toStore loc0) (le (t.c.rpf "max") (t.c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat mx0 ≤ UInt32.ofNat A.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hmX0) (ev_pq hpar hnN0) rfl
  have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Ptrary.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq hrow hq)
  rcases t.pa.reserve_spec hpv hlkR hown hr.1 hf 1 hcap d with
    ⟨k, -, hcR, -, hfew⟩ | ⟨m1, hcR, hr1, ⟨mx1, hmx1, hroom, hmx130⟩, hpw1, hf1, hblk1, hsame⟩
  · left
    have hleT : decide (UInt32.ofNat mx0 ≤ UInt32.ofNat A.length) = true := by
      have hlt := hfew (UInt32.ofNat mx0) hmX0
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr t.ins_body (by
      unfold insSS
      exact tp_when hguard (by
        simp only [if_true]
        exact tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hcR)))
    exact ⟨k', hc', hfew⟩
  right
  have hroom' := hroom (by decide)
  have hso : Sep o q := hsepq o q (Or.inl rfl) (Or.inr (List.mem_cons_self ..))
  obtain ⟨hnd, hfl, -⟩ := (hr.1.choose_spec.2.2.2.2.2) rfl
  obtain ⟨-, hfl1, -⟩ := (hr1.choose_spec.2.2.2.2.2) rfl
  have hqf1 := t.pa.flag_res hpv hr.1 hpw1 hso hq
  have hqA : q ∉ A := fun h => by rw [hfl q h] at hq; cases hq
  have hsA : ∀ x ∈ A, Sep q x := fun x hx => hsepq q x (Or.inr (List.mem_cons_self ..)) (Or.inr (List.mem_cons_of_mem _ hx))
  have hoA : ∀ x ∈ A, Sep o x := fun x hx => hsepq o x (Or.inl rfl) (Or.inr (List.mem_cons_of_mem _ hx))
  have hiL : t.ix ≠ t.pa.inl := Valid.ix_inl t hv
  have hpi : ∀ g ∈ t.pa.parFields, t.pa.inl ≠ g := fun g hg => Pa.Valid.inl_par t.pa hpv hg
  have hpx : ∀ g ∈ t.pa.parFields, t.ix ≠ g := fun g hg => Valid.ix_par t hv hg
  -- the rows' `idx` through `Reserve`
  have hix1 : ∀ i (h : i < A.length), rdP m1 A[i] t.ix = some (.u32 (UInt32.ofNat i)) := fun i hi => by
    obtain ⟨hso', hroot⟩ := t.rep_row hr (List.getElem_mem hi)
    exact t.ix_keep hv hpw1 hso' (fun _ h => h.elim) hroot (hr.2 i hi)
  have hqx1 : (rdP m1 q t.ix).isSome := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hqx
    rw [t.ix_keep hv hpw1 hso (fun _ h => h.elim) (fun b hb => ?_) hw]; rfl
    obtain ⟨mx, -, -, hc, -⟩ := hr.1
    rcases hc with ⟨-, h⟩ | ⟨-, b', hb', ⟨vs, hvs, -, hvp, -⟩, -⟩
    · rw [h] at hb; cases hb
    · rw [hb'] at hb; cases hb; exact t.pa.row_root hvs hvp hq
  -- the final memory
  have hpost : ∀ b vs, rdP m1 o t.pa.eE = some (.ptr ⟨.blk b, []⟩) → readMem m1 ⟨.blk b, []⟩ = some (.arr vs) →
      (∀ v ∈ vs, IsPtrV v) → vs.length = mx1 → o.root ≠ .blk b → (∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])) →
      let mF := wrP (wrP (t.pa.mApp m1 o A q b vs) q t.pa.inl (.bool true)) q t.ix (.u32 (UInt32.ofNat A.length))
      t.Rep mF o (A ++ [q]) ∧ PWrites (t.opW m o (· = q)) m mF ∧ mF.Fresh ∧
      (∀ b', rdP mF o t.pa.eE = some (.ptr ⟨.blk b', []⟩) → t.pa.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP mF o t.pa.mX = rdP m1 o t.pa.mX := by
    intro b vs hE hvs hvp hvl hob hcs mF
    obtain ⟨hn2, hx2, ⟨-, b', hE2, hA2, hob2⟩, hle2⟩ :=
      t.pa.mApp_base (q := q) hpv hr1 hmx1 hroom' hmx130 hE hvs hvp hvl hob hcs
    obtain ⟨-, hb2, hk2⟩ := t.pa.mApp_facts (q := q) hr1 hob hvs
    have hE2' : rdP (t.pa.mApp m1 o A q b vs) o t.pa.eE = some (.ptr ⟨.blk b, []⟩) := by
      rw [hk2 o _ hob (Or.inr (Pa.Valid.par t.pa hpv).1) (Sep.refl _)]; exact hE
    have hb'e : b' = b := by rw [hE2'] at hE2; cases hE2; rfl
    subst hb'e
    have hpw2 : PWrites (t.pa.opW m o (· = q)) m (t.pa.mApp m1 o A q b' vs) := by
      have h12 : PWrites (t.pa.opW m1 o (· = q)) m1 (t.pa.mApp m1 o A q b' vs) := by
        unfold Pa.mApp
        exact (ThashC.PWrites.wrA (PWrites.refl _ m1) (Or.inr (Or.inr ⟨b', hE, rfl⟩)) _ _ _).wrP
          (Or.inl ⟨t.pa.nN, by simp [Pa.parFields], rfl⟩) _
      refine pw_trans_fresh hf (hpw1.mono (fun w hw' => ?_)) h12 (fun w hw' => ?_)
      · rcases hw' with h | ⟨x, hx, -⟩ | h
        · exact Or.inl h
        · exact hx.elim
        · exact Or.inr (Or.inr h)
      · rcases hw' with h | h | ⟨b'', hb', rfl⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases hblk1 b'' hb' with h | h
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr ⟨b'', h, rfl⟩
    have hf2 : (t.pa.mApp m1 o A q b' vs).Fresh := by
      unfold Pa.mApp
      exact ThashC.wrP_fresh (ThashC.wrA_fresh hf1 (by rw [← ThashC.readMem_root, hvs]; rfl) _ _ _) _ _ _
    have hmx2 : rdP (t.pa.mApp m1 o A q b' vs) o t.pa.mX = rdP m1 o t.pa.mX := by rw [hx2, hmx1]
    have hqb : q.root ≠ .blk b' := t.pa.row_root (m := m1) hvs hvp hqf1
    have hqf2 : rdP (t.pa.mApp m1 o A q b' vs) q t.pa.inl = some (.bool false) := by
      rw [hk2 q _ hqb (Or.inr (hpi _ (by simp [Pa.parFields]))) hso]; exact hqf1
    have hqx2 : (rdP (t.pa.mApp m1 o A q b' vs) q t.ix).isSome := by
      rw [hk2 q _ hqb (Or.inr (hpx _ (by simp [Pa.parFields]))) hso]; exact hqx1
    have kq : ∀ x f, (q ≠ x ∨ f ≠ t.pa.inl) → Sep q x →
        rdP (wrP (t.pa.mApp m1 o A q b' vs) q t.pa.inl (.bool true)) x f = rdP (t.pa.mApp m1 o A q b' vs) x f :=
      fun x f h hs => rdP_wrP_other hs h
    let M := wrP (t.pa.mApp m1 o A q b' vs) q t.pa.inl (.bool true)
    have kx : ∀ x f, (q ≠ x ∨ f ≠ t.ix) → Sep q x → rdP mF x f = rdP M x f :=
      fun x f h hs => rdP_wrP_other hs h
    have hsq : Sep q o := hso.symm
    -- `unique:Y`'s representation after the flag
    have hrM : t.pa.Rep M o (A ++ [q]) := by
      refine ⟨mx1, ?_, ?_, Or.inr ⟨by omega, b', ?_, ?_, hob⟩, hle2, hmx130, fun _ => ⟨?_, fun x hx => ?_, ?_⟩⟩
      · rw [kq o _ (Or.inr (hpi _ (by simp [Pa.parFields])).symm) hsq]; exact hn2
      · rw [kq o _ (Or.inr (hpi _ (by simp [Pa.parFields])).symm) hsq]; exact hx2
      · rw [kq o _ (Or.inr (hpi _ (by simp [Pa.parFields])).symm) hsq]; exact hE2'
      · obtain ⟨vs2, hvs2, h1, h2, h3, h4⟩ := hA2
        exact ⟨vs2, by rw [readMem_blk_wrP hqb]; exact hvs2, h1, h2, h3, h4⟩
      · exact List.nodup_append.mpr ⟨hnd, (by simp), fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun e => hqA (e ▸ ha)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · have hxq : q ≠ x := fun e => hqA (e ▸ hx)
          have hxb : x.root ≠ .blk b' := t.pa.row_root hvs hvp (hfl1 x hx)
          rw [kq x _ (Or.inl hxq) (hsA x hx), hk2 x _ hxb (Or.inr (hpi _ (by simp [Pa.parFields]))) (hoA x hx)]
          exact hfl1 x hx
        · rw [List.mem_singleton] at hx; subst hx
          exact rdP_wrP_self (by rw [hqf2]; rfl) _
      · intro a c ha hc
        refine hsepq a c ?_ ?_
        · rcases ha with h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr (List.mem_cons_of_mem _ h)
            · rw [List.mem_singleton] at h; exact Or.inr (h ▸ List.mem_cons_self ..)
        · rcases hc with h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr (List.mem_cons_of_mem _ h)
            · rw [List.mem_singleton] at h; exact Or.inr (h ▸ List.mem_cons_self ..)
    have hEM : rdP M o t.pa.eE = some (.ptr ⟨.blk b', []⟩) := by
      rw [kq o _ (Or.inr (hpi _ (by simp [Pa.parFields])).symm) hsq]; exact hE2'
    refine ⟨⟨t.pa_wrIx hv hrM (fun a c ha hc => ?_) (fun b'' hb'' => ?_) _, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩
    · -- `SepOn o (q :: A ++ [q])`
      refine hsepq a c ?_ ?_
      · rcases ha with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (h ▸ List.mem_cons_self ..)
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr (List.mem_cons_of_mem _ h)
            · rw [List.mem_singleton] at h; exact Or.inr (h ▸ List.mem_cons_self ..)
      · rcases hc with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (h ▸ List.mem_cons_self ..)
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr (List.mem_cons_of_mem _ h)
            · rw [List.mem_singleton] at h; exact Or.inr (h ▸ List.mem_cons_self ..)
    · rw [hEM] at hb''; cases hb''; exact hqb
    · -- the `idx`s
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hiA : i < A.length
      · have hx := List.getElem_mem hiA
        have hxq : q ≠ A[i] := fun e => hqA (e ▸ hx)
        have hxb : A[i].root ≠ .blk b' := t.pa.row_root hvs hvp (hfl1 _ hx)
        rw [List.getElem_append_left hiA, kx _ _ (Or.inl hxq) (hsA _ hx), kq _ _ (Or.inl hxq) (hsA _ hx),
          hk2 _ _ hxb (Or.inr (hpx _ (by simp [Pa.parFields]))) (hoA _ hx)]
        exact hix1 i hiA
      · have : i = A.length := by omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine rdP_wrP_self ?_ _
        rw [kq q _ (Or.inr hiL) (Sep.refl q)]; exact hqx2
    · exact ((hpw2.mono (fun _ h => Or.inl h)).wrP (Or.inl (Or.inr (Or.inl ⟨q, rfl, rfl⟩))) _).wrP
        (Or.inr ⟨q, rfl, rfl⟩) _
    · exact ThashC.wrP_fresh (ThashC.wrP_fresh hf2 _ _ _) _ _ _
    · intro b'' hb''
      rw [kx o _ (Or.inr (hpx _ (by simp [Pa.parFields])).symm) hsq, hEM] at hb''
      cases hb''; exact hblk1 b' hE
    · rw [kx o _ (Or.inr (hpx _ (by simp [Pa.parFields])).symm) hsq,
        kq o _ (Or.inr (hpi _ (by simp [Pa.parFields])).symm) hsq]; exact hmx2
  -- the run
  obtain ⟨m', hcall, hP⟩ := callAt_none (P := fun m' => t.Rep m' o (A ++ [q]) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.pa.eE = some (.ptr ⟨.blk b', []⟩) → t.pa.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.pa.mX = rdP m1 o t.pa.mX) hlk hfr t.ins_body (by
    unfold insSS
    refine ex_when hguard ?_
    simp only [if_true, List.append_nil]
    refine Pa.ex_when_res hcondR hargsR hcR (fun hfl =>
      hsame (UInt32.ofNat mx0) hmX0 (by rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hfl; omega)) ?_
    refine t.pa.ex_tail (ks := [set (fx "row" (Ptrary.inF t.c)) (bl true), set (fx "row" t.ix) (rv "_n")])
      hr1 hmx1 hroom' hmx130 hpar hrow hn0 ha0 (fun b vs hE hvs hvp hvl hob hcs => ?_)
    obtain ⟨-, -, hk2⟩ := t.pa.mApp_facts (q := q) hr1 hob hvs
    have hqb : q.root ≠ .blk b := t.pa.row_root (m := m1) hvs hvp hqf1
    have hqf2 : rdP (t.pa.mApp m1 o A q b vs) q t.pa.inl = some (.bool false) := by
      rw [hk2 q _ hqb (Or.inr (hpi _ (by simp [Pa.parFields]))) hso]; exact hqf1
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp (show (rdP (wrP (t.pa.mApp m1 o A q b vs) q t.pa.inl (.bool true)) q t.ix).isSome by
      rw [rdP_wrP_other (Sep.refl q) (Or.inr hiL), hk2 q _ hqb (Or.inr (hpx _ (by simp [Pa.parFields]))) hso]; exact hqx1)
    have hrow2 : ((loc0.set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" (.ptr ⟨.blk b, []⟩)).get? "row" =
        some (.ptr q) := by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
    have hn2 : ((loc0.set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" (.ptr ⟨.blk b, []⟩)).get? "_n" =
        some (.u32 (UInt32.ofNat A.length)) := by
      rw [Env.get?_set_ne _ (by decide), Env.get?_set_self]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn0; rw [hw]; rfl
    refine ex_cons (x_set_pq hrow2 hqf2 rfl) (ex_cons (x_set_pq hrow2 hw0 (ev_var hn2)) (ex_nil ⟨rfl, ?_⟩))
    simp only [Mem.toStore_toMem]
    exact hpost b vs hE hvs hvp hvl hob hcs)
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hP
  exact ⟨m', hcall, hP1, hP2, hP3, hP4, fun mx0 h0 hle => by rw [hP5, hsame mx0 h0 (by simpa using hle)]⟩

/-- **`Insert(o, q)`, `q`'s flag set**: nothing happens. -/
theorem insert_in {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (PtraryHeap.insertDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.pa.inl = some (.bool true)) (d : Nat) :
    callAt p d m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m, none) := by
  have hrow : (frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"]).get? "row" = some (.ptr q) := by
    pa_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk (t.ins_frame hown hr) t.ins_body (by
    unfold insSS
    refine ex_when (ev_lnot (ev_pq hrow hq)) ?_
    simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- **`InsertMaybe(o, q)`, `q`'s flag clear**: `Insert`'s trap, or `true`
with `Insert`'s effect. -/
theorem insertMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ptrary.insertMaybeDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (PtraryHeap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : rdP m q t.pa.inl = some (.bool false)) (hqx : (rdP m q t.ix).isSome) (hsep : SepOn o (q :: A))
    (hcap : A.length + 1 ≤ 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → mx0.toNat < A.length + 1) ∨
    ∃ m', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o (A ++ [q]) ∧ PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.pa.eE = some (.ptr ⟨.blk b', []⟩) → t.pa.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.pa.mX = some (.u32 mx0) → A.length + 1 ≤ mx0.toNat → rdP m' o t.pa.mX = rdP m o t.pa.mX := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := t.pa.insMaybe_frame (m := m) (o := o) (q := q)
  have hr0' : (loc.get? "_r").isSome := by rw [hr0]; rfl
  have hx1 := ev_lnot (m := m) (ev_pq hrow hq)
  have h1r : (loc.set "_r" (.bool true)).get? "_r" = some (.bool true) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hargs := BheapC.args_lit' (m := m) (loc := loc.set "_r" (.bool true))
    (fun h => by rw [Env.get?_set_ne _ (by decide)]; exact hpar h) (rv "row") (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow))
  rcases t.insert_spec hv hlkI hlkR hown hr hf hq hqx hsep hcap d with ⟨k, hc, hfew⟩ | ⟨m', hc, hP⟩
  · left
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr rfl (by
      show Tp p (cl p (d + 2)) t.pa.insMaybeSS (m.toStore loc)
      exact tp_cons (x_set_var hr0 hx1) (tp_call hargs hc))
    exact ⟨k', hc', hfew⟩
  · right
    obtain ⟨m'', v, hc', rfl, rfl⟩ := callAt_some (P := fun m'' v => v = .bool true ∧ m'' = m') hlk hfr rfl (by
      show Ex p (cl p (d + 2)) t.pa.insMaybeSS (m.toStore loc) _
      refine s_var hr0' hx1 (ex_call hargs hc ?_)
      exact ex_ret (x_ret_some (ev_var h1r)) ⟨_, rfl, rfl, rfl⟩)
    exact ⟨m'', hc', hP⟩

/-- **`InsertMaybe(o, q)`, `q`'s flag set**: `false`, nothing written. -/
theorem insertMaybe_in {p : Program}
    (hlk : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ptrary.insertMaybeDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (PtraryHeap.insertDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.pa.inl = some (.bool true)) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := t.pa.insMaybe_frame (m := m) (o := o) (q := q)
  have hr0' : (loc.get? "_r").isSome := by rw [hr0]; rfl
  have hx1 := ev_lnot (m := m) (ev_pq hrow hq)
  have h1r : (loc.set "_r" (.bool false)).get? "_r" = some (.bool false) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hargs := BheapC.args_lit' (m := m) (loc := loc.set "_r" (.bool false))
    (fun h => by rw [Env.get?_set_ne _ (by decide)]; exact hpar h) (rv "row") (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow))
  obtain ⟨m'', v, hc', rfl, rfl⟩ := callAt_some (P := fun m'' v => v = .bool false ∧ m'' = m) hlk hfr rfl (by
    show Ex p (cl p (d + 1)) t.pa.insMaybeSS (m.toStore loc) _
    refine s_var hr0' hx1 (ex_call hargs (t.insert_in hlkI hown hr hq d) ?_)
    exact ex_ret (x_ret_some (ev_var h1r)) ⟨_, rfl, rfl, rfl⟩)
  exact hc'

end Ph

end Amcc.Gen.PtraryC
