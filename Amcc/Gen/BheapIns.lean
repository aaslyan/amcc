import Amcc.Gen.BheapGrow

/-!
# `Bheap`: `Insert`

`Insert(o, q)`, `q` not in the heap: `Reserve(1)` (which may grow the array,
trapping on a refusal), the count up by one, `Upheap` from the new last
position, then `q`'s `idx` and flag and its slot. `insert_spec`: it traps,
or the memory holds the set with `q` added, writing only the owner's fields,
the rows' `idx` and flag (theirs and `q`'s) and the old block; the block is
the old one or fresh.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.BheapC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.RbtreeC (encPtr decKey key_lt)
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapModel (up)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

/-- A footprint through a memory that only adds blocks at the counter. -/
theorem pw_trans_fresh {W W' : Path → Prop} {m m₁ m₂ : Mem} (hf : m.Fresh) (h₁ : PWrites W m m₁)
    (h₂ : PWrites W' m₁ m₂) (hW : ∀ w, W' w → W w ∨ ∃ b, m.next ≤ b ∧ w = ⟨.blk b, []⟩) : PWrites W m m₂ := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun r hr hs => ?_⟩
  have e1 := h₁.2 r hr hs
  rw [h₂.2 r (fun w hw => ?_) (by rw [e1]; exact hs), e1]
  rcases hW w hw with h | ⟨b, hb, rfl⟩
  · exact hr w h
  · apply overlaps_of_root_ne
    intro e
    rcases r with ⟨rt, st⟩
    simp only at e
    subst e
    have hb' : (m.hp.get? b).isSome := by
      simp only [readMem, Store.readPath, Mem.toStore, Store.rootVal] at hs
      cases h : m.hp.get? b with
      | none => simp [h] at hs
      | some _ => rfl
    have := hf.lt hb'; omega

theorem args_lit {c : FieldCtx} {o : Path} {m : Mem} {loc : Env} (hown : OwnerAt c o)
    (hpar : loc.get? "parent" = some (.ptr o)) (e : Expr) {v : Value} (he : evalExpr (m.toStore loc) e = .ok v) :
    (c.args ++ [e]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v]) := by
  unfold FieldCtx.args argsV
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons he rfl)
  | some _ => exact mapM_evalExpr_cons he rfl

theorem args_two {c : FieldCtx} {o : Path} {m : Mem} {loc : Env} (hpar : loc.get? "parent" = some (.ptr o))
    {x y : Ident} {v w : Value} (hx : loc.get? x = some v) (hy : loc.get? y = some w) :
    (c.args ++ [rv x, rv y]).mapM (evalExpr (m.toStore loc)) = .ok (argsV c o ++ [v, w]) := by
  unfold FieldCtx.args argsV
  cases c.glob with
  | none => exact mapM_evalExpr_cons (ev_var hpar) (mapM_evalExpr_cons (ev_var hx) (mapM_evalExpr_cons (ev_var hy) rfl))
  | some _ => exact mapM_evalExpr_cons (ev_var hx) (mapM_evalExpr_cons (ev_var hy) rfl)

namespace Bh

variable (t : Bh)

/-- A walk keeps every field but the moved rows' `idx`. -/
theorem keep_walk {m m' : Mem} {R : List Path} {b : Nat} (hw : PWrites (t.walkW R b) m m') {x : Path} {f : Ident}
    (hs : ∀ r ∈ R, Sep r x) (hf : x ∈ R → f ≠ t.ix) (hb : x.root ≠ .blk b) (h : (rdP m x f).isSome) :
    rdP m' x f = rdP m x f :=
  keep_fld hw h (fun w hw' => by
    rcases hw' with ⟨r, hr, rfl⟩ | rfl
    · exact fld_nov (hs r hr) (fun e => by subst e; exact fun h' => hf hr h'.symm)
    · exact root_nov hb)

/-- **Row `q`, ready to go in**: its flag clear, its `idx` there, its key
decodable. -/
def Ready (m : Mem) (q : Path) : Prop :=
  rdP m q t.inl = some (.bool false) ∧ (rdP m q t.ix).isSome ∧ (t.keyN m q).isSome

/-- A row's field the operation does not write keeps its value. -/
theorem opW_keep {m m' : Mem} {o : Path} {R : Path → Prop} (hv : t.Valid) (hw : PWrites (t.opW m o R) m m')
    {x : Path} {f : Ident} (hf : f ∈ t.rowFields) (hso : Sep o x) (hsR : ∀ y, R y → Sep y x)
    (hR : R x → f ∉ t.wFields) (hb : ∀ b, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → x.root ≠ .blk b)
    (hs : (rdP m x f).isSome) : rdP m' x f = rdP m x f := by
  refine keep_fld hw hs (fun w h => ?_)
  rcases h with ⟨g, hg, rfl⟩ | ⟨y, g, hy, hg, rfl⟩ | ⟨b, hbE, rfl⟩
  · exact fld_nov hso (fun e => (Valid.row_par t hv hf hg).symm)
  · exact fld_nov (hsR y hy) (fun e => by subst e; exact fun h => hR hy (h ▸ hg))
  · exact root_nov (hb b hbE)

/-- `Insert`'s statements after the flag test. -/
def insSS : List Stmt :=
  [ when (le (t.c.rpf "max") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])]
  , set (lv "_n") (t.c.rpf "n")
  , set (t.c.pf "n") (add (rv "_n") (u32l 1))
  , callTo "_ni" (t.c.fn "Upheap") (t.c.args ++ [rv "row", rv "_n"])
  , set (fx "row" (Bheap.idxF t.c)) (rv "_ni"), set (fx "row" (Bheap.inF t.c)) (bl true)
  , set (lv "_a") (t.c.rpf "elems")
  , set (Bheap.at_ "_a" "_ni") (rv "row") ]

theorem ins_body : (Bheap.insertDef t.c).body = Stmt.block [when (lnot (rf "row" (Bheap.inF t.c))) t.insSS] := rfl

theorem ex_when_res {p : Program} {d : Nat} {m m' : Mem} {loc : Env} {cond : Expr} {b : Bool}
    {f : Ident} {args : List Expr} {vs : List Value} {ks : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (hc : evalExpr (m.toStore loc) cond = .ok (.bool b))
    (ha : args.mapM (evalExpr (m.toStore loc)) = .ok vs)
    (hf : callAt p d m f vs = .ok (m', none))
    (hskip : b = false → m' = m)
    (k : Ex p (cl p (d + 1)) ks (m'.toStore loc) Q) :
    Ex p (cl p (d + 1)) (when cond [call f args] :: ks) (m.toStore loc) Q := by
  refine ex_when hc ?_
  cases b
  · simp only [Bool.false_eq_true, if_false, List.nil_append]; rw [← hskip rfl]; exact k
  · simp only [if_true, List.cons_append]; exact ex_call (d := d) ha hf k

/-- **`Insert(o, q)`**, `q` ready and not in the set: it traps (a refused
growth, only when `max` was below `|rs| + 1`), or the memory holds the set with `q`, writing only the owner's
fields, `q`'s and the rows' `idx` and flag, and the old block; the block is
the old one or fresh. -/
theorem insert_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hf : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < rs.length + 1) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (q :: rs) ∧
      PWrites (t.opW m o (· ∈ q :: rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → rs.length + 1 ≤ mx0.toNat → rdP m' o t.mX = rdP m o t.mX := by
  obtain ⟨hin, hix, hkq⟩ := hrdy
  have hg : ∀ g, t.c.glob = some g → ∃ v, Env.get? m.glb g = some v := by
    obtain ⟨_, _, hnN, -⟩ := hr
    intro g hg'; have h := hown; unfold OwnerAt at h; rw [hg'] at h; subst h; exact glob_of_rdP hnN
  have hfr := frame_fnPV (c := t.c) (m := m) hown hg (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_n", u32L "_ni", Bheap.arrL t.c "_a"])
    (body := [when (lnot (rf "row" (Bheap.inF t.c))) t.insSS]) (by unfold insSS FieldCtx.args; cases t.c.glob <;> rfl) (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", u32L "_ni", Bheap.arrL t.c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; bh_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; bh_get hown
  have hsome : ∀ y ∈ ["_n", "_ni", "_a"], (loc0.get? y).isSome := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hloc]
    rcases hy with rfl | rfl | rfl <;> bh_get hown
  have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Bheap.inF t.c))) = .ok (.bool true) :=
    ev_lnot (ev_pq hrow hin)
  -- `Reserve(1)`
  have hlr : rs.length + 1 ≤ 2 ^ 29 := by omega
  obtain ⟨hs0, mx0, hnN0, hmX0, -, -, hmx030, hperm0, -⟩ := id hr
  have hlrs0 : hs0.length = rs.length := hperm0.length_eq
  have hmx0N : (UInt32.ofNat mx0).toNat = mx0 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen0N : (UInt32.ofNat hs0.length).toNat = hs0.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcondR : evalExpr (m.toStore loc0) (le (t.c.rpf "max") (t.c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat mx0 ≤ UInt32.ofNat hs0.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hmX0) (ev_pq hpar hnN0) rfl
  have hres := t.reserve_spec hv hlkR hown hr hf 1 hlr d
  have hargsR := args_lit (m := m) (loc := loc0) hown hpar (u32l 1) (v := .u32 (UInt32.ofNat 1)) rfl
  rcases hres with ⟨k, -, hcR, -, hfew⟩ | ⟨m1, hcR, hr1, ⟨mx1, hmx1, hroom, hmx130⟩, hpw1, hf1, hblk1, hsame⟩
  · left
    have hleT : decide (UInt32.ofNat mx0 ≤ UInt32.ofNat hs0.length) = true := by
      have hlt := hfew (UInt32.ofNat mx0) hmX0
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr rfl (tp_when hguard (by
      simp only [if_true, List.cons_append, List.nil_append]
      exact tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hcR)))
    exact ⟨k', hc', hfew⟩
  right
  have hroom' := hroom (by decide)
  obtain ⟨hs, mx, hnN, hmX, hcase, hle, hmx30, hperm, hnd, hfl, hkey, hheap, hsep1, hlen⟩ := hr1
  rw [hmx1] at hmX
  have hmxe : mx = mx1 := ofNat_inj (by omega) (by omega) (by injection hmX with h; injection h with h; exact h.symm)
  subst hmxe
  have hlrs : hs.length = rs.length := hperm.length_eq
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, hc, hob⟩
  · omega
  -- keys and fields of `q` and the rows, as in `m`
  have hqs : ∀ x ∈ hs, x ≠ q := fun x hx e => hq (e ▸ hperm.mem_iff.mp hx)
  have hrsep : ∀ a, (a = o ∨ a ∈ q :: hs) → ∀ c, (c = o ∨ c ∈ q :: hs) → Sep a c := fun a ha c hc =>
    hsep a c (by rcases ha with h | h
                 · exact Or.inl h
                 · rcases List.mem_cons.mp h with h | h
                   · exact Or.inr (List.mem_cons.mpr (Or.inl h))
                   · exact Or.inr (List.mem_cons_of_mem _ (hperm.mem_iff.mp h)))
      (by rcases hc with h | h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (List.mem_cons.mpr (Or.inl h))
            · exact Or.inr (List.mem_cons_of_mem _ (hperm.mem_iff.mp h)))
  have hq1 : ∀ f ∈ t.rowFields, (rdP m q f).isSome → rdP m1 q f = rdP m q f := fun f hf' hs' =>
    t.opW_keep hv hpw1 hf' (hsep o q (Or.inl rfl) (Or.inr (List.mem_cons_self ..)))
      (fun y hy => hsep y q (Or.inr (List.mem_cons_of_mem _ hy)) (Or.inr (List.mem_cons_self ..)))
      (fun h => absurd h hq) (fun b' hb' => by
        obtain ⟨hs0, mx0, -, -, hc0, -⟩ := hr
        rcases hc0 with ⟨-, h⟩ | ⟨-, b0, hb0, hcons0, -⟩
        · rw [h] at hb'; cases hb'
        · rw [hb0] at hb'; cases hb'
          obtain ⟨vs0, hvs0, -, hvp0, -⟩ := hcons0
          exact fld_not_ptrarr hvs0 hvp0 (f := t.inl) (by show (rdP m q t.inl).isSome; rw [hin]; rfl)) hs'
  have hin1 : rdP m1 q t.inl = some (.bool false) := by rw [hq1 _ (by simp [rowFields]) (by rw [hin]; rfl)]; exact hin
  have hix1 : (rdP m1 q t.ix).isSome := by rw [hq1 _ (by simp [rowFields]) hix]; exact hix
  have hkq1 : t.keyN m1 q = t.keyN m q := by
    unfold keyN; rw [hq1 _ (by simp [rowFields]) (by unfold keyN at hkq; cases h : rdP m q t.key <;> simp_all [decKey])]
  have hqroot : q.root ≠ .blk b := by
    obtain ⟨vs, hvs, -, hvp, -⟩ := hc
    exact fld_not_ptrarr hvs hvp (f := t.inl) (by show (rdP m1 q t.inl).isSome; rw [hin1]; rfl)
  have hroots : ∀ x ∈ hs, x.root ≠ .blk b := fun x hx => t.rep_root hc hx
  -- `_n = n`; `n = _n + 1`
  obtain ⟨m', hcall, hP⟩ := callAt_none (P := fun m' => t.Rep m' o (q :: rs) ∧
      PWrites (t.opW m o (· ∈ q :: rs)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.mX = rdP m1 o t.mX) hlk hfr rfl (by
    refine ex_when hguard ?_
    simp only [if_true, List.cons_append, List.nil_append]
    refine ex_when_res hcondR hargsR hcR (fun hfl =>
      hsame (UInt32.ofNat mx0) hmX0 (by rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hfl; omega)) ?_
    refine s_var (hsome "_n" (by simp)) (ev_pq hpar hnN) ?_
    generalize hl1 : loc0.set "_n" (.u32 (UInt32.ofNat hs.length)) = loc1
    have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc0.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
    have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat hs.length)) := by
      rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_n" (by simp)); rw [hw]; rfl
    refine ex_cons (x_set_pq (by rw [h1 _ (by decide)]; exact hpar) hnN (ev_add1 h1n (by omega))) ?_
    generalize hm2 : wrP m1 o t.nN (.u32 (UInt32.ofNat (hs.length + 1))) = m2
    -- what the count write keeps
    have k2 : ∀ x f, (x ≠ o ∨ f ≠ t.nN) → Sep o x → rdP m2 x f = rdP m1 x f := fun x f h hs' => by
      rw [← hm2]; exact rdP_wrP_other hs' (by rcases h with h | h; exact Or.inl (Ne.symm h); exact Or.inr h)
    have hsepO : ∀ x ∈ q :: hs, Sep o x := fun x hx => hrsep o (Or.inl rfl) x (Or.inr hx)
    have krow : ∀ x ∈ q :: hs, ∀ f ∈ t.rowFields, rdP m2 x f = rdP m1 x f := fun x hx f hf' =>
      k2 x f (Or.inr (Valid.row_par t hv hf' (by simp [parFields]))) (hsepO x hx)
    have hE2 : rdP m2 o t.eE = some (.ptr ⟨.blk b, []⟩) := by rw [k2 o _ (Or.inr hv.eE_nN) (Sep.refl _)]; exact hE
    have hb2 : readMem m2 ⟨.blk b, []⟩ = readMem m1 ⟨.blk b, []⟩ := by rw [← hm2]; exact readMem_blk_wrP hob _
    -- the array with the hole one past the end
    have hc2 : t.Cons m2 b mx (hs ++ [q]) hs.length := by
      obtain ⟨vs, hvs, hvl, hvp, hAL, hcs⟩ := hc
      refine ⟨vs, by rw [hb2]; exact hvs, hvl, hvp, by simp; omega, fun i hi hne => ?_⟩
      have hi' : i < hs.length := by simp at hi; omega
      rw [List.getElem_append_left hi']
      refine ⟨(hcs i hi' (by omega)).1, ?_⟩
      rw [krow _ (List.mem_cons_of_mem _ (List.getElem_mem hi')) _ (by simp [rowFields])]
      exact (hcs i hi' (by omega)).2
    have hkey2 : ∀ x ∈ q :: hs, (t.keyN m2 x).isSome := by
      intro x hx'
      unfold keyN; rw [krow x hx' _ (by simp [rowFields])]
      rcases List.mem_cons.mp hx' with rfl | hx''
      · show (t.keyN m1 x).isSome; rw [hkq1]; exact hkq
      · exact hkey x hx''
    have hInR : InR hs (hs ++ [q]) hs.length := by
      intro i hi hne
      have hi' : i < hs.length := by simp at hi; omega
      rw [List.getElem_append_left hi']; exact List.getElem_mem hi'
    have hU := t.upheap_call hv hlkU hown hE2 (R := hs) (x := q) hc2 (by simp) (by omega) hInR
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · exact hqroot
        · exact hroots x h)
      (fun a ha c hc' => hrsep a (Or.inr ha) c (Or.inr hc')) hkey2 d
    obtain ⟨m3, hcU, hc3, hR3, hpw3, hf3⟩ := hU
    generalize hU' : up (t.kf m2) q (hs ++ [q]) hs.length = U at hc3 hR3 hcU
    obtain ⟨A', ni⟩ := U
    simp only at hc3 hR3 hcU
    have hni := BheapModel.insert_heap (t.kf m2) (BheapModel.heap_congr _ hheap (fun x hx => by
      unfold kf keyN; rw [krow x (List.mem_cons_of_mem _ hx) _ (by simp [rowFields])])) q
    rw [hU'] at hni
    obtain ⟨hH, hP', hlA', hniL⟩ := hni
    simp only at hH hP' hlA' hniL
    have hl2n : loc1.get? "_n" = some (.u32 (UInt32.ofNat hs.length)) := h1n
    refine ex_call_to (by rw [h1 _ (by decide)]; exact hsome "_ni" (by simp))
      (args_two (by rw [h1 _ (by decide)]; exact hpar) (by rw [h1 _ (by decide)]; exact hrow) h1n) hcU ?_
    generalize hl3 : loc1.set "_ni" (.u32 (UInt32.ofNat ni)) = loc3
    have h3 : ∀ y, y ≠ "_ni" → loc3.get? y = loc1.get? y := fun y hy => by rw [← hl3, Env.get?_set_ne _ hy]
    have h3ni : loc3.get? "_ni" = some (.u32 (UInt32.ofNat ni)) := by
      rw [← hl3, Env.get?_set_self, h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_ni" (by simp)); rw [hw]; rfl
    have h3row : loc3.get? "row" = some (.ptr q) := by rw [h3 _ (by decide), h1 _ (by decide)]; exact hrow
    have h3par : loc3.get? "parent" = some (.ptr o) := by rw [h3 _ (by decide), h1 _ (by decide)]; exact hpar
    -- `q`, the rows and the owner in `m3`
    have hqhs : q ∉ hs := fun h => hqs q h rfl
    have hsepR : ∀ x, (x = o ∨ x ∈ q :: hs) → ∀ r ∈ hs, Sep r x := fun x hx r hr =>
      hrsep r (Or.inr (List.mem_cons_of_mem _ hr)) x hx
    have k3q : ∀ f, (rdP m2 q f).isSome → rdP m3 q f = rdP m2 q f := fun f h =>
      t.keep_walk hpw3 (hsepR q (Or.inr (List.mem_cons_self ..))) (fun h' => absurd h' hqhs) hqroot h
    have k3o : ∀ f ∈ t.parFields, (rdP m2 o f).isSome → rdP m3 o f = rdP m2 o f := fun f hf' h =>
      t.keep_walk hpw3 (hsepR o (Or.inl rfl)) (fun _ e => Valid.row_par t hv (by simp [rowFields]) hf' e.symm) hob h
    have k3r : ∀ x ∈ hs, ∀ f, f ≠ t.ix → (rdP m2 x f).isSome → rdP m3 x f = rdP m2 x f := fun x hx f hfi h =>
      t.keep_walk hpw3 (hsepR x (Or.inr (List.mem_cons_of_mem _ hx))) (fun _ => hfi) (hroots x hx) h
    have hix2 : (rdP m2 q t.ix).isSome := by rw [krow q (List.mem_cons_self ..) _ (by simp [rowFields])]; exact hix1
    obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp hix2
    have hix3 : rdP m3 q t.ix = some w0 := by rw [k3q _ (by rw [hw0]; rfl)]; exact hw0
    have hin2 : rdP m2 q t.inl = some (.bool false) := by
      rw [krow q (List.mem_cons_self ..) _ (by simp [rowFields])]; exact hin1
    have hin3 : rdP m3 q t.inl = some (.bool false) := by rw [k3q _ (by rw [hin2]; rfl)]; exact hin2
    refine ex_cons (x_set_pq h3row hix3 (ev_var h3ni)) ?_
    generalize hm4 : wrP m3 q t.ix (.u32 (UInt32.ofNat ni)) = m4
    have hin4 : rdP m4 q t.inl = some (.bool false) := by rw [← hm4, rdP_wrP_fld _ _ hv.ix_inl.symm]; exact hin3
    refine ex_cons (x_set_pq h3row hin4 (rfl : evalExpr _ (bl true) = .ok (.bool true))) ?_
    generalize hm5 : wrP m4 q t.inl (.bool true) = m5
    have k5o : ∀ f ∈ t.parFields, rdP m5 o f = rdP m3 o f := fun f hf' => by
      have hs' : Sep q o := hrsep q (Or.inr (List.mem_cons_self ..)) o (Or.inl rfl)
      rw [← hm5, ← hm4, rdP_wrP_other hs' (Or.inr (Valid.row_par t hv (by simp [rowFields]) hf').symm),
        rdP_wrP_other hs' (Or.inr (Valid.row_par t hv (by simp [rowFields]) hf').symm)]
    have hE5 : rdP m5 o t.eE = some (.ptr ⟨.blk b, []⟩) := by
      rw [k5o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by rw [hE2]; rfl)]; exact hE2
    refine s_var (by rw [h3 _ (by decide), h1 _ (by decide)]; exact hsome "_a" (by simp)) (ev_pq h3par hE5) ?_
    obtain ⟨vs3, hvs3, hvl3, hvp3, hAL3, hcs3⟩ := id hc3
    have hb5 : readMem m5 ⟨.blk b, []⟩ = some (.arr vs3) := by
      rw [← hm5, ← hm4, readMem_blk_wrP hqroot, readMem_blk_wrP hqroot]; exact hvs3
    have hniL' : ni < vs3.length := by rw [hvl3]; omega
    have h5a : (loc3.set "_a" (.ptr ⟨.blk b, []⟩)).get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
      rw [Env.get?_set_self, h3 _ (by decide), h1 _ (by decide)]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome "_a" (by simp)); rw [hw]; rfl
    refine ex_cons (x_set_idx (t := "_a") (i := "_ni") h5a
      (by rw [Env.get?_set_ne _ (by decide)]; exact h3ni) (by rw [← ThashC.readMem_root]; exact hb5)
      (by rw [toNat_ofNat (by omega)]; exact hniL') (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact h3row))) ?_
    rw [toNat_ofNat (by omega)]
    generalize hm6 : wrA m5 b vs3 ni (.ptr q) = m6
    -- reads in `m6`
    have r6q : ∀ f, rdP m6 q f = rdP m5 q f := fun f => by rw [← hm6]; exact rdP_wrA_ne hqroot
    have r6x : ∀ x ∈ hs, ∀ f, rdP m6 x f = rdP m3 x f := fun x hx f => by
      have hs' : Sep q x := hrsep q (Or.inr (List.mem_cons_self ..)) x (Or.inr (List.mem_cons_of_mem _ hx))
      have hne : q ≠ x := fun e => hqhs (e ▸ hx)
      rw [← hm6, rdP_wrA_ne (hroots x hx), ← hm5, rdP_wrP_other hs' (Or.inl hne), ← hm4, rdP_wrP_other hs' (Or.inl hne)]
    have r6o : ∀ f ∈ t.parFields, rdP m6 o f = rdP m3 o f := fun f hf' => by
      rw [← hm6, rdP_wrA_ne hob, k5o f hf']
    -- keys and flags through to `m6`
    have hkx : ∀ x ∈ q :: hs, t.keyN m6 x = t.keyN m2 x := by
      intro x hx
      unfold keyN
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [r6q, ← hm5, rdP_wrP_fld _ _ hv.key_inl, ← hm4, rdP_wrP_fld _ _ hv.key_ix, k3q _ (by
          have := hkey2 x (List.mem_cons_self ..); unfold keyN at this; cases h : rdP m2 x t.key <;> simp_all [decKey])]
      · rw [r6x x hx', k3r x hx' _ hv.key_ix (by
          have := hkey2 x (List.mem_cons_of_mem _ hx'); unfold keyN at this; cases h : rdP m2 x t.key <;> simp_all [decKey])]
    -- the representation
    have hF : (A'.set ni q).Perm (q :: rs) := hP'.trans (List.Perm.cons q hperm)
    refine ex_nil ⟨rfl, ?_⟩
    simp only [Mem.toStore_toMem]
    refine ⟨⟨A'.set ni q, mx, ?_, ?_, Or.inr ⟨by omega, b, ?_, ⟨vs3.set ni (.ptr q), ?_, by simp [hvl3], ?_, by simp; omega,
        fun i hi _ => ?_⟩, hob⟩, by simp; omega, hmx30, hF, ?_, fun x hx => ?_, fun x hx => ?_, ?_, hsep, by simp; omega⟩,
      ?_, ?_, fun b' hb' => ?_, ?_⟩
    · rw [r6o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by rw [← hm2]; exact (by
          rw [rdP_wrP_self (by rw [hnN]; rfl)]; rfl)), ← hm2, rdP_wrP_self (by rw [hnN]; rfl)]
      simp [hlA']
    · rw [r6o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by
          rw [k2 o _ (Or.inr hv.nN_mX.symm) (Sep.refl _), hmx1]; rfl), k2 o _ (Or.inr hv.nN_mX.symm) (Sep.refl _)]
      exact hmx1
    · rw [r6o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by rw [hE2]; rfl)]; exact hE2
    · rw [← hm6]; exact readMem_wrA_self hb5 _ _
    · intro v hv'
      rcases List.mem_or_eq_of_mem_set hv' with h | rfl
      · exact hvp3 v h
      · trivial
    · simp only [List.length_set] at hi
      by_cases hin' : i = ni
      · subst hin'
        refine ⟨by rw [List.getElem?_set_self (by omega)]; simp, ?_⟩
        simp only [List.getElem_set_self]
        rw [r6q, ← hm5, rdP_wrP_fld _ _ hv.ix_inl, ← hm4]
        exact rdP_wrP_self (by rw [hix3]; rfl) _
      · have hc' := hcs3 i hi hin'
        have hAi : A'[i] ∈ hs := hR3 i hi hin'
        refine ⟨by rw [List.getElem?_set_ne (Ne.symm hin')]; simp only [List.getElem_set_ne (Ne.symm hin')]; exact hc'.1, ?_⟩
        simp only [List.getElem_set_ne (Ne.symm hin')]
        rw [r6x _ hAi]; exact hc'.2
    · exact (List.Perm.nodup_iff hP').mpr (List.nodup_cons.mpr ⟨hqhs, hnd⟩)
    · rcases hR3.mem_set hx with rfl | hxs
      · rw [r6q, ← hm5]; exact rdP_wrP_self (by rw [hin4]; rfl) _
      · have hk2 := krow x (List.mem_cons_of_mem _ hxs) t.inl (by simp [rowFields])
        have hr2 : (rdP m2 x t.inl).isSome := by rw [hk2, hfl x hxs]; rfl
        rw [r6x x hxs, k3r x hxs _ hv.ix_inl.symm hr2, hk2]
        exact hfl x hxs
    · have hx' : x ∈ q :: hs := by
        rcases hR3.mem_set hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hx'
      rw [hkx x hx']; exact hkey2 x hx'
    · refine BheapModel.heap_congr _ hH (fun x hx => ?_)
      have hx' : x ∈ q :: hs := by
        rcases hR3.mem_set hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hx'
      unfold kf; rw [hkx x hx']
    · -- the footprint
      have hrest : PWrites (t.opW m1 o (· ∈ q :: rs)) m1 m6 := by
        have h12 : PWrites (t.opW m1 o (· ∈ q :: rs)) m1 m2 := by
          rw [← hm2]; exact (PWrites.refl _ m1).wrP (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _
        have h23 : PWrites (t.opW m1 o (· ∈ q :: rs)) m1 m3 := h12.trans (hpw3.mono (fun w hw' => by
          rcases hw' with ⟨r, hr', rfl⟩ | rfl
          · exact Or.inr (Or.inl ⟨r, t.ix, List.mem_cons_of_mem _ (hperm.mem_iff.mp hr'), by simp [wFields], rfl⟩)
          · exact Or.inr (Or.inr ⟨b, hE, rfl⟩)))
        rw [← hm6, ← hm5, ← hm4]
        exact ThashC.PWrites.wrA ((h23.wrP (Or.inr (Or.inl ⟨q, t.ix, List.mem_cons_self .., by simp [wFields], rfl⟩)) _).wrP
          (Or.inr (Or.inl ⟨q, t.inl, List.mem_cons_self .., by simp [wFields], rfl⟩)) _) (Or.inr (Or.inr ⟨b, hE, rfl⟩)) _ _ _
      refine pw_trans_fresh hf (hpw1.mono (fun w hw' => ?_)) hrest (fun w hw' => ?_)
      · rcases hw' with h | ⟨x, f, hx, hf', e⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨x, f, List.mem_cons_of_mem _ hx, hf', e⟩)
        · exact Or.inr (Or.inr h)
      · rcases hw' with h | h | ⟨b', hb', rfl⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases hblk1 b' hb' with h | h
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr ⟨b', h, rfl⟩
    · rw [← hm6]
      refine ThashC.wrA_fresh ?_ (by rw [← ThashC.readMem_root, hb5]; rfl) _ _ _
      rw [← hm5, ← hm4]
      exact ThashC.wrP_fresh (ThashC.wrP_fresh (hf3 (by rw [← hm2]; exact ThashC.wrP_fresh hf1 _ _ _)) _ _ _) _ _ _
    · have : rdP m6 o t.eE = some (.ptr ⟨.blk b, []⟩) := by
        rw [r6o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by rw [hE2]; rfl)]; exact hE2
      rw [this] at hb'; cases hb'
      exact hblk1 b hE
    · rw [r6o _ (by simp [parFields]), k3o _ (by simp [parFields]) (by
          rw [k2 o _ (Or.inr hv.nN_mX.symm) (Sep.refl _), hmx1]; rfl), k2 o _ (Or.inr hv.nN_mX.symm) (Sep.refl _)])
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hP
  exact ⟨m', hcall, hP1, hP2, hP3, hP4, fun mx0 h0 hle => by rw [hP5, hsame mx0 h0 (by simpa using hle)]⟩

/-- **A reserved `Insert` cannot trap**: under `insert_spec`'s hypotheses,
when `max` is already at least `rs.length + 1` (as after `Reserve(k)`,
`k ≥ 1`, on the same set), the call returns as `insert_spec` says and `max`
is unchanged — no allocation happens. -/
theorem insert_reserved (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (Bheap.insertDef t.c))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Bheap.reserveDef t.c))
    (hlkU : lookupFun p (t.c.fn "Upheap") = .ok (Bheap.upheapDef t.c t.key))
    {m : Mem} {o : Path} {rs : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o rs) (hf : m.Fresh)
    (hq : q ∉ rs) (hrdy : t.Ready m q) (hsep : SepOn o (q :: rs)) (hcap : rs.length + 3 < 2 ^ 29)
    {mx : UInt32} (hmX : rdP m o t.mX = some (.u32 mx)) (hroom : rs.length + 1 ≤ mx.toNat) (d : Nat) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (q :: rs) ∧
      PWrites (t.opW m o (· ∈ q :: rs)) m m' ∧ m'.Fresh ∧ rdP m' o t.mX = rdP m o t.mX := by
  rcases t.insert_spec hv hlk hlkR hlkU hown hr hf hq hrdy hsep hcap d with ⟨-, -, hfew⟩ | ⟨m', hc, h1, h2, h3, -, h5⟩
  · exact absurd (hfew mx hmX) (by omega)
  · exact ⟨m', hc, h1, h2, h3, h5 mx hmX hroom⟩

end Bh

end Amcc.Gen.BheapC
