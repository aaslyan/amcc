import Amcc.Gen.PtraryGrow

/-!
# `Ptrary`: `Insert`, `InsertMaybe` (card `ptrary`)

`Insert(o, q)`: `Reserve(1)` (which may grow the array, trapping on a
refusal), then `q` at the end and the count up by one; `unique:Y`: only
when `q`'s flag is clear, and the flag set.

* `insert_spec`: it traps (only when `max` was below `|A| + 1`), or the
  memory holds `A ++ [q]`, writing only the owner's fields, `q`'s flag and
  the old block; the block is the old one or fresh.
* `insert_reserved`: with room for one more, it does not trap and `max`
  stays.
* `insert_in`: `unique:Y`, `q`'s flag set: nothing happens.
* `insertMaybe_spec`, `insertMaybe_in`: `Insert`, returning whether the flag
  was clear.
-/

set_option linter.unusedSectionVars false

namespace Amcc.Gen.PtraryC

open CSubset Amcc.Logic Amcc.Exec Amcc.Gen
open Amcc.Gen.Rbtree (SepOn)
open Amcc.Gen.BheapC.Bh (toNat_ofNat ofNat_inj readMem_blk_wrP readMem_wrA_self rdP_wrP_other rdP_wrA_ne)
open Amcc.Gen.BheapC (args_lit pw_trans_fresh)
open Amcc.Gen.BheapC.Bh (ev_add1)
open Amcc.Gen.ThashC (fld_nov root_nov keep_fld)

namespace Pa

variable (t : Pa)

/-- The append, after `Reserve`. -/
def tailSS : List Stmt :=
  [ set (lv "_n") (t.c.rpf "n")
  , set (lv "_a") (t.c.rpf "elems")
  , set (Ptrary.at_ "_a" "_n") (rv "row")
  , set (t.c.pf "n") (add (rv "_n") (u32l 1)) ]

theorem append_eq : Ptrary.appendSS t.c =
    when (le (t.c.rpf "max") (t.c.rpf "n")) [call (t.c.fn "Reserve") (t.c.args ++ [u32l 1])] :: t.tailSS := rfl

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

/-- The memory after the append into block `b`. -/
def mApp (m : Mem) (o : Path) (A : List Path) (q : Path) (b : Nat) (vs : List Value) : Mem :=
  wrP (wrA m b vs A.length (.ptr q)) o t.nN (.u32 (UInt32.ofNat (A.length + 1)))

/-- **The append**, with room for one more: `q` at position `|A|` of the
block, the count `|A| + 1`; the rest of the block runs on that memory. -/
theorem ex_tail {p : Program} {cc : Cl} {m : Mem} {o : Path} {A : List Path} {q : Path} (hr : t.Rep m o A)
    {mx : Nat} (hmx : rdP m o t.mX = some (.u32 (UInt32.ofNat mx))) (hroom : A.length + 1 ≤ mx) (hmxb : mx ≤ 2 ^ 30)
    {loc : Env} (hpar : loc.get? "parent" = some (.ptr o)) (hrow : loc.get? "row" = some (.ptr q))
    (hn : (loc.get? "_n").isSome) (ha : (loc.get? "_a").isSome) {ks : List Stmt} {Q : CSubset.Store → Outcome → Prop}
    (k : ∀ b vs, rdP m o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem m ⟨.blk b, []⟩ = some (.arr vs) →
      (∀ v ∈ vs, IsPtrV v) → vs.length = mx → o.root ≠ .blk b → (∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])) →
      Ex p cc ks ((t.mApp m o A q b vs).toStore
        ((loc.set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" (.ptr ⟨.blk b, []⟩))) Q) :
    Ex p cc (t.tailSS ++ ks) (m.toStore loc) Q := by
  obtain ⟨mx', hnN, hmX, hcase, hle, hmx30, -⟩ := hr
  rw [hmx] at hmX
  have hmxe : mx = mx' := ofNat_inj (by omega) (by omega) (by injection hmX with h; injection h with h)
  subst hmxe
  rcases hcase with ⟨h0, -⟩ | ⟨-, b, hE, ⟨vs, hvs, hvl, hvp, -, hcs⟩, hob⟩
  · omega
  simp only [tailSS, List.cons_append, List.nil_append]
  refine s_var hn (ev_pq hpar hnN) ?_
  generalize hl1 : loc.set "_n" (.u32 (UInt32.ofNat A.length)) = loc1
  have h1 : ∀ y, y ≠ "_n" → loc1.get? y = loc.get? y := fun y hy => by rw [← hl1, Env.get?_set_ne _ hy]
  have h1n : loc1.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by
    rw [← hl1, Env.get?_set_self]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hn; rw [hw]; rfl
  refine s_var (by rw [h1 _ (by decide)]; exact ha) (ev_pq (by rw [h1 _ (by decide)]; exact hpar) hE) ?_
  generalize hl2 : loc1.set "_a" (.ptr ⟨.blk b, []⟩) = loc2
  have h2 : ∀ y, y ≠ "_a" → loc2.get? y = loc1.get? y := fun y hy => by rw [← hl2, Env.get?_set_ne _ hy]
  have h2a : loc2.get? "_a" = some (.ptr ⟨.blk b, []⟩) := by
    rw [← hl2, Env.get?_set_self, h1 _ (by decide)]; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ha; rw [hw]; rfl
  have h2n : loc2.get? "_n" = some (.u32 (UInt32.ofNat A.length)) := by rw [h2 _ (by decide)]; exact h1n
  have h2p : loc2.get? "parent" = some (.ptr o) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hpar
  have h2r : loc2.get? "row" = some (.ptr q) := by rw [h2 _ (by decide), h1 _ (by decide)]; exact hrow
  have hx := x_set_idx (p := p) (c := cc) (m := m) (loc := loc2) h2a h2n (by rw [← ThashC.readMem_root]; exact hvs)
    (by rw [toNat_ofNat (by omega)]; omega) (ev_var h2r)
  rw [toNat_ofNat (by omega)] at hx
  refine ex_cons hx ?_
  refine ex_cons (x_set_pq h2p (by rw [rdP_wrA_ne hob]; exact hnN) (ev_add1 h2n (by omega))) ?_
  rw [← hl2, ← hl1]
  exact k b vs hE hvs hvp hvl hob hcs

/-- What the append leaves: the count, `max` and `elems` as they were, the
block with `q` at `|A|`, and every other field of an object separate from
the owner and outside the block. -/
theorem mApp_facts {m : Mem} {o : Path} {A : List Path} {q : Path} {b : Nat} {vs : List Value}
    (hr : t.Rep m o A) (hob : o.root ≠ .blk b) (hvs : readMem m ⟨.blk b, []⟩ = some (.arr vs)) :
    rdP (t.mApp m o A q b vs) o t.nN = some (.u32 (UInt32.ofNat (A ++ [q]).length)) ∧
    readMem (t.mApp m o A q b vs) ⟨.blk b, []⟩ = some (.arr (vs.set A.length (.ptr q))) ∧
    ∀ x f, x.root ≠ .blk b → (x ≠ o ∨ f ≠ t.nN) → Sep o x → rdP (t.mApp m o A q b vs) x f = rdP m x f := by
  refine ⟨?_, ?_, fun x f hxb hne hs => ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact rdP_wrP_self (by rw [rdP_wrA_ne hob, t.rep_n hr]; rfl) _
  · unfold mApp; rw [readMem_blk_wrP hob]; exact readMem_wrA_self hvs _ _
  · unfold mApp
    rw [rdP_wrP_other hs (by rcases hne with h | h; exact Or.inl (Ne.symm h); exact Or.inr h), rdP_wrA_ne hxb]

/-- **The base representation after the append**: the rows `A ++ [q]` but
for `unique:Y`'s conjunct. -/
theorem mApp_base {m : Mem} {o : Path} {A : List Path} {q : Path} {b : Nat} {vs : List Value} (hv : t.Valid)
    (hr : t.Rep m o A) {mx : Nat} (hmx : rdP m o t.mX = some (.u32 (UInt32.ofNat mx))) (hroom : A.length + 1 ≤ mx)
    (hmx30 : mx ≤ 2 ^ 30) (hE : rdP m o t.eE = some (.ptr ⟨.blk b, []⟩)) (hvs : readMem m ⟨.blk b, []⟩ = some (.arr vs))
    (hvp : ∀ v ∈ vs, IsPtrV v) (hvl : vs.length = mx) (hob : o.root ≠ .blk b)
    (hcs : ∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])) :
    rdP (t.mApp m o A q b vs) o t.nN = some (.u32 (UInt32.ofNat (A ++ [q]).length)) ∧
    rdP (t.mApp m o A q b vs) o t.mX = some (.u32 (UInt32.ofNat mx)) ∧
    (0 < mx ∧ ∃ b', rdP (t.mApp m o A q b vs) o t.eE = some (.ptr ⟨.blk b', []⟩) ∧
      Arr (t.mApp m o A q b vs) b' mx (A ++ [q]) ∧ o.root ≠ .blk b') ∧
    (A ++ [q]).length ≤ mx := by
  obtain ⟨hn, hb, hk⟩ := t.mApp_facts (q := q) hr hob hvs
  refine ⟨hn, by rw [hk o _ hob (Or.inr (Valid.par t hv).2.2.symm) (Sep.refl _)]; exact hmx, ⟨by omega, b,
    by rw [hk o _ hob (Or.inr (Valid.par t hv).1) (Sep.refl _)]; exact hE,
    ⟨vs.set A.length (.ptr q), hb, by simp [hvl], fun v hv' => ?_, by simp; omega, fun i hi => ?_⟩, hob⟩,
    by simp; omega⟩
  · rcases List.mem_or_eq_of_mem_set hv' with h | rfl
    · exact hvp v h
    · trivial
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hiA : i < A.length
    · rw [List.getElem?_set_ne (by omega), List.getElem_append_left hiA]; exact hcs i hiA
    · have : i = A.length := by omega
      subst this
      rw [List.getElem?_set_self (by omega), List.getElem_append_right (by omega)]; simp

/-- `q`'s flag through `Reserve`, which writes no flag. -/
theorem flag_res {m m1 : Mem} {o : Path} {A : List Path} {q : Path} (hv : t.Valid) (hr : t.Rep m o A)
    (hw : PWrites (t.opW m o (fun _ => False)) m m1) (hso : Sep o q) {w : Value} (hq : rdP m q t.inl = some w) :
    rdP m1 q t.inl = some w := by
  rw [keep_fld hw (by rw [hq]; rfl) (fun w' h => ?_)]; exact hq
  rcases h with ⟨g, hg, rfl⟩ | ⟨x, hx, -⟩ | ⟨b, hbE, rfl⟩
  · exact fld_nov hso (fun _ => (Valid.inl_par t hv hg).symm)
  · exact hx.elim
  · apply root_nov
    obtain ⟨mx, -, -, hc, -⟩ := hr
    rcases hc with ⟨-, h⟩ | ⟨-, b0, hb0, ⟨vs0, hvs0, -, hvp0, -⟩, -⟩
    · rw [h] at hbE; cases hbE
    · rw [hb0] at hbE; cases hbE; exact t.row_root hvs0 hvp0 hq

/-- `Insert`'s statements, by uniqueness. -/
def insSS : List Stmt :=
  if t.uniq then [when (lnot (rf "row" (Ptrary.inF t.c))) (Ptrary.appendSS t.c ++ [set (fx "row" (Ptrary.inF t.c)) (bl true)])]
  else Ptrary.appendSS t.c

theorem ins_body : (Ptrary.insertDef t.c t.uniq).body = Stmt.block t.insSS := by
  unfold Ptrary.insertDef insSS FieldCtx.fnP; cases t.uniq <;> rfl

theorem ins_parent : stmtMentions "parent" (blk t.insSS) = true := by
  unfold insSS Ptrary.appendSS FieldCtx.args; cases t.uniq <;> cases t.c.glob <;> rfl

/-- **`Insert(o, q)`**, `unique:Y` with `q`'s flag clear: it traps (a refused
growth, only when `max` was below `|A| + 1`), or the memory holds `A ++
[q]`, writing only the owner's fields, `q`'s flag and the old block; the
block is the old one or fresh. -/
theorem insert_spec (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : t.uniq = true → rdP m q t.inl = some (.bool false) ∧ SepOn o (q :: A)) (hcap : A.length + 1 ≤ 2 ^ 29)
    (d : Nat) :
    (∃ k, callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < A.length + 1) ∨
    ∃ m', callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (A ++ [q]) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → A.length + 1 ≤ mx0.toNat → rdP m' o t.mX = rdP m o t.mX := by
  have hfr := frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_n", Ptrary.arrL t.c "_a"]) (body := t.insSS) t.ins_parent (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl
  generalize hloc : frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"] = loc0 at hfr
  have hpar : loc0.get? "parent" = some (.ptr o) := by rw [← hloc]; pa_get hown
  have hrow : loc0.get? "row" = some (.ptr q) := by rw [← hloc]; pa_get hown
  have hn0 : (loc0.get? "_n").isSome := by rw [← hloc]; pa_get hown
  have ha0 : (loc0.get? "_a").isSome := by rw [← hloc]; pa_get hown
  have hargsR := args_lit (m := m) (loc := loc0) hown hpar (u32l 1) (v := .u32 (UInt32.ofNat 1)) rfl
  obtain ⟨mx0, hnN0, hmX0, -, -, hmx030, -⟩ := id hr
  have hmx0N : (UInt32.ofNat mx0).toNat = mx0 := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen0N : (UInt32.ofNat A.length).toNat = A.length := by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcondR : evalExpr (m.toStore loc0) (le (t.c.rpf "max") (t.c.rpf "n")) =
      .ok (.bool (decide (UInt32.ofNat mx0 ≤ UInt32.ofNat A.length))) :=
    ev_bin_ok (by decide) (by decide) (ev_pq hpar hmX0) (ev_pq hpar hnN0) rfl
  have hres := t.reserve_spec hv hlkR hown hr hf 1 hcap d
  rcases hres with ⟨k, -, hcR, -, hfew⟩ | ⟨m1, hcR, hr1, ⟨mx1, hmx1, hroom, hmx130⟩, hpw1, hf1, hblk1, hsame⟩
  · left
    have hleT : decide (UInt32.ofNat mx0 ≤ UInt32.ofNat A.length) = true := by
      have hlt := hfew (UInt32.ofNat mx0) hmX0
      rw [decide_eq_true_eq, UInt32.le_iff_toNat_le]; omega
    rw [hleT] at hcondR
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr t.ins_body (by
      unfold insSS
      cases hu : t.uniq
      · simp only [Bool.false_eq_true, if_false, append_eq]
        exact tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hcR)
      · have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Ptrary.inF t.c))) = .ok (.bool true) :=
          ev_lnot (ev_pq hrow (hq hu).1)
        simp only [if_true]
        exact tp_when hguard (by
          simp only [if_true, append_eq, List.cons_append]
          exact tp_when hcondR (by simp only [if_true, List.cons_append]; exact tp_call hargsR hcR)))
    exact ⟨k', hc', hfew⟩
  right
  have hroom' := hroom (by decide)
  -- the final memory, by uniqueness
  have hpost : ∀ (mF : Mem) b vs, rdP m1 o t.eE = some (.ptr ⟨.blk b, []⟩) → readMem m1 ⟨.blk b, []⟩ = some (.arr vs) →
      (∀ v ∈ vs, IsPtrV v) → vs.length = mx1 → o.root ≠ .blk b → (∀ i (h : i < A.length), vs[i]? = some (.ptr A[i])) →
      mF = (if t.uniq then wrP (t.mApp m1 o A q b vs) q t.inl (.bool true) else t.mApp m1 o A q b vs) →
      t.Rep mF o (A ++ [q]) ∧ PWrites (t.opW m o (· = q)) m mF ∧ mF.Fresh ∧
      (∀ b', rdP mF o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP mF o t.mX = rdP m1 o t.mX := by
    intro mF b vs hE hvs hvp hvl hob hcs hmF
    obtain ⟨hn2, hx2, ⟨-, b', hE2, hA2, hob2⟩, hle2⟩ := t.mApp_base (q := q) hv hr1 hmx1 hroom' hmx130 hE hvs hvp hvl hob hcs
    obtain ⟨-, hb2, hk2⟩ := t.mApp_facts (q := q) hr1 hob hvs
    have hE2' : rdP (t.mApp m1 o A q b vs) o t.eE = some (.ptr ⟨.blk b, []⟩) := by
      rw [hk2 o _ hob (Or.inr (Valid.par t hv).1) (Sep.refl _)]; exact hE
    have hpw2 : PWrites (t.opW m o (· = q)) m (t.mApp m1 o A q b vs) := by
      have h12 : PWrites (t.opW m1 o (· = q)) m1 (t.mApp m1 o A q b vs) := by
        unfold mApp
        exact (ThashC.PWrites.wrA (PWrites.refl _ m1) (Or.inr (Or.inr ⟨b, hE, rfl⟩)) _ _ _).wrP
          (Or.inl ⟨t.nN, by simp [parFields], rfl⟩) _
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
    have hf2 : (t.mApp m1 o A q b vs).Fresh := by
      unfold mApp
      exact ThashC.wrP_fresh (ThashC.wrA_fresh hf1 (by rw [← ThashC.readMem_root, hvs]; rfl) _ _ _) _ _ _
    have hmx2 : rdP (t.mApp m1 o A q b vs) o t.mX = rdP m1 o t.mX := by rw [hx2, hmx1]
    cases hu : t.uniq
    · rw [hu] at hmF; simp only [Bool.false_eq_true, if_false] at hmF; subst hmF
      refine ⟨⟨mx1, hn2, hx2, Or.inr ⟨by omega, b', hE2, hA2, hob2⟩, hle2, hmx130, fun h => by rw [hu] at h; cases h⟩, hpw2, hf2,
        fun b'' hb'' => ?_, hmx2⟩
      rw [hE2'] at hb''; cases hb''; exact hblk1 b hE
    · rw [hu] at hmF; simp only [if_true] at hmF; subst hmF
      obtain ⟨hqf, hsepq⟩ := hq hu
      obtain ⟨hnd, hfl, -⟩ := (hr.choose_spec.2.2.2.2.2) hu
      obtain ⟨-, hfl1, -⟩ := (hr1.choose_spec.2.2.2.2.2) hu
      have hso : Sep o q := hsepq o q (Or.inl rfl) (Or.inr (List.mem_cons_self ..))
      have hqf1 := t.flag_res hv hr hpw1 hso hqf
      have hqb : q.root ≠ .blk b := by
        obtain ⟨vs1, hvs1, -, hvp1, -⟩ := hA2
        have := t.row_root (m := m1) hvs hvp hqf1; exact this
      have hqf2 : rdP (t.mApp m1 o A q b vs) q t.inl = some (.bool false) := by
        rw [hk2 q _ hqb (Or.inr (Valid.inl_par t hv (by simp [parFields]))) hso]; exact hqf1
      have hqA : q ∉ A := fun h => by rw [hfl q h] at hqf; cases hqf
      have kq : ∀ x f, (q ≠ x ∨ f ≠ t.inl) → Sep q x →
          rdP (wrP (t.mApp m1 o A q b vs) q t.inl (.bool true)) x f = rdP (t.mApp m1 o A q b vs) x f :=
        fun x f h hs => rdP_wrP_other hs h
      have hsq : Sep q o := hso.symm
      refine ⟨⟨mx1, ?_, ?_, Or.inr ⟨by omega, b, ?_, ?_, hob⟩, hle2, hmx130, fun _ => ⟨?_, fun x hx => ?_, ?_⟩⟩, ?_, ?_,
        fun b'' hb'' => ?_, ?_⟩
      · rw [kq o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hsq]; exact hn2
      · rw [kq o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hsq]; exact hx2
      · rw [kq o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hsq]; exact hE2'
      · obtain ⟨vs2, hvs2, h1, h2, h3, h4⟩ := hA2
        have hb'e : b' = b := by rw [hE2'] at hE2; cases hE2; rfl
        subst hb'e
        exact ⟨vs2, by rw [readMem_blk_wrP hqb]; exact hvs2, h1, h2, h3, h4⟩
      · exact List.nodup_append.mpr ⟨hnd, (by simp), fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun e => hqA (e ▸ ha)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · have hxq : q ≠ x := fun e => hqA (e ▸ hx)
          have hsx : Sep o x := hsepq o x (Or.inl rfl) (Or.inr (List.mem_cons_of_mem _ hx))
          have hxb : x.root ≠ .blk b := t.row_root hvs hvp (hfl1 x hx)
          rw [kq x _ (Or.inl hxq) (hsepq q x (Or.inr (List.mem_cons_self ..)) (Or.inr (List.mem_cons_of_mem _ hx))),
            hk2 x _ hxb (Or.inr (Valid.inl_par t hv (by simp [parFields]))) hsx]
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
      · exact hpw2.wrP (Or.inr (Or.inl ⟨q, rfl, rfl⟩)) _
      · exact ThashC.wrP_fresh hf2 _ _ _
      · rw [kq o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hsq, hE2'] at hb''
        cases hb''; exact hblk1 b hE
      · rw [kq o _ (Or.inr (Valid.inl_par t hv (by simp [parFields])).symm) hsq]; exact hmx2
  -- the run
  obtain ⟨m', hcall, hP⟩ := callAt_none (P := fun m' => t.Rep m' o (A ++ [q]) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      rdP m' o t.mX = rdP m1 o t.mX) hlk hfr t.ins_body (by
    unfold insSS
    cases hu : t.uniq
    · simp only [Bool.false_eq_true, if_false, append_eq]
      refine ex_when_res hcondR hargsR hcR (fun hfl =>
        hsame (UInt32.ofNat mx0) hmX0 (by rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hfl; omega)) ?_
      rw [← List.append_nil t.tailSS]
      refine t.ex_tail hr1 hmx1 hroom' hmx130 hpar hrow hn0 ha0 (fun b vs hE hvs hvp hvl hob hcs => ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      exact hpost _ b vs hE hvs hvp hvl hob hcs (by rw [hu]; rfl)
    · have hguard : evalExpr (m.toStore loc0) (lnot (rf "row" (Ptrary.inF t.c))) = .ok (.bool true) :=
        ev_lnot (ev_pq hrow (hq hu).1)
      simp only [if_true]
      refine ex_when hguard ?_
      simp only [if_true, append_eq, List.cons_append, List.append_nil]
      refine ex_when_res hcondR hargsR hcR (fun hfl =>
        hsame (UInt32.ofNat mx0) hmX0 (by rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hfl; omega)) ?_
      refine t.ex_tail (ks := [set (fx "row" (Ptrary.inF t.c)) (bl true)]) hr1 hmx1 hroom' hmx130 hpar hrow hn0 ha0
        (fun b vs hE hvs hvp hvl hob hcs => ?_)
      obtain ⟨hqf, hsepq⟩ := hq hu
      have hso : Sep o q := hsepq o q (Or.inl rfl) (Or.inr (List.mem_cons_self ..))
      have hqf1 := t.flag_res hv hr hpw1 hso hqf
      obtain ⟨-, -, hk2⟩ := t.mApp_facts (q := q) hr1 hob hvs
      have hqb : q.root ≠ .blk b := t.row_root (m := m1) hvs hvp hqf1
      have hqf2 : rdP (t.mApp m1 o A q b vs) q t.inl = some (.bool false) := by
        rw [hk2 q _ hqb (Or.inr (Valid.inl_par t hv (by simp [parFields]))) hso]; exact hqf1
      have hrow2 : ((loc0.set "_n" (.u32 (UInt32.ofNat A.length))).set "_a" (.ptr ⟨.blk b, []⟩)).get? "row" =
          some (.ptr q) := by rw [Env.get?_set_ne _ (by decide), Env.get?_set_ne _ (by decide)]; exact hrow
      refine ex_cons (x_set_pq hrow2 hqf2 rfl) (ex_nil ⟨rfl, ?_⟩)
      simp only [Mem.toStore_toMem]
      exact hpost _ b vs hE hvs hvp hvl hob hcs (by rw [hu]; rfl))
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hP
  exact ⟨m', hcall, hP1, hP2, hP3, hP4, fun mx0 h0 hle => by rw [hP5, hsame mx0 h0 (by simpa using hle)]⟩

/-- **A reserved `Insert` cannot trap**: under `insert_spec`'s hypotheses,
with `max` at least `|A| + 1`, the call returns as `insert_spec` says and
`max` is unchanged. -/
theorem insert_reserved (hv : t.Valid) {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c))
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : t.uniq = true → rdP m q t.inl = some (.bool false) ∧ SepOn o (q :: A)) (hcap : A.length + 1 ≤ 2 ^ 29)
    {mx : UInt32} (hmX : rdP m o t.mX = some (.u32 mx)) (hroom : A.length + 1 ≤ mx.toNat) (d : Nat) :
    ∃ m', callAt p (d + 1) m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m', none) ∧ t.Rep m' o (A ++ [q]) ∧
      PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧ rdP m' o t.mX = rdP m o t.mX := by
  rcases t.insert_spec hv hlk hlkR hown hr hf hq hcap d with ⟨-, -, hfew⟩ | ⟨m', hc, h1, h2, h3, -, h5⟩
  · exact absurd (hfew mx hmX) (by omega)
  · exact ⟨m', hc, h1, h2, h3, h5 mx hmX hroom⟩

/-- `Insert`'s frame. -/
theorem ins_frame {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) :
    buildFrame m (Ptrary.insertDef t.c t.uniq) (argsV t.c o ++ [.ptr q]) =
      .ok (frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"]) :=
  frame_fnPV (c := t.c) (m := m) hown (t.rep_glob hr hown) (op := "Insert") (ps := [("row", t.c.eT)])
    (r := none) (ls := [u32L "_n", Ptrary.arrL t.c "_a"]) (body := t.insSS) t.ins_parent (by
      intro ld hld
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hld
      rcases hld with rfl | rfl <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩)
    (vs := [.ptr q]) rfl

/-- **`Insert(o, q)`, `unique:Y`, `q`'s flag set**: nothing happens. -/
theorem insert_in {p : Program} (hlk : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hu : t.uniq = true) {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.inl = some (.bool true)) (d : Nat) :
    callAt p d m (t.c.fn "Insert") (argsV t.c o ++ [.ptr q]) = .ok (m, none) := by
  have hrow : (frameOfV t.c o [("row", t.c.eT)] [.ptr q] [u32L "_n", Ptrary.arrL t.c "_a"]).get? "row" = some (.ptr q) := by
    pa_get hown
  obtain ⟨m', hc, rfl⟩ := callAt_none (P := fun m' => m' = m) hlk (t.ins_frame hown hr) t.ins_body (by
    unfold insSS
    rw [hu]
    simp only [if_true]
    refine ex_when (ev_lnot (ev_pq hrow hq)) ?_
    simp only [Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    exact ex_nil ⟨rfl, rfl⟩)
  exact hc

/-- `InsertMaybe`'s statements. -/
def insMaybeSS : List Stmt :=
  [ set (lv "_r") (lnot (rf "row" (Ptrary.inF t.c)))
  , call (t.c.fn "Insert") (t.c.args ++ [rv "row"])
  , ret (rv "_r") ]

theorem insMaybe_frame {m : Mem} {o : Path} {q : Path} :
    ∃ loc, buildFrame m (Ptrary.insertMaybeDef t.c) (argsV t.c o ++ [.ptr q]) = .ok loc ∧
      (t.c.glob = none → loc.get? "parent" = some (.ptr o)) ∧ loc.get? "row" = some (.ptr q) ∧
      loc.get? "_r" = some (.bool false) := by
  unfold argsV
  cases hc : t.c.glob with
  | none =>
    refine ⟨[("parent", .ptr o), ("row", .ptr q), ("_r", .bool false)], ?_, fun _ => rfl, rfl, rfl⟩
    simp [buildFrame, Ptrary.insertMaybeDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, boolL,
      LocalDef.zeroed, FieldCtx.eT, ptrT]
    rfl
  | some g =>
    refine ⟨[("row", .ptr q), ("_r", .bool false)], ?_, (fun h => by cases h), rfl, rfl⟩
    simp [buildFrame, Ptrary.insertMaybeDef, FieldCtx.fnP, FieldCtx.params, FieldCtx.parentL, hc, bindParams, boolL,
      LocalDef.zeroed, FieldCtx.args, blk, Stmt.block, call, ret, rv, rf, fx, lnot, set, lv, stmtMentions, exprMentions,
      lvalMentions, FieldCtx.eT, ptrT]
    rfl

/-- **`InsertMaybe(o, q)`**, `unique:Y`, `q`'s flag clear: `Insert`'s trap,
or `true` with `Insert`'s effect. -/
theorem insertMaybe_spec (hv : t.Valid) {p : Program}
    (hlk : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ptrary.insertMaybeDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq))
    (hlkR : lookupFun p (t.c.fn "Reserve") = .ok (Ptrary.reserveDef t.c)) (hu : t.uniq = true)
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A) (hf : m.Fresh)
    (hq : rdP m q t.inl = some (.bool false)) (hsep : SepOn o (q :: A)) (hcap : A.length + 1 ≤ 2 ^ 29) (d : Nat) :
    (∃ k, callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .error (.trap k) ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → mx0.toNat < A.length + 1) ∨
    ∃ m', callAt p (d + 2) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m', some (.bool true)) ∧
      t.Rep m' o (A ++ [q]) ∧ PWrites (t.opW m o (· = q)) m m' ∧ m'.Fresh ∧
      (∀ b', rdP m' o t.eE = some (.ptr ⟨.blk b', []⟩) → t.blkW m o ⟨.blk b', []⟩ ∨ m.next ≤ b') ∧
      ∀ mx0 : UInt32, rdP m o t.mX = some (.u32 mx0) → A.length + 1 ≤ mx0.toNat → rdP m' o t.mX = rdP m o t.mX := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := t.insMaybe_frame (m := m) (o := o) (q := q)
  have hr0' : (loc.get? "_r").isSome := by rw [hr0]; rfl
  have hx1 := ev_lnot (m := m) (ev_pq hrow hq)
  have h1r : (loc.set "_r" (.bool true)).get? "_r" = some (.bool true) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hargs := BheapC.args_lit' (m := m) (loc := loc.set "_r" (.bool true))
    (fun h => by rw [Env.get?_set_ne _ (by decide)]; exact hpar h) (rv "row") (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow))
  rcases t.insert_spec hv hlkI hlkR hown hr hf (fun _ => ⟨hq, hsep⟩) hcap d with ⟨k, hc, hfew⟩ | ⟨m', hc, hP⟩
  · left
    obtain ⟨k', hc'⟩ := callAt_tp hlk hfr rfl (by
      show Tp p (cl p (d + 2)) t.insMaybeSS (m.toStore loc)
      exact tp_cons (x_set_var hr0 hx1) (tp_call hargs hc))
    exact ⟨k', hc', hfew⟩
  · right
    obtain ⟨m'', v, hc', rfl, rfl⟩ := callAt_some (P := fun m'' v => v = .bool true ∧ m'' = m') hlk hfr rfl (by
      show Ex p (cl p (d + 2)) t.insMaybeSS (m.toStore loc) _
      refine s_var hr0' hx1 (ex_call hargs hc ?_)
      exact ex_ret (x_ret_some (ev_var h1r)) ⟨_, rfl, rfl, rfl⟩)
    exact ⟨m'', hc', hP⟩

/-- **`InsertMaybe(o, q)`**, `unique:Y`, `q`'s flag set: `false`, nothing written. -/
theorem insertMaybe_in {p : Program}
    (hlk : lookupFun p (t.c.fn "InsertMaybe") = .ok (Ptrary.insertMaybeDef t.c))
    (hlkI : lookupFun p (t.c.fn "Insert") = .ok (Ptrary.insertDef t.c t.uniq)) (hu : t.uniq = true)
    {m : Mem} {o : Path} {A : List Path} {q : Path} (hown : OwnerAt t.c o) (hr : t.Rep m o A)
    (hq : rdP m q t.inl = some (.bool true)) (d : Nat) :
    callAt p (d + 1) m (t.c.fn "InsertMaybe") (argsV t.c o ++ [.ptr q]) = .ok (m, some (.bool false)) := by
  obtain ⟨loc, hfr, hpar, hrow, hr0⟩ := t.insMaybe_frame (m := m) (o := o) (q := q)
  have hr0' : (loc.get? "_r").isSome := by rw [hr0]; rfl
  have hx1 := ev_lnot (m := m) (ev_pq hrow hq)
  have h1r : (loc.set "_r" (.bool false)).get? "_r" = some (.bool false) := by
    rw [Env.get?_set_self, hr0]; rfl
  have hargs := BheapC.args_lit' (m := m) (loc := loc.set "_r" (.bool false))
    (fun h => by rw [Env.get?_set_ne _ (by decide)]; exact hpar h) (rv "row") (ev_var (by rw [Env.get?_set_ne _ (by decide)]; exact hrow))
  obtain ⟨m'', v, hc', rfl, rfl⟩ := callAt_some (P := fun m'' v => v = .bool false ∧ m'' = m) hlk hfr rfl (by
    show Ex p (cl p (d + 1)) t.insMaybeSS (m.toStore loc) _
    refine s_var hr0' hx1 (ex_call hargs (t.insert_in hlkI hu hown hr hq d) ?_)
    exact ex_ret (x_ret_some (ev_var h1r)) ⟨_, rfl, rfl, rfl⟩)
  exact hc'

end Pa

end Amcc.Gen.PtraryC
